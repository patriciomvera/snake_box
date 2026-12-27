import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 88521357631641) (lf 981877085260431400) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747289283) (lf 118761215402064) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7674737335355692335136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 12080021515) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915957384) (lf 8633895980591412068404) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 8191246156226359771144) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662171696) (lf 1044946175365038118) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1728659) (lf 125353654616164) (lf 1728659) (lf 1728659)) (node (lf 16040452263) (lf 12483035194) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7010555458514021908492) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 999917877283504190) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1026932872743518284) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 8781587009179482718228) (lf 6510338127) (lf 6510338127)) (lf 3309887))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 6912925767) (lf 972858892499451912) (lf 6912925767) (lf 6912925767)) (node (lf 13355938164705535475754) (lf 999890383049900068) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253963) (lf 102263910432826) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8781505956480817807402) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 8412490000317058220056) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318323159184) (lf 126457528238156) (lf 97318323159184) (lf 97318323159184)) (node (lf 118761551593620) (lf 972891878117212172) (lf 118761551593620) (lf 118761551593620)) (node (lf 3473693) (lf 1071975471724216388) (lf 3473693) (lf 3473693))) (node (node (lf 8043618172539944263818) (lf 8634112140179386712092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 1035944470044786772) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457250336) (lf 8191102050933888303130) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 954846693215076376) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8412634126500250615852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 180324605132808) (lf 118756382900232) (lf 180324605132808) (lf 180324605132808)) (node (lf 7315742765) (lf 909834881834975268) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 15704342539) (lf 1695919) (lf 1695919)) (node (lf 33538124898341) (lf 1026919678603984948) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 693631310845132812) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 7305793455477668479024) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309060) (lf 128653061865496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074931) (lf 14630518874) (lf 4094074931) (lf 4094074931)) (node (lf 135804653068487) (lf 720657306655916052) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260711) (lf 1071984267951456326) (lf 3260711) (lf 3260711))) (node (node (lf 87971467575444) (lf 810740298346299432) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309471) (lf 1026940568519573594) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 972886381498515482) (lf 15772442787) (lf 15772442787)) (lf 3473755))) (node (node (node (lf 92369178402948) (lf 963862685005709323) (lf 92369178402948) (lf 92369178402948)) (node (lf 26940786663461) (lf 981879283209945132) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 7674638242969750470664) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927759) (lf 7453277330577507614758) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 117655261069323) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 8412634131997808754742) (lf 4228259887) (lf 4228259887)) (node (lf 14027440272) (lf 7305631306099873546252) (lf 14027440272) (lf 14027440272)) (node (lf 3195139) (lf 7305793463174249873470) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 94568469331996) (lf 2214797333) (lf 2214797333)) (node (lf 7986405415) (lf 954875277631717452) (lf 7986405415) (lf 7986405415)) (node (lf 1558295504352788506) (lf 7453232284685629177876) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 12819095707) (lf 7822338313941447966760) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1053967664647323748) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1044926383752790048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 88521290514584) (lf 92366493712424) (lf 88521290514584) (lf 88521290514584)) (node (lf 117111747289221) (lf 122060287156318) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781695141208057757862) (lf 8191264183819008819232) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479093893) (lf 981883684142137396) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 8191264170624869285896) (lf 114362968260804) (lf 114362968260804)) (node (lf 958515) (lf 8781587019075087368230) (lf 958515) (lf 958515))) (node (node (lf 29139004497941) (lf 128652189499498) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 12483166266) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650685304900) (lf 7453340366678639755276) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3178773) (lf 972886384317087812) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 8633995046589074866204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8043744303011894837332) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 720660605190799386) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 112161729380396) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 1044919785072312328) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 936842186350477348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 14362001415) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 8043744285419708792884) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 7674755355251759988778) (lf 958517) (lf 958517))) (node (node (lf 99516071190661) (lf 8412526029114077249560) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 119860995244116) (lf 3959873587) (lf 3959873587)) (node (lf 1540295950055694406) (lf 1071975467966119948) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 3211553) (lf 972888583474593862) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 7822194198753371848744) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 8634058128869695373398) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 1044928582373425178) (lf 7181475939) (lf 7181475939)) (lf 3391829))) (node (node (node (lf 73735) (lf 10470121500) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 7896161321232462676012) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 7231871349203642138632) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 999907975236206628) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 981896874993221643) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 7010456379322219577356) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577798361) (lf 7453376415266868084784) (lf 16577798361) (lf 16577798361))) (node (node (lf 12282224793) (lf 954846691403137048) (lf 12282224793) (lf 12282224793)) (node (lf 4094074901) (lf 14630649946) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 7231844334202947633172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195179) (lf 999917878088810570) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 8634103167064992415834) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604253569890156580) (lf 972888580521803802) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3318163))) (node (node (node (lf 221195) (lf 1053934681110429736) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 1026915279752134700) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058123378647646346) (lf 7231979435594699227144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 972881984257245222) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 1035947770391609434) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8486484158687564480566) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8781370831999322030092) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 1044942878440718398) (lf 3178761) (lf 3178761))) (node (node (lf 10268876937) (lf 98966515908636) (lf 10268876937) (lf 10268876937)) (node (lf 12819292327) (lf 8043744298613848326220) (lf 12819292327) (lf 12819292327)) (node (lf 120410684874907) (lf 7453277320681902964756) (lf 120410684874907) (lf 120410684874907)) (lf 3178809)) (node (node (lf 14966841503) (lf 8486421100596199784488) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 909804098395127820) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7674638256163890004000) (lf 128108608643271) (lf 128108608643271)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1053934679298490408) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 5682227753418909384712) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257893) (lf 8781587015776552484896) (lf 15638257893) (lf 15638257893))) (node (node (lf 7526974222789667537028) (lf 98965375549492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 126455917625396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 8191291192222633558024) (lf 114362968211596) (lf 114362968211596)) (node (lf 811059) (lf 1044957170481479718) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 8412417942723020161048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795094032) (lf 1026922976333529146) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 972885281047347212) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162395) (lf 972888583340376132) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 8634040082585348653084) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584825526706189451290) (lf 8634058127770183745620) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1004422578034032798) (lf 7305631313796454940698) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200121538) (lf 7453205256490795139080) (lf 126458200121538) (lf 126458200121538)) (node (lf 130857656139978) (lf 909823886718533668) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302673) (lf 14630871130) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 981883681256456244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 8781559999676346351658) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 102264782405656) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 128657088397396) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 693635708891643924) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178789) (lf 8191291226307494019142) (lf 3178789) (lf 3178789))) (node (node (lf 10478020867438799962132) (lf 8486276985408123666472) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 1053959967663194198) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 7453340374375221149722) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 1677860873) (lf 1053928084040663068) (lf 1677860873) (lf 1677860873)) (node (lf 127005338427555) (lf 8486457131592242069548) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 972868788104249352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 118761215098916) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 1026932874555457612) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 117659958689846) (lf 96768634470540) (lf 96768634470540)) (node (lf 7584096337) (lf 972862191302819852) (lf 7584096337) (lf 7584096337)) (node (lf 208914994790460) (lf 972888581998198832) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14429905055) (lf 8412697165899917639704) (lf 14429905055) (lf 14429905055)) (node (lf 1482930) (lf 917600) (lf 1482930) (lf 1482930)) (node (lf 14564368537) (lf 972865490374623252) (lf 14564368537) (lf 14564368537)) (node (lf 3375405) (lf 127557846040656) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1035953265466703968) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603460) (lf 972891879056736282) (lf 127558718603460) (lf 127558718603460)) (lf 3440993))) (node (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 2751766537) (lf 8634103141776224976940) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 972881982243979272) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344681134) (lf 972885282792177702) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1204243) (lf 126453166162016) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 8634103147273783115830) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 127552744357900) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 8191246185913173721150) (lf 3293449) (lf 3293449))) (node (node (lf 14563877001) (lf 100066027552796) (lf 14563877001) (lf 14563877001)) (node (lf 3691421737) (lf 981896875395989580) (lf 3691421737) (lf 3691421737)) (node (lf 120410617757850) (lf 7674728321559367811092) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 18143888220177) (lf 8043735271623384268840) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 1071944680097038368) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 7674701306558673305632) (lf 131407277777063) (lf 131407277777063)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 7822230229749414133804) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 5682263782215928414216) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 792724797103849508) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 139275) (lf 12482723847) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 918833286473154612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 127557845450760) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7453340383171314171946) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 8633832914803465977880) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318457409704) (lf 117661435084876) (lf 97318457409704) (lf 97318457409704)) (node (lf 118761551708356) (lf 7674755338759085572108) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293467) (lf 8191291225207982391364) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 1026906483659112476) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8486529211176512684116) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 765696601867190298) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 11543642156) (lf 56628540137507) (lf 56628540137507)) (node (lf 4765294601) (lf 792708304429416456) (lf 4765294601) (lf 4765294601)) (node (lf 1071985919098699946) (lf 127555160375332) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 15301640199) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 1026919677798645812) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7453340386469849055280) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 125358687682646) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 7305604288900155785236) (lf 16577667287) (lf 16577667287)) (node (lf 3309861) (lf 127557845958726) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397517) (lf 98967321215016) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309039) (lf 1026938370301657174) (lf 4228309039) (lf 4228309039)) (node (lf 15772475619) (lf 1044939577489866778) (lf 15772475619) (lf 15772475619)) (lf 3490135))) (node (node (node (lf 92919001391241) (lf 837761898996252712) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981128999074) (lf 963864884700430380) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 120410282221763) (lf 8191120055436793167880) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211023) (lf 15571025956) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 112159515082828) (lf 5436219409) (lf 5436219409)) (node (lf 11812577420) (lf 126456051843126) (lf 11812577420) (lf 11812577420)) (node (lf 14027440332) (lf 720652908609404940) (lf 14027440332) (lf 14027440332)) (node (lf 210014640652350) (lf 8781587024572645507120) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117659959279768) (lf 1053925883205468184) (lf 117659959279768) (lf 117659959279768)) (node (lf 1499191) (lf 128658296356966) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 909808493555646484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 1071984268622544976) (lf 3522861) (lf 3522861))) (node (node (lf 1319071) (lf 125355600674856) (lf 1319071) (lf 1319071)) (node (lf 6644359235) (lf 126451354222688) (lf 6644359235) (lf 6644359235)) (node (lf 15571132612) (lf 999917874867585050) (lf 15571132612) (lf 15571132612)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 94567328907308) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 1053936878321745964) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124497688531386436) (lf 8191237149027105013768) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856946225) (lf 1044943976341749798) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 1053967664244621323) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 7453250294686092181516) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 1044946176975650878) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394313) (lf 117658213859356) (lf 119307817394313) (lf 119307817394313)) (node (lf 1405152774043533336) (lf 1053954470105055308) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690034767) (lf 8781559987581718446100) (lf 53332690034767) (lf 53332690034767)) (lf 3162431)) (node (node (lf 10625473221738958618640) (lf 8043744278822639026216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5704884293) (lf 127555160940592) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526567) (lf 7453367399271520305184) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 1026913080728879144) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311491) (lf 999913474338046032) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 972886381901168672) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 918833289358835764) (lf 112710479126669) (lf 112710479126669)) (node (lf 127554691580040) (lf 102266661453876) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724082829) (lf 1044943974328483848) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792527724592) (lf 8781559997477323096102) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013756563) (lf 1053968765970890854) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 7453277316283856453644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260687) (lf 1071975471321563198) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 128653330300956) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399019) (lf 8634112166567665778764) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338079) (lf 999917874464931860) (lf 6510338079) (lf 6510338079)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 102266124582956) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 5903651732698609958920) (lf 56630151012419) (lf 56630151012419)) (node (lf 13355938164705535279146) (lf 127554489204772) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 385035) (lf 13690830859) (lf 385035) (lf 385035)) (node (lf 129204227498147) (lf 8486457135990288580660) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 7453367404769078444074) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 86321931657349) (lf 8633850929201975492632) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 128656551526476) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8191291194421656813580) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 1044957172494745668) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 1053928082228723740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 1053958868554301524) (lf 102816283967642) (lf 102816283967642)) (node (lf 193520556703776) (lf 1044926383350136858) (lf 193520556703776) (lf 193520556703776)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 1053925885017407512) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196643) (lf 8486421102795223040044) (lf 96218610196643) (lf 96218610196643)) (node (lf 180325276237832) (lf 999873890375467016) (lf 180325276237832) (lf 180325276237832)) (node (lf 7584194661) (lf 118760409694244) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837191354318986) (lf 15704612970) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 6125012663782550487052) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577650871) (lf 7453367408067613327408) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671562899) (lf 10201464856) (lf 10671562899) (lf 10671562899)) (node (lf 3557187621) (lf 125358956118106) (lf 3557187621) (lf 3557187621)) (node (lf 14967038151) (lf 6125039689778361270292) (lf 14967038151) (lf 14967038151)) (node (lf 3309863) (lf 972891882277961802) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575436) (lf 8633886966795087544360) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 1053962166686449754) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 8191246166121964421146) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 92369178460297) (lf 92368305651752) (lf 92369178460297) (lf 92369178460297)) (node (lf 2751782949) (lf 8486484153190006341676) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 972874285662470152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 972874287675736102) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715081) (lf 117657073221718) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 8486421108292781178934) (lf 7449485359) (lf 7449485359)) (node (lf 14027423888) (lf 7453205258689818394636) (lf 14027423888) (lf 14027423888)) (node (lf 3227907) (lf 7453367415764194721854) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 7822194192156302082076) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503578662) (lf 8486457149184428113996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 1044926382947483668) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 14966579355) (lf 7896125290236420390952) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1053968764158951526) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7010528447911373914144) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 1026913081534218280) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 127558247948382) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076843046387410583718) (lf 8781559994178788212768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835717) (lf 98965375418420) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 119858847760436) (lf 32438747504683) (lf 32438747504683)) (node (lf 936861435992506508) (lf 1044946173351772168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 999917875672891430) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 6346382606463792283672) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215841098488869093392) (lf 7822338323837052616762) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531287650685304852) (lf 7674701295563557027852) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195157) (lf 8191246189211708604484) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 918820093407363100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 963886874932985940) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245099727) (lf 6125039693076896153626) (lf 122610245099727) (lf 122610245099727)) (lf 3227975))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 7010483398720960593928) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962027) (lf 118758664650788) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 14362001419) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 963869282746941492) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 972888581595545642) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 8633886957998994522136) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 14227865684) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1044957168736649228) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244321) (lf 8191264204709729747014) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 7895981175048344272936) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 981902374027870294) (lf 4094124061) (lf 4094124061)) (node (lf 6778806307) (lf 7010555466210603302938) (lf 6778806307) (lf 6778806307)) (lf 3424597))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 8043735273822407524396) (lf 127005338443943) (lf 127005338443943)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1071965570347876388) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 981896878281670732) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 8633913996089433210934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 7231817308207136849932) (lf 6510223437) (lf 6510223437)) (node (lf 1908953) (lf 7674737344151785357360) (lf 1908953) (lf 1908953))) (node (node (lf 14429708441) (lf 8043744270026546003992) (lf 14429708441) (lf 14429708441)) (node (lf 3557072917) (lf 15301640288) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 7305631310497920057364) (lf 14564384981) (lf 14564384981)) (node (lf 3244331) (lf 1071975472126869578) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 7822257249148155150376) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 8634112174264247173210) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076771388835266596) (lf 8191264180520473935898) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342687))) (node (node (node (lf 352267) (lf 92368305782824) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 1053936877919010860) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 7305766411889671651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 1044939578295173158) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14027071633) (lf 1053962166686400523) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 8634058111277509328950) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 855760899175383052) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 7453376422963449479230) (lf 3211529) (lf 3211529))) (node (node (lf 14563877013) (lf 8412526031313100505116) (lf 14563877013) (lf 14563877013)) (node (lf 16577454263) (lf 963882476886474828) (lf 16577454263) (lf 16577454263)) (node (lf 122060489244874) (lf 7453340371076686266388) (lf 122060489244874) (lf 122060489244874)) (lf 3227961)) (node (node (lf 1318945) (lf 8633995053186144632872) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 936836691275677728) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 972874287273082912) (lf 128108608643239) (lf 128108608643239)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 6715425585324827770924) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 5903588682303826657288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608659625) (lf 999917875270238240) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7527046280383705464964) (lf 12214255623) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 128654940913716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1044949471886704648) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7010555475006696325162) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 702645112269930520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 1026922977138868282) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 7453376395475658784780) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195163) (lf 1044946177378304068) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 963856089681149980) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834533905444192282) (lf 1026937269984690260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610177982622) (lf 7453205266386399789082) (lf 122610177982622) (lf 122610177982622)) (lf 3424585))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126458200178887) (lf 7674566185375712411656) (lf 126458200178887) (lf 126458200178887)) (node (lf 130857656139946) (lf 936845484885409828) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433745) (lf 786439) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 8412697181293080428596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 972891880130478122) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 112160387203096) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 14227996756) (lf 12550856883) (lf 12550856883)) (node (lf 14967054551) (lf 6125012668180596998164) (lf 14967054551) (lf 14967054551)) (node (lf 3195173) (lf 1044949476047454278) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799962124) (lf 8633850937998068514856) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 117655261151318) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 7674701303260138422298) (lf 15772459235) (lf 15772459235)) (lf 3408215))) (node (node (node (lf 2751668233) (lf 85771236016156) (lf 2751668233) (lf 2751668233)) (node (lf 127005875298467) (lf 8634031084182186917932) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 8191102041038283653128) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211051) (lf 999913472794427428) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957257) (lf 1035940073810214988) (lf 5435957257) (lf 5435957257)) (node (lf 11812577450) (lf 119858981978166) (lf 11812577450) (lf 11812577450)) (node (lf 6510223377) (lf 8191048000041778364428) (lf 6510223377) (lf 6510223377)) (node (lf 7986864223) (lf 8191264192615101841456) (lf 7986864223) (lf 7986864223))) (node (node (lf 100066162573458) (lf 8486484142194890063896) (lf 100066162573458) (lf 100066162573458)) (node (lf 12148162708) (lf 126459138850916) (lf 12148162708) (lf 12148162708)) (node (lf 119311374647448) (lf 1044923084412551188) (lf 119311374647448) (lf 119311374647448)) (node (lf 3391789) (lf 1071975472529522768) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 117659019165736) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1053967664244621408) (lf 5033730115) (lf 5033730115)) (node (lf 15571132642) (lf 8191291202118238208026) (lf 15571132642) (lf 15571132642)) (lf 3473761))) (node (node (node (lf 1400971) (lf 11543863340) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 1026915280557473836) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 8191210127429340741640) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 7453376409769309945894) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 128649974775819) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1026920778115612726) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7453232280287582666764) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7674755366246876266558) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 102265050841116) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421721) (lf 8634058123372137234508) (lf 3691421721) (lf 3691421721)) (node (lf 999919527894007962) (lf 7453376399873705295892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473723)) (node (node (lf 53328528777241) (lf 954855486422417448) (lf 53328528777241) (lf 53328528777241)) (node (lf 6778560579) (lf 855777395541000234) (lf 6778560579) (lf 6778560579)) (node (lf 135805324288199) (lf 972881983854592032) (lf 135805324288199) (lf 135805324288199)) (lf 3441003)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 8043591158634331406380) (lf 11476983971) (lf 11476983971)) (node (lf 5302181955) (lf 5903624711100845686792) (lf 5302181955) (lf 5302181955)) (node (lf 1925227) (lf 909818389160312868) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 12482723851) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 918833287546896436) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 1071975467697684488) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 972881984525680682) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 6641602569237720039448) (lf 117108257235091) (lf 117108257235091)) (node (lf 797232803100295312) (lf 119860458373196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551708308) (lf 972888579582279692) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326235) (lf 1044949475913236548) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 1053928081825988636) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 8634103163766457532500) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 792718200034066458) (lf 53332689952801) (lf 53332689952801)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 702645114081869848) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 7822338316140471222316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436399625) (lf 882780298319003656) (lf 5436399625) (lf 5436399625)) (node (lf 7584194667) (lf 909831583300042788) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 1035926877187604532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1044916486805815308) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 7674701315354766327856) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309074) (lf 10201333784) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 7453178241490100633620) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 1071975471858434118) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 7527082322370501181480) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309023) (lf 8634112172065223917654) (lf 4228309023) (lf 4228309023)) (node (lf 15504007363) (lf 7453367395972985421850) (lf 15504007363) (lf 15504007363)) (lf 3359067))) (node (node (node (lf 756688309946753156) (lf 11274616839) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1035927981531660455) (lf 8412679162496524402732) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129206375243971) (lf 7231916385199915925512) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584210991) (lf 130856380121124) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 963886877818667092) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 6125039685380314759180) (lf 114912791199888) (lf 114912791199888)) (node (lf 210014640521278) (lf 999917876343980080) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117659959279762) (lf 92369446043676) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228309043) (lf 15435956326) (lf 4228309043) (lf 4228309043)) (node (lf 1558297154224275530) (lf 936830091722522644) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 127558248759390) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (node (lf 97322144410151951708749891) (lf 128650377511008) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 8781650062872800903194) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 80999653353768227677749252) (lf 1053936880133685292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289417) (lf 100067638165556) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124497688531386380) (lf 1044942874816839688) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856716849) (lf 7674755353052736733222) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1053967666459263076) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 972870987395973132) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 8781560010671462629438) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711117960) (lf 119857237147676) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 171527438237736) (lf 112157703012428) (lf 171527438237736) (lf 171527438237736)) (node (lf 6510338139) (lf 972891878654083092) (lf 6510338139) (lf 6510338139)) (lf 3211583)) (node (node (lf 87046200935750735069642768) (lf 963862685677174824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6778626117) (lf 909831586185822270) (lf 6778626117) (lf 6778626117)) (node (lf 127008828350631) (lf 7674728328156437577760) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 1035920280117837864) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182403) (lf 127557308424272) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 7674755349754201849888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552868493) (lf 954862086377865268) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 112162266251316) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 112713566560397) (lf 7674755336560062316552) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 972891879862042662) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 126453166243942) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 972874285930905612) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 8781650082664010203198) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 10469900316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638710399003) (lf 1035940071998275660) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 1044957169273520148) (lf 6376087639) (lf 6376087639)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 1017911383730471075) (lf 7822257251347178405932) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 98531217821735768159698950) (lf 7453178234893030866952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355929156955920744490) (lf 855777391849848868) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 385031) (lf 14227767307) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 8634031088580233429044) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 666609713080860684) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 7453376411968333201450) (lf 958565) (lf 958565))) (node (node (lf 99516339658901) (lf 774702706307989528) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 13691125836) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 8781587004781436207116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522845) (lf 1071984267817238596) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539877081226) (lf 6715389554328785485864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 8412697199984778100822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 8633995055385167888428) (lf 100616656707747) (lf 100616656707747)) (node (lf 180325276221448) (lf 127552475922440) (lf 180325276221448) (lf 180325276221448)) (node (lf 7584194637) (lf 909835981346619428) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 917511) (lf 1187857) (lf 1187857)) (node (lf 59926403964965) (lf 1035926877858742324) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223439) (lf 6272586616372495335436) (lf 6510223439) (lf 6510223439)) (node (lf 2023657) (lf 7674728336952530599984) (lf 2023657) (lf 2023657))) (node (node (lf 12282175635) (lf 8633995044390051610648) (lf 12282175635) (lf 12282175635)) (node (lf 3557187605) (lf 126458467762266) (lf 3557187605) (lf 3557187605)) (node (lf 16577716439) (lf 6493974571253223391252) (lf 16577716439) (lf 16577716439)) (node (lf 3326247) (lf 8191291228506517274698) (lf 3326247) (lf 3326247))) (node (node (lf 86321998758028) (lf 100066832859176) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015844192430) (lf 119854284406874) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604257418382426180) (lf 1044943975536443418) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539291))) (node (node (node (lf 1138699) (lf 1026913083346157608) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8634058105779951190060) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 8191147077034557440008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 1044931881713664038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 119853210615819) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 918834387058524214) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 972865489837752332) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163))) (node (node (lf 2214797321) (lf 8486276978811053899804) (lf 2214797321) (lf 2214797321)) (node (lf 12819292339) (lf 8634031101774372962380) (lf 12819292339) (lf 12819292339)) (node (lf 122610245066907) (lf 7010528441314304147476) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 1564831) (lf 918826689403387944) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 909801899371872264) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7453250305681208459296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 88521290481808) (lf 8634112146776456478760) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377182341) (lf 1071978764957499486) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 972891879459389472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 1026919680415924276) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827026571307) (lf 12080382004) (lf 58827026571307) (lf 58827026571307)) (node (lf 114362968260748) (lf 8781559980984648679432) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 127557845696550) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 6641530511643681980440) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126824) (lf 918836586081779770) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12544308434414017740820) (lf 972881982512414732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227925) (lf 1044943978355015748) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 8412670146501176623132) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455804051498) (lf 8486466160781729382484) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245099679) (lf 7010483408616565243930) (lf 122610245099679) (lf 122610245099679)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661570228418) (lf 7231844327605877866504) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407411765419) (lf 855780690384781348) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 14630469639) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 8634040095779488186420) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 7010429357724455305228) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 8191264189316566958122) (lf 974951) (lf 974951))) (node (node (lf 117110136316053) (lf 810731503327019032) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (node (lf 14564384979) (lf 8781650055176219508748) (lf 14564384979) (lf 14564384979)) (node (lf 3277089) (lf 1044946177512521798) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 774711501327269928) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 1026938369496318038) (lf 4094074925) (lf 4094074925)) (node (lf 7181492323) (lf 7453277323980437848090) (lf 7181492323) (lf 7181492323)) (lf 3473749))) (node (node (node (lf 581639) (lf 981870490002604060) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 954857685445673004) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 7453232278088559411208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 936859778536783908) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 112156629106699) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965261) (lf 7305604284502109274124) (lf 7583965261) (lf 7583965261)) (node (lf 16510681304) (lf 972886382974910512) (lf 16510681304) (lf 16510681304))) (node (node (lf 14429905049) (lf 963853889584152600) (lf 14429905049) (lf 14429905049)) (node (lf 33538661720085) (lf 15435874400) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764505) (lf 7453205263087864905748) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260715) (lf 8781650089261079969866) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 8633913988392851816488) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 1035947768579670106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418382180388) (lf 1044946174559731738) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375457))) (node (node (node (lf 614411) (lf 810742500255236140) (lf 614411) (lf 614411)) (node (lf 3288670245) (lf 94565516967980) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 7305793449980110340134) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 1026920777310273590) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 909804095509135372) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 7674737351848366751806) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 8486313007608072929308) (lf 10805780617) (lf 10805780617)) (node (lf 16577388711) (lf 8634040108973627719756) (lf 16577388711) (lf 16577388711)) (node (lf 122060489244826) (lf 1044939577087213588) (lf 122060489244826) (lf 122060489244826)) (lf 3277113)) (node (node (lf 53328528793629) (lf 918826690477129768) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 118757994176544) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1044931881311010848) (lf 135805726957799) (lf 135805726957799)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 7453115184498247565320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257833) (lf 1071975469308297248) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046286980976582794) (lf 12214255627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 12080513076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 8781587002582412951560) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 7453277332776530870314) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83418980840614172431630340) (lf 92369177608216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 1053944574903140410) (lf 97318390276241) (lf 97318390276241)) (node (lf 117112149942421) (lf 972886380558991372) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244315) (lf 8781560013969997512772) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 8486484144393913319452) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1053958868151566420) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 972865490777276442) (lf 122610177917086) (lf 122610177917086)) (lf 3457353))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 972865489569316872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 130857655943338) (lf 118759067353124) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695889) (lf 786443) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 8634058110177997701172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 7674512144379207122956) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8781587021274110623786) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 7010456383720266088468) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227941) (lf 8781587036667273412678) (lf 3227941) (lf 3227941))) (node (node (lf 10478020865789331144716) (lf 774711502401011752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576148511) (lf 8486529212276024311894) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 972881983451938842) (lf 15369789635) (lf 15369789635)) (lf 3424599))) (node (node (node (lf 79790579942186610048679940) (lf 774711504212951080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800968704162) (lf 954857686519414828) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 120410416455883) (lf 1044926382142177288) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 1071971067906097188) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 1053954470104891403) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470540) (lf 12214599734) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965201) (lf 1044919785340747788) (lf 7583965201) (lf 7583965201)) (node (lf 7449862207) (lf 8781560002974881234992) (lf 7449862207) (lf 7449862207))) (node (node (lf 117658348617874) (lf 8634058094784834912280) (lf 117658348617874) (lf 117658348617874)) (node (lf 12148162708) (lf 128658162139236) (lf 12148162708) (lf 12148162708)) (node (lf 1794139) (lf 8781370836397368541204) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 1044957173300052048) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 125351842578528) (lf 5033746499) (lf 5033746499)) (node (lf 127558718603460) (lf 1044949473094664218) (lf 127558718603460) (lf 127558718603460)) (lf 3490145))) (node (node (node (lf 1663115) (lf 918828891312324652) (lf 1663115) (lf 1663115)) (node (lf 97318121824393) (lf 8634112148975479734316) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 1044939576281907208) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 7674737338654227218470) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220755) (lf 7516979211) (lf 1220755) (lf 1220755)) (node (lf 12819243183) (lf 8634112154473037873206) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8191102043237306908684) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 972888582937722942) (lf 3195149) (lf 3195149))) (node (node (lf 119307817394325) (lf 112160655638556) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691323417) (lf 981896876469731404) (lf 3691323417) (lf 3691323417)) (node (lf 1826911) (lf 972886381095862292) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 53328528777233) (lf 8486457129393218813992) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128323) (lf 909820591069544490) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608413863) (lf 1044939577892519968) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 810742497369554988) (lf 12013854883) (lf 12013854883)) (node (lf 6912794691) (lf 7010429355525432049672) (lf 6912794691) (lf 6912794691)) (node (lf 61030076604459) (lf 936839987327189028) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 12483387450) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 8043735278220454035508) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1044957168468213768) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8191210146121038413866) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 94568200896536) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318457409680) (lf 13690994764) (lf 97318457409680) (lf 97318457409680)) (node (lf 972894631594852500) (lf 8191264172823892541452) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3375389) (lf 999917877686157380) (lf 3375389) (lf 3375389))) (node (node (lf 6862900449933387776138) (lf 85769423945756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 1026937270790029396) (lf 104466155454634) (lf 104466155454634)) (node (lf 193520556818512) (lf 909811792090529818) (lf 193520556818512) (lf 193520556818512)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 810731505138958360) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 7896125292435443646508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383241) (lf 909801896485879816) (lf 5436383241) (lf 5436383241)) (node (lf 7315742821) (lf 118760006991908) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 15301959780) (lf 1433759) (lf 1433759)) (node (lf 33538393350187) (lf 1053941275965521972) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 8781316788803793485836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 972881984928333872) (lf 2023607) (lf 2023607))) (node (node (lf 7822230218758660702340) (lf 125354526933016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6863008549520194945170) (lf 128657222615126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038163) (lf 972862191839690772) (lf 14967038163) (lf 14967038163)) (node (lf 3211559) (lf 1044957172628963398) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 7822230227550390878248) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 1035945569556414550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 1044942876024799258) (lf 15504007331) (lf 15504007331)) (lf 3391835))) (node (node (node (lf 83572548509828) (lf 11274616843) (lf 83572548509828) (lf 83572548509828)) (node (lf 1035927981531652258) (lf 8634040091381441675308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 7305703361494888349704) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960551) (lf 130857453862948) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715085) (lf 116557561593940) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 12214730806) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 7010483400919983849484) (lf 114912791199888) (lf 114912791199888)) (node (lf 210014103650366) (lf 127557845778480) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1253401) (lf 7822176177757792567324) (lf 1253401) (lf 1253401)) (node (lf 3691405351) (lf 15704391786) (lf 3691405351) (lf 3691405351)) (node (lf 1558297154224275482) (lf 127553281228820) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 1071978771601277022) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 8634112179761805312100) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 909815090625413152) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 81000833945388945089052676) (lf 94567329038380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 7896026217641687826484) (lf 96768366002312) (lf 96768366002312)) (node (lf 12249124496039062568972) (lf 7453376393276635529224) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722499121) (lf 972888581327110182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 125351842578439) (lf 1269907) (lf 1269907)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8191120057635816423436) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 972891881472655422) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 10469769244) (lf 1269787) (lf 1269787)) (node (lf 171527438139416) (lf 8486529206778466173004) (lf 171527438139416) (lf 171527438139416)) (node (lf 53332690034719) (lf 8191291198819703324692) (lf 53332690034719) (lf 53332690034719)) (lf 3244351)) (node (node (lf 10625756950164884652048) (lf 963862686750916648) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 936857581996605510) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941383) (lf 972885282389524512) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 1053934678895755304) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377247941) (lf 1071971068376105040) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 972888580924456992) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 963869285632622644) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555161366664) (lf 116560312827956) (lf 127555161366664) (lf 127555161366664)) (node (lf 114912724033677) (lf 972888579313844232) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 1044949473899970598) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 128650377510923) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 128655343566906) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 1044931879968833548) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 1071984267414585406) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 918820092333621276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 1053954470507790412) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087631) (lf 1071984264596013076) (lf 6376087631) (lf 6376087631)) (lf 3457347))) (node (node (node (lf 873787397950750852) (lf 3473789) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 29140078370853) (lf 8412553061706957799468) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151171) (lf 972862191034384392) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355938164155175485482) (lf 909820588183601188) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385055) (lf 14228217940) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 954862084565925940) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 972886382572257322) (lf 958549) (lf 958549))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (node (lf 1540295950055694418) (lf 999917873928060940) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3178785) (lf 7674755370644922777670) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 8486484176279750525014) (lf 4094124085) (lf 4094124085)) (node (lf 6913040483) (lf 972870988335497242) (lf 6913040483) (lf 6913040483)) (lf 3375445))) (node (node (node (lf 882786900221427845) (lf 10469212171) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127004935774371) (lf 918828889500385324) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 118760543928356) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140957193) (lf 917515) (lf 1140957193) (lf 1140957193)) (node (lf 33538393350181) (lf 1053941276368257076) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965263) (lf 6493947545257412608012) (lf 7583965263) (lf 7583965263)) (node (lf 2023641) (lf 972885283463266352) (lf 2023641) (lf 2023641))) (node (node (lf 14429659283) (lf 8412670144302153367576) (lf 14429659283) (lf 14429659283)) (node (lf 4094074917) (lf 128657491050586) (lf 4094074917) (lf 4094074917)) (node (lf 16577650887) (lf 7010483405318030360596) (lf 16577650887) (lf 16577650887)) (node (lf 3162411) (lf 1044949476315889738) (lf 3162411) (lf 3162411))) (node (node (lf 87971467526284) (lf 8412535045109425029160) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844192414) (lf 8486529214475047567450) (lf 105015844192414) (lf 105015844192414)) (node (lf 13134604257418382426148) (lf 7674755346455666966554) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277151))) (node (node (node (lf 106507) (lf 1035920282600914984) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 981879284283686956) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478226456714) (lf 1044931879700398088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 7453340380972290916390) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 119856096346202) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 954863184077553718) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1044923083875680268) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 972885284402790462) (lf 3482023) (lf 3482023))) (node (node (lf 10805780629) (lf 8633850931400998748188) (lf 10805780629) (lf 10805780629)) (node (lf 12282388647) (lf 954875278705459276) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 7453250299084138692628) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 1826975) (lf 8412634124301227360296) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 666609718516678668) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7453277327278972731424) (lf 131407277777123) (lf 131407277777123)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 88521156264080) (lf 1035920280788975656) (lf 88521156264080) (lf 88521156264080)) (node (lf 1026937276964839618) (lf 5460866824533992112136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 1044949473497317408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 1053941278180196404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 972891877848776712) (lf 112713499443340) (lf 112713499443340)) (node (lf 811091) (lf 1071975469710950438) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 8412670162993851039802) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531287650685190164) (lf 7453367388276404027404) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293461) (lf 7674755369545411149892) (lf 3293461) (lf 3293461))) (node (node (lf 102815008792731) (lf 954848890426392604) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051482) (lf 981901273442500692) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610177982670) (lf 7231844337501482516506) (lf 122610177982670) (lf 122610177982670)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457663250626) (lf 7305631303900850290696) (lf 126457663250626) (lf 126457663250626)) (node (lf 129207851638955) (lf 882802288551657508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 963869283820683316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 7231790286609372577804) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 1044946175633473578) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 100065759117336) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1071984264059142156) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293473) (lf 972891882009526342) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 8412490009113151242280) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 1035945568885276758) (lf 4094074909) (lf 4094074909)) (node (lf 6913024067) (lf 8191147086930162090010) (lf 6913024067) (lf 6913024067)) (lf 3490133))) (node (node (node (lf 1122313) (lf 85771235885084) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 8412670155297269645356) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385855918090) (lf 7674593206973476683784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 118760812396580) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 112159514951756) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 116560447045686) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 7453178237092054122508) (lf 62128917192781) (lf 62128917192781)) (node (lf 892989) (lf 7674755358550294872112) (lf 892989) (lf 892989))) (node (node (lf 14429905043) (lf 981868288093667352) (lf 14429905043) (lf 14429905043)) (node (lf 93091568025196665124454420) (lf 15704342624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 7674566191972782178324) (lf 14564384921) (lf 14564384921)) (node (lf 3309867) (lf 999917878491463760) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 112161460944936) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1053962167089184858) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 8781559990880253329434) (lf 128108474425541) (lf 128108474425541)) (lf 3408225))) (node (node (node (lf 1155211) (lf 837764098019508268) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 8486529189186280128556) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 7674728331454972461094) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7674638256168252833928) (lf 119856096477274) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 1035927976699232310) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 118756651335692) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 972886383914434622) (lf 3260681) (lf 3260681))) (node (node (lf 14563942553) (lf 810733702350274588) (lf 14563942553) (lf 14563942553)) (node (lf 1107989974220161190) (lf 963882477960216652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489179290) (lf 7453367392674450538516) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 53328528793625) (lf 7896161319033439420456) (lf 53328528793625) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 999887086058979360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 7453340377673756033056) (lf 131407277777095) (lf 131407277777095)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 7527082324569524437036) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 972854494452875272) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241449) (lf 1071984265401319456) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046286980775231620) (lf 12214951990) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532266470469812234) (lf 7822338320538517733428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465223) (lf 999917873659625480) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 972874287944171562) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 7895963151853741735960) (lf 86321931657363) (lf 86321931657363)) (node (lf 797232803100295312) (lf 116561923440716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 8191246158425383026700) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 972891881875308612) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 8634058096983858167836) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 116555749523540) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609909481630) (lf 1044923084815204378) (lf 122609909481630) (lf 122609909481630)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 128654404042796) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399685) (lf 747672307484622856) (lf 5436399685) (lf 5436399685)) (node (lf 129207784521898) (lf 999895880608120868) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302667) (lf 1138784) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 981883682330198068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 972858892767887372) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 999917875941326890) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 14362083414) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 7231817312605183361044) (lf 14564384967) (lf 14564384967)) (node (lf 3260709) (lf 999917877820375110) (lf 3260709) (lf 3260709))) (node (node (lf 88521223397525) (lf 6715425583125804515368) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 8634103164865969160278) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 8191210137324945391642) (lf 15369789603) (lf 15369789603)) (lf 3473751))) (node (node (node (lf 92919001325701) (lf 810740301231980584) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583082487970) (lf 8043744281021662281772) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 129206509478091) (lf 7453250292487068925960) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 122060286967844) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436088337) (lf 1053954472319729740) (lf 5436088337) (lf 5436088337)) (node (lf 11611226252) (lf 125356540198966) (lf 11611226252) (lf 11611226252)) (node (lf 101553901350691461298487312) (lf 8781343810401557757964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210014640652382) (lf 972891880533131312) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117659959230610) (lf 1026904285441196056) (lf 117659959230610) (lf 117659959230610)) (node (lf 1482900) (lf 15301738596) (lf 1482900) (lf 1482900)) (node (lf 52232909905947) (lf 882786895388770324) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506477) (lf 8781650092559614853200) (lf 3506477) (lf 3506477))) (node (node (lf 10805829787) (lf 11275075624) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 1053968763756265568) (lf 5570617411) (lf 5570617411)) (node (lf 15369781444) (lf 8781587012478017601562) (lf 15369781444) (lf 15369781444)) (lf 3514795))) (node (node (node (lf 1155085) (lf 963864887586111532) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 1035922479812231212) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 972885280778911752) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 972886382303821862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 9329049696) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1053942375879884854) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 7010528436916257636364) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 8191264200311683235902) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557105689) (lf 1026932871938179148) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034775) (lf 7674755343157132083220) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 53328528744465) (lf 954855487496159272) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 909823889604427824) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 7305793446681575456800) (lf 131407143526599) (lf 131407143526599)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 6912860231) (lf 7453151213295266594824) (lf 6912860231) (lf 6912860231)) (node (lf 13355938164705535475786) (lf 118758396182564) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647185) (lf 1053944574500093963) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 954862083492184116) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1071984263790706696) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 1044939578563608618) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 7822194189957278826520) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457376912) (lf 125358016593996) (lf 97318457376912) (lf 97318457376912)) (node (lf 117112082825364) (lf 8781559983183671934988) (lf 117112082825364) (lf 117112082825364)) (node (lf 3440925) (lf 127557845942340) (lf 3440925) (lf 3440925))) (node (node (lf 8043492070650799079562) (lf 8486529180390187106332) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 8634112170965712289876) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556818464) (lf 7453232287984164061210) (lf 193520556818464) (lf 193520556818464)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 10200743947) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 918828888426643500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 180325276237892) (lf 936823494652755976) (lf 180325276237892) (lf 180325276237892)) (node (lf 7315742797) (lf 127556100014116) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 98963563479092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 5903651734897633214476) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8191210149419573297200) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 14362214486) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1044919785877618708) (lf 14430134471) (lf 14430134471)) (node (lf 3227943) (lf 8781650087062056714310) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 8043591156435308150824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 1053959968065929302) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 7453376403172240179226) (lf 15772442819) (lf 15772442819)) (lf 3440987))) (node (node (node (lf 92368641532036) (lf 11275427880) (lf 92368641532036) (lf 92368641532036)) (node (lf 1384489) (lf 963864885774172204) (lf 1384489) (lf 1384489)) (node (lf 120410416439491) (lf 7453277314084833198088) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 7453250308979743342630) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 1053959967663112203) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 7231844329804901122060) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 1071975470382039088) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 6641602571436743295004) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309031) (lf 7896161338824648720460) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224209946) (lf 1071938082556903444) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 1071984269562069086) (lf 3244337) (lf 3244337))) (node (node (lf 1302683) (lf 11275206696) (lf 1302683) (lf 1302683)) (node (lf 13624713411) (lf 1035953266137808996) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 7453232291282698944544) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613))) (node (node (node (lf 95117487743109) (lf 837768496066019380) (lf 95117487743109) (lf 95117487743109)) (node (lf 127555161366694) (lf 8412535051706494795828) (lf 127555161366694) (lf 127555161366694)) (node (lf 12249124497688531337228) (lf 972886380290555912) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657386792662171728) (lf 8191264187117543702566) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1466515) (lf 125351842578443) (lf 1466515) (lf 1466515)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8781415867995595816972) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 1044949475510583358) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (node (lf 171527303921688) (lf 8634103159368411021388) (lf 171527303921688) (lf 171527303921688)) (node (lf 6510338135) (lf 1044949472692011028) (lf 6510338135) (lf 6510338135)) (lf 3277119)) (node (node (lf 10625756950164884619280) (lf 8634058103580927934504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 936859781019861066) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 7453376406470775062560) (lf 135805726941351) (lf 135805726941351)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p34809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43fc881d0e9a1c4c85250ed85c20e2406a80db03a201ac14a8749103a1ca43ae877b0616426c12f8375216207e40d48d60a06b40d43a450eb83b205b40a9801521d141de83b8294a1d305b485f50e780f6000c0c250e59f723582871c2131c4d438603580db0e561d2c0fc8293034e0ae44b650df84ce402a86ec0d121ba0a4c3a4881d0dfe1ca405681fb092613142708ef2a1bb034402a80311dc601bc15c8093090e3bcc80e843b1dee3bac77a84b70a5e437239dc04b21ba10d437485db10361cea86ec05500624254771501da17a166c80e50db804610ba86ac06921a94366035829921af085470d50d58316434e38b8298a1a316542cb907b89f215c238bd07b0e2d433e07584dc8f031f243c0477d85d6012c0e8909b0efa402a866c26721991df639f88170ef943361358c5ea19715fc52b479b8f061e6a858c03d21611c4640d8710a19301c40f190b6a18f008c00a8414a18b07640615025a04a0a627bbc0731eed430e01f8f80a18312dc30750bf81c6017285ec0d9093202b2381c703015942ee0728017216542e607684ab018542de07690b5895a030a859c27b00bd42c60b4805aa15f0ae418547618ec202b2856c2e5201542ae07690a88f2f20743cb50a980e60bc4061446780ea119a235c07508d52846507865d1421429e1af900aa14b0a640068184a14702d418f50a1a09e1d2a809d01301591c1e38380aca12f02c405b9096a13f1bf4056500da01a08f2406c823101a1a5284ec04904ca00bc02a509b87120ef284cd04f0ebd425e2438090a12b0f7421647618ec208fa3bfc7f90efd424e2cd9091815a407680e81fea11f1f243a7508d81821382845c1e70a6605523c7c7830f1d422637f80aca0a341440fc5087a09e1bda148c3890521421627685770ab9420e17a83c8a10301ac148507f874e2c1a83ec8310ee3208c3b8507b8ff21d3283cc29320ef01ec83ac74f0f921bea839c0b1206541c6327860ea0df20c43dec8230f791c1638280aca0db1ee43eb88368f53208c3d44fbf8e8e3efc185506b8d5e15fc36d50698076036c81c506786520edc1c7502f81ba40ba832c16d00c1418e25780c2a0c300f4030505f81b625b2801c0b1016e400a82ec04b0e061d0405686610481416e1499025815a40943a4505990361d1a82bc2170bba090282ac0ad0ec2402a829c8170e7d4146395904f902e1bb2823c04b04d2411a826c75b06211dbe417876ea09703ac1065049817e0f32823c02d00a93de640e86f4861f401c187480b8d2a1b447bc880aa08b1b6c416c6d11ef220b2821cf6d0fb54106035804b042e40ec149873d207f20743a447618ec21cfa4cfc04b207525b6037803b011d25964b2896d045a267a380c70101591e2e40b878aa07b16542a4473b8e7640ea3a1c7430f921e3281dc217047940e60ae805c9f7300f47dc503780f60c2c37a9035903a1d72819c03d00b540c603a84a901851d8640b87008dcb1b943b0502f80de06f4801500580aa02b480286e8a05b1fe438b4fc19f820c2a80cd0190e7540ae40d873aa0532074389478990361e22813c0ad0e26409640e86fea04701ac16e80d5203d404e8098704a043012c133823b03f21cec40d8726a03f07e4056901da00a1c9a0d0c0710341406e07a8152a033206c374470b903a1c2a80bc0d52011405601d816d00b93e9e03a8fa6a02708ec808c6e50e85403e41887f190461fc2806c743015a1b9438241a580e20692805c2170475069607e81a4a0130c2c803c0ad0eb6401640d86fca007010404748058d021b9e3738804a00300fc7c243c780e206921e2c3c7017a0f127ffc21d043e1a8a7fec1f30b3d3fee04184909ff31acc21085249fef0cac1a94ff583d20f247f9c0c10b2d3fb6278854b1fd93fc635886da9fdf04947f54fed8266146a7f5c32d06a53fa62ce8fe78f52208c3e74fe58406049c0e04fe389e215347d5c1270a351d8e3688fab0ec53f8632a84211e693f7e2108f3a901f203c34a47ab90321eaa7eec7a70f7720bc3dd4fdb8a4a3f663d387b1905e1ec27ebc39f07420ce41584fd590321d8a7e9c6b70a4d3f4617d82ae9f9f0be41584fcd880e1222271c6d70cfe20b441787fe89b3136405a84e29f971a9c27385089f93005401184109a2334441648ec69f1b0f947c64fc780ea12c41f2846a9f8b059c7e1c0f5026d3f0639d8fbf90361d6a7dec4b703ce150c2c8477990361de27ddc42f0d7e10b27dcc0e302e601727dbc5e90be61a8a7dac32d06a13ece05d80269f63190c7d7c6a50b9a3eb636887df1f5720644124fa9896210b27d3c4b308d53e9635d858e841f03ac1074fa38976030a7d0c1dd0b213e7e35c86cc89af125426b4f9d81c607640b682069f37038c107c17900b9082610780b104113e6625684e09f2f0c7c7cac0bd04153e4e30c86b90d453e46074831c9f1f0bdc3394f8d80ea12c42314f8b895a138405885949eff01d41ef8f7e9f1312ac2c9c3dd085d163e2c980bf0b1d3e1e25584e09f0b039c02f4f83895610ba7c0c0e700b93dfe24084a908c53df6255842c9ef71b443dd8f79905e207a7bbc2fd05653dd610d82ae9ee718fc22486228fbb208c3ee4f71889215827b7c6011ecd3db6417882c9ed704140cf4f6989ea13dc0134f6784360be412e4f658aee13b42ad4f638c8a11e27b0c421087d) (ReplayFast.packedGroup 6 0x72c3a74f7581b600ec02d4f6b80e63f3a7a6c0731fa139fe0738f8692db03ac7cc446380ea118a04bc06f012d024e037809288cb01d4232446980ea11a215bc073056d0abe03982ae856301cc15842b380e60aca3aac0731ee90ad603982b4812301bc048408f80de023a04ac06f01291d260388f6a833f01c40cf419d80e206720d1c07103451bfe1f28fa88dfb00fc7cd46fb8e8e161e0bc8e7c852b0c0c83140ad852a399c75c8db11d320b7c03482170b0e37bc06a80ad1a120afc1338fbe815b3ae42c38def1b62072c74c80690eaa31b43898d6b015a05ac77a40ad81ea010413480d5042e0b7c025815302ae02c40f38ef70df60ae480181a702ca035486e86e910361bf405646fb842e0b7c02582930e92207437f80ad815a128c37d471383961c4a3aaceb90b0e37bc06a8db103963a6410b806905be036c3a3815d02d235ac0d481f90e5a1fe43a68293057207044b647478076036c02e46fb9dea14dc77545879d32085c6d880691d720b7c3ae8d6b0b0e342406582bf006606b483c45879b621d746b58e99042e01a475c82df098631b4068858702ba1bea2c3c75d1ad636c42618c6d1d72076474c81590b0e074c77b85331de91bee82386e910361d1c14986ed857638ea2c3c02d04d20344079821700d20b7c0258ef50a6e14cc7758e7f1ded130e06e9014852b437c2c3875505c20a542618d9f184a333c6d28d9304d2019c15f8217052640d487944c383a2130c02586ed18ae33e46f280d104d200ac0d581650deb414402a46ed80d20b841c4821705321bb413490a68ddb0b8461886fb1829130e03482e11cbe31346ef8cf3071203440d5802b057e41da14ac2951b4a33e462b875d1ace058c0d68e5f18ae09a4068804b03a201a401682e1208e1ba437586ed1036207440b86fd0dea1d7c056807d062211b424984c3219e3aa273fc4a3015a403437f881d0dc21074008429585c201ac14a8d9f184a333c10b80d104d20afc7df429580d61d7417081d107120a5410b82990e96205c8824e73983e06b460a429580d633cc6b082bf01e606b414a871703091d760ec81672035161e86f85870eab36b4730873f9d2a01a41c482eb042e1cfa3a7c06901e606a40c24587a1be161c72f8c5704d20d7c13e89c48e3316fc013471381a2057c0d49051208d198640387548b0f437c38985870e321d3c6128d930cc234ec0b58dc88e9f085c03582e107121cfe14c874b102e43f238cc2e1189a367c6ef80d103a20e248058d6102d639f22c3ce730b0e30946c9835f02ca24ba330c0d1042e01ac170815f208e1ba440d87472205161e10b804b00d60b840e8838905321d2c3a4874f102e20743e4873f0dfe1d7438c90af1cfe03d40a9815703ce425c0688269015a40ec2ed80bf017a0744170830b0cc20ae48018673034e3d342c38188a12f079c07a804103a20b846188c8901aa42f40568c850946161c63e81890a6e14fc0d38139212e1462857c2e100d6085c1c482990e92207437f874b102e1cfc37181d1009603cc86981a918620344134802d015a40ec00884930bb60f3c20e842f1bfd39fe170806b042e0e2414c8749103a1d7437f874b102e1cfc0e8804b183e034413480ad20760c4424985db0cae35e433980b3017a42bc0a94e7380d60b846268d9f1bbe03440e883892016358407a815302ae079c73f8e73103a1d2486c4e7380921bfc05684a31ce614dc73e500b82be06a46e5d0a503f11c4e03582e121be1c4c10b8dcb02ba059c88288170e960a641c48c251a7643ec80c900aa20b0b8487ec73f2017012c1af90cd201543ee06890469b97085c0ec806b05c2054c0ac802301e203d487d8c251a760344134802d1b9643f4881c29322030aec6ce50ff8b6618da6e5c1d51b9614cc6e450fd842e012c035874b0e92205c40e86e30e7e1bfc008903b015a10742ed8493085e36fa87dc0dd21a6069c102471385c2437c6268d9f009203441c4871302ba059c6b08273005a0154374881b0e8e4362389c1d902a609cc078838903a2034402480dd00d60b8487881a7030a1c4c40e86ff0eba02b41888493098e138473d50f181ba0812857c0f1002a0e2403582e100de0a648698749034e2074047875d215d437e86f8dad21e2398287cc1d902da054a878ce9521cf0bac84dc069042e0e2414c8749103a1dec0e8835f2135437e17090e721be369403490eb1bca03548788cf9035643e41af897121f605a40df50fb80ba24bc058816102a603d46b350f98052389c13082c9206d43c66f280d51b4a074417080db00760d7c02e815d02d2359c0d490e32041437e170806b042e43ac87890df199e364c15f82930e9220743ae826721e51bee06582bf03561bea87bc0f101ea434c87ad0f5035606a465950f599c606b46a646fb80d60e2414c874f0f921bec869800300f543ce17090eea1e3085c02582e101b600ec86f8d93039a03541af8267201640e639f88172072438286fc21700d6012c170838905321d2c40b873f06be437a853c74b102e1cfc02582e1214d43be06a830a9f7f3efc149477d86be1df2876c2bf057633b2869c06b03a20e248698184a1cf0b8472f8d9f00d607441c490eb1bbe03548768cf3057e06ac14a874f0f921bec38c90e6a1db03541c481d105c2036c01d90ed057225b40d390a5207207e2852c06b0e5a)) (q (ReplayFast.packedGroup 6 0x382488a51178aaa445a704c06b02c635340ae804b1c0e079407a815302aa422c1ac85371c123ea46ff81d32022434a88bc1a7030d445648c90df22163772889d02b20b208ec14c911186b2443e1c083cc8e2f061438b8298a21b07040474919a1be1bec056891902ba03748844e4f8972164a48cc919221605bc7274919a216076c027821705ba09f448c877b1ab243ec374902b04760d6481d8634a217034416e82bb20ed1cfe39f874aa20f19ec18850ed81ba438e0ae8fbea1bf1bec87180cb21be338c065821705ba43b467682930e96414c11d8359105e1d7465950dfa1c61bec05690df1862377410b82dd05760a4c3a5905304760d644178d4d03ca05a480d50df8df6441c86f510983b6083286fc21705ba30f415d82930e96414c11d835921be1d7460f510782da00ec062805ca1c71bec8719102a20b1d043b68378a207085c87ec06b2082209415f8ceca1c71bec871804121fa30c406d910182d2017287ec21700d640bc15c8824a1c71bec8718c31042e01ac82e8824a1c7130c60f90df905e30f286ec3030791434e2518704a19f01ac4124fbf8076017237dcfbf0df542f63dc8786a15f036c02f46f98df242b639681f8a14f1ba437786f10fae1cb437281ff09920c42850d04f00a9427e0e581a9005a1bd284bc487012541e61ee8414a0ef085401782932142015237dc6fb20ed41d601a821500f641d414950779bbe03548208e1aa0bb0ae4828c1c120bd411e15c81a720bd410603582bb208d1bee16e86fb19e60afc06590512082097c8198d61035a00cc03d86f320b2435c149505782c60152828ccf31c36032c15f806b208f0854412504184e6313281cc3e307c21a8a37dc6fb189a09cc37d8c4d015a076c81c8e1aa0770c0c1e5503981a20b7401782bb042a20bc1498d610e961dec827815d00a93efe1368e1a905f0b7415d8039083708541a58293045e1cd43a540ad815a0d64417841b1f7d40ce0718173206540de0d68f96a043059437a501d83561bb4713500d9042208e3ea859c8ddb0b7c13080cb006a0b24411441b905e099c056882f0dda106c67c901d201a389a80ec2df06b21d42806c0cb20561d6c16f82c906153f063d188209ec7389c06582df04260b247e0823a8ddb20bc16f841b015a0d6410b86ed199e0afc7b182928ddb085c16f86ed1ec71d2c829826704751cfe8298fa88ddb0a641498389057e342220dc82f1ec6106c75c873f1b59106e7b1882f015a1bb46d28c57083637940b2835904d20b7c3a880d120221bc47e8d09d1c4d106e13482df06b2106c0ae81671ace43ec374902b0ea3438c11d441b83b23a640e8806906b21dec6b380f30836084c87881a702c600b407980d104d23a640e8806905be01dc02590fb0dd21bac37887110fae1c2c3728185030e044c1c284e91fa21d44188830b0c8e0b327e8c49301ba1eec2ad849909c23aa220dc1d90ef6359c01680d104d20b7c025823b0e7a404438284930dc23aac1e7841b1fa23a92805d0fb1ace1dee0de90f08ddb20bc16f8f63015a0d6410b877b18da09a47d4873d207e1bb4149477b842e0b7c1ac900b04d230941c48fcf053240fc3bd500b842e0b7c1ac8fa90e7a40fc14c829307124402801c6c306dd3f4629b842c9ec720bc05683591ec63efe75c8dad1d2a0b9c1c481d1042e20ae41582989ec7130c41780ad06b23d8c6f28da503960b7c3a3815d104f05a46b381a921c6209a7b1c2df0076036c10b8f631b62364c0e680d504ce40e47d44f6384ce3d8a7cbc0f310313d8e10b82df1f521cf481f829905260e2415c8def20be072c0d3874702ba209a417cd9f1cce074472f82e7071202b41ac90d910571d343bf83bc9053036480e482781aa4082412c2dd1f7d208e0339036903f012c806476180961d8240ec2ed20b9206e01e805c90330b9c869429180d60a4240bc2e10621203e0269056900f03a47cb47fd85ca410202ac04900a9172635285c88b971a942e5418580d2061211dc04b04750a5e0358296852701ac149418780d2061a0c5c069031501ee033807a889b01b42264425809a10920c4c069031109060258240847b012c11e423f809608fa225c06d0895113e036844e80fb019c03e47fb899e3d8a1a7c6a9069d143e353850e8a1b1a9c286450b8d4e142a14cc06b0531114603684508a131a9c28445cd8d4a17322e2c6a50b89171e35285c68ff3206440747eb90321faa3dac8190f691e4e40c87928ecf20643b347df90321f7a3fbc823103d1d4e41187528023205c008476b902e1daa39ac8170e691c3640b870c8faf206c84f46df90361b7a3c2c81b0fed1dde3c287768ecb1e143b247598f0a1d62392c7850e491f563eb87d48f871f5c3e147b98fae1ee23d7c7d70f5d1e8e3eb87a28e471f5c39143db900e0f6a3fac8070fe91fb640387ec8f43201c3d04795900e1e523f0c8070fc11fbe41787ee8fcf20bc3f347838f061ff23e5c7830f951e963c187a48f931f243fd47398f921ce23e3c7f90f8d1db63fc876c8e5b1fe439646e1903a1b82399c81d0e651b4641586d0904320a4368481f90421b4240ac81f0da1204e41386d0902320943684695902a1a523c3c8130d291b8e408869487b71e1c1ed40118dc60042370c6e100211b7e36f80108deb033c02486f49f9f0e240e882e707793ea602590ac8e9f) (ReplayFast.packedGroup 6 0x72c03482e500963a8c7679125052a015476a86e90f0a1f5a751c0cf0396079403482e50096427c88d8d690e0a03d48088fa906b23a940ad4bf781ea056a1ebce95042e01a4172804b17ee3a8c062809f01a6031c7678d0300de0a5476a8ec31d9217743fe899f05721cf43a2902f207e1e0c6b482990cca03cc016838b0c8e1b844b683d907ae3b4c34186d30dce1b8a761c4ab22413a9629b8ed09d47085c1728ea31a0600ac02a86e920b20a4c1618e309d47079410b82e5009601bc06e8ea30bb63a947698f0f10523b542ee8ec89d4b0374037806903a63a9424984a722313a9684487d7207e1ba41498055057200b48178d689d470b943fe899f0572404481786f11ad200b402a478585ca02a425391251da6015441486e90bb640ac4cf429583ca0a52261c0cb1cc21bdc06584c31bce398474a82171b5a01a4172804b0f0a031406480d71a063b3c01d805d02d235a407981a91d463b2471880390836044415c870901261b7c24383d11d853a8e6d68de71ad206a40798e9500d212ac718821705ca012c01c81110e1240ac36f899f079e209e2ed842e8f0b1e140b88ed0904b124c25291188f0b39846d68de705ca1d1c6818751835641d4718472f82aa008c21644c38196398426186f784c638c2261c0cb1d2a3984172816d0dee130c01bcd03019a3b3c8618ec3006e3ee46b48e310df70b0c20d46f781963a547308dad02da038c17284c31a060174263c03d1ad238c40d690748473125c24c8ec90a863b4a088c03906960442065c0ad0df6012c16f84c71b4a01a413380cb02ba08e462b80d102ca058c6f28eab1ace076c3ae80f506b2055484585371d5a3a940e986f68e5340e420a423982ba099c6d2806905be012c11c8de501aa072c0b08d671d5603d40f2815502a6422c29b83591d5a3a9437bc4a30dee1c1211cd0ed19f2099c7b180e302ba0d6487c8115802a0172065c6fb098e099c6d280ad019637940e5811518ae08e467c835d805606ac37a423980960b7c034826701aa072c3898d6706ba3aa448c823886bb03d4755816b21163ab424c9092847303540708239034e07e437a872f00621b94751830b090e444a11cc0e1011e024415c848706163a8c3af8031214104566f28da5203a0b7c0e58115104e1d1c67c411599f2036c03782df04ce07940e580d500d22fd402583b306ba1d1c0b48d6701e606a40fc872b0e521cbc393905320521b943eb874f06160c4424983a9071a191c06187730606198475882cd00720452065c4c70472031406580d119f2405462b46f7a0221d4211cc0ad03b61bec26382671b4a1bdc62b823919f200ac02a86eb0e1620940b38d6701e61e12788c4bb221920961338c5700560154374902b05be1d4462b802b00aa1bac385835902a61d740788d670f0b06b47884239898e1bec16f8da504ce1bdc62b80ad03b601bc06e88250152074c7568f0f1d623c540b38d67005a43ec37486eb20561e1411c823f0bb6177475284b70a8610d401183e907ce056c793c36b06ca1a8a11ccda501e601a416f82390cca19ec75484ad21a108e602585db047217743708ea5079e0fde25b90de822b0d741b087330e16012c109834b046608f437081150b4e0fdc2ee84eb07b70f6c3714f1583b6315c805877b21e21bac6b381a70e1603cc0168f1182220d2c7134f0f86063e8a414c4b710512466034804b0052010402180551ace389c75186eb01e6084c1a5870b0e661b8408a83f70465209606e806f05be076c034804b104a059c6b380f321f61ba438887d70926030c1818eb1094e12947568ea50a86445c7d0482581ba01bc16f81db00d2012c1d9900b0ef643c437486eb1ace069c38887d70e1603cc0168187030a124c088811309d20e9c061834506060e347588775094e447a37bc4c71b4a130c67c90e9005200f46b38e2701e606b4164834b00f6044438686f68caf16e430544c78df6085c26382bf019601ac1338824898f1bec26382670cae03548208d9c8caf131c6678d930df6195c056482f895a165a32bc1db0cae059c3bd48298a8610ca32bc2671a7620bc6ce44c78df624642638267042e035487e44c792321bec05690cf225e059413481cb01aa085c0359131104a0ae426380b1016a038432b90a710520154018843b01ea3c3c0b58155211614dc7954f0f9e223d2479483dd224d195e134910b1c99131e020826901aa0b7c025808f0126069c81181f90dea124c395872f0062414c372899f0622107c2ed84c70cae3c3c243910d1e293c3e78785931e4d429e06a806b05be012c8535133896e10b2898c26922161c4c6ac482980d60b7c0258828a25f03541339041187944b607a8153026e0d6419f912ba20a3ea2867d0cf01b644a60b48fbea19f036c37d8267219d41d616190748df7367c37d8e5ea24f150c216512581c20b9410b804b005200c4761848701260ae414987fd207e176c8448f89083e3b22891c4ab09b5448606e84e0a23f1f0c2ad5117a22e082a88ec0250825446e24c911b03d23b4a88dc4930936446606183031da91a563bb8694a21b0c0c33950cf92321bec10b81eb0076433c15c910ca19f035486750ada15a1d3248cc6fb04ce2462889c2b90125440e10b9112a1bf150c21a4919a1be246488186faa22b0714102510381a2440a48cd0df01a21bec16e80ad1232))) (q (q (ReplayFast.packedGroup 6 0x44c2d7842309de0fd41ed46f3857241dc71d4003806e000c2bcc1e51a05130e15c831a87af16cc2e8418984c633b201ac2631bb900360ed83c321f203fc1d14003815a0b9410b806b009600dc01a80e501be03a40768c2518da30c460a877b190a0e240d590a50e2e0a6400681fb000640fc3799089098201f201ac0ad05ca085c035804b006e06246d88c2507ae364c0e684c3199e00d41af81f90e561c9c39690530fae090424985db103a3e3c6e74035842e069c0d78d3b007a03d4858816904be04dc6ce833f06be00d4161822f06f21db439b44c387ae364c0e682e5042e43848298d9d06be130a1ebc2e507ae069c2bc8ccf20ea36722bcc03b037a34ec1af906504be36747d4834b22090f5e17282170af2333c6ce82c307ad15e6172821720be367415c83d784c60a4c1af873e831302b40c485790e6a0b9483a8e3b05ca41d41eb8ddc8e6b01dc1728217034e06ac87a8c311bde00f41c482990e961cd487b8169216204dc12f8ddd067e00d4161822e8af30b9410b81730af231b41c490371cc20a622bcc2e520ea38ec17282170712206481b829901e21d2c82990f906b235647d4825f206505ce03b82e5042e069c0d6817318da39cc1c482990efe1d3214bc167040905ce8738d6b007a40cc0b9825f03b244b20c4c0ad05ca085c035804b006e0a5c6d6877b1d0231b460a8c31071201bc852829903f61d3481f902d2112062424985550af232240f38fbd018631f417b84a519193a067408d0907ae338a740c0ad007644043bd8e811bde0b9410b90ad20ba0a4a740c2e5042e0e2440c829901e61d2c8298e7b07ae35326d6c297015a0b9410b8dad18da0e2440c829901e639863a6877f183d36b614b80ad05ca085c7308d090712206414c80f101e61d2c87c8cb32162414c1ac8dac9cfb097c18b4e61806e00ec0568dcb9b96419413d8ef89cbf097c02f4dcb85ca085c1c482990e96414c72f90649b5b097c7d44297815a0b9410b806b00960a5c6e5877b1b5a31b460a838900de0a6481f90890926030c0f38c89094e161c6464dad9cc236b273dce5f2161398601d8e611bde06a48808d6a9cc3069c82f82b90076017c10b82e505261d2c8298e5f84be379e1af8fa89b970a5c0d380ad05ca085c035804b1f3a31b460a838903a201bc14c903f2112124c86244c384c63ea214bc1a7015a00dc17b8f95052e31b460a8389098630f418983a10c6a098c4e64297852e36b687a882b807a440214bc1a7052d1dee0e881cb1bdd130e0d3905f011e30c402081a9183d0a5e82f803b0626017a0bac38903a20d7c41540ad806e367c0568c4d052e33cc2618dad1bbe072c0ba802b0ef61bd26d6c0371b3e397c0568c4d052e33cc261817505ea031c01580e91b5a1bac7bc807b0586386a6d6c05504be0c7a0bac1a7035606b46ef8d6101d2076c10281751cf9130e0568c4d1cbe399c173829719e6031c6e584c28eff1dfc6d64dcb9b3e397c0568c4d052e33cc063802b1b961dec02a4dcb8356377c0d68d611cce1ba43bc8dad9f9e317e1ac875c852f02b462682970ef709c470d4297806e02b46268d9f1cbe1dec6ef829718be00bc70d4c5f83961bd2006c38905ce1c4482c8c5f001a0a6214bc0cf01be069c0d48d611c36010410a802f011e015415c86e920ee416417382e9052e399c7418381104b079486e477b806e02b472f8d9f104a1dec7338d6983b6340e17a86fa8ef71dec0de8d6101e6435c40c4c5f871207440c24825806e037c0568e5f1b3e069c3bd8e670f0b076c105477b989a386c01782e7071243643a5904f00aa034c73d80df041602fc89046fb87921be61e58333074502b601b8e5f015a1bec6798d9f0ef61be46ef43d785ce0e241eb477b99e6097c0728e5f206635843bd8e6705ea0c7a3bdd0d7206d1bee056825f006e0a2e072803b00bd02b66cf8e5f015a377c1458cf30df3386c06481ab039600d416186f900f50a2e01b8d9f1cbe02b46ef80cb0516027437d8e1b1ac21d4601c905d08351c3617a81e9216d0a2e70d877b0e1a1d4410a80f300720d2c08887090e1e1c4439c874f051608ba386c77b0ea208540e580f302221c34870477b83521d466b086fb82ee39f237bc139028203e41a845878ce619c4263c5b90c6d0f5e0e58dca8473039402e40ad806e397c05683d719e605b411c403380661bea261d0751c3508e60ed82f501ca081470d81a7006a0b0c11c809d08363584819827b1d0108e61618035042a01ec379905904720a5a1ebc587019508e61c083c8819703947df40ad9cbe367c73380ad19e6386c10a903721c902b672f8d9f1cce386c0568d61037a3e72056c21505ce03cc01c8819208e106a01bc0ad019639846d68e9500960b94034823902ba00dc62f90cd02ca058c6f38ed11ad2076c3bd875d01ea340c1ac908b02aa031c7d48ed30a6e40440e990d31d9100de73086f702ba39841eb80c5006e379c0b0881b1ad100de0ae8e9505ca41a401b43d79cc23a5417290691a060f5c3a88de687af398417284c702ba42fa11cc0cb1b5a3a5473080ad0986317c86683d71bce072c11c835d1a0508e606781cb03ca01a4172804b0f0a0384767909f1ad23b4407a816b02a605541ac823920a91e1603780cf0396079403482e500961e1476488250fae1ba402a912508763b3a3c2c06f019e) (ReplayFast.packedGroup 6 0x3534702838901e600b414c874b20a600441e78ddd04ca267c20e85db1f0637fa0b9c035015a09ac001803501a6026404e80c5015a05cc39d80f30e7e00b410b804b07e6010c71d8ee306961d440d3823302211d460ec820502de3bd21f9c02d042e012c71d834b08360ae40478093034e121c0888ee304671c2438786df0e720fcc119473b842e108c6b54173842e108c7794035800602b401b803502e6309238bc25f076905ce0b98db105ea031418f827b1b990b16257867282e71cec69d8d9d06be0d2c131912a806b000c056803702e600d4162873b182a032438b473b807a2072395c4f10a310b1601a81fb0e6a0b1238bcd6918610b1603782f5018a07940ba8c3101ae321414a90b9191a31f4145c5dd0ffa0ae418e4175837a1e1201ac2f5042e026c04e8175006a307c7398c1501e6032438b8c310702076c1e44035842e026404d809d00960a2c87a873701e61c5c1c58387006a06240648be919da00e41ed841b0e120b14388902b0dbe061c7d4899f09de1ad42d7880a8313338c0198ddc806b00d4064818887b30f6406480d71a310f6667180cd1c090a2e0e28f9c82eb0bd410b809f01360274062806f02ea2f9460f80f31ad20a2c618871701ae0e2c1c38c850e6a079414a870d217232346448c7d0bba267c3fe873d0e8a40a43c78783030e19942c285570c8e1b4c21283d9101505d6062803b1cbe031404e8d6900de0bd410b81e502ea035c39d82952172414415c82930ffa1d2c3a69053205a3ea41ac83c307021d3c395473b813a35dc3a88e4c8e5735e42ee8d7282eb35343a88ddc82e7000c056817302ea1cac39d877f182a0324618481d818a44023bfc217013a03141c482990e96414c73d417582e600dc0568217000602743bf817518d91dfe04e903304f63be4819825f042e0e2414c877b8e96414c62f8fa88e5702b4001809d02e607ec385cc3d04c61c2a0fdc0c5225105ce05682170006026404e80c502e607ec395877b213635ac6f780f301ae3bcc71d82630076085c02580390836044415c8709012640ac36f8487133e0f3c77185db1f060f44775477b8e6e03cc40c873b9a1203246f747379a9a0324659472b815a085c01b8003013a05cc0fd873b0ec61cac07988190e6d1d8e39f8d6b1a1200cc71d473f842e108a39dc03b1b951cde1318e3a83f731b47cb8c1e82e707ec0b9872b035200d2395c2631ab105ce0fd821702e61cac684817f84c605fa395c25f0e561cd61318c3c8e5700ec83241fb8e56085c21181fa8e571c2c0d38f9c8e17085c636842387120d7c39f8298852f085c15c82930e96414c7d4835f083638ea145cc1f035230c20fdcd6b035237ba001c003006e02b414584231b4a09ac0fd8cf90056015414b86eb1ef201ec15c870b1bca0d760e5835c8e170bd47c841fb852e1c2c6b382f51b4a01bc06f872b037a37947e881cb00d2012c377904f0e5a07ec0f2807d09261c041768eb1052a3c3c754859b1d590a5e3858d671b4a069c3958cf90356379407481db052d1cae3858d6704d60bd46d28069009601bc06f8919011e389c15c8213005e4274375904f0e6608bc19f81e51f8a01f46f2849303961c041768eb1207620941b283a28e1736941358d69213e3792211c28b000602b474c82eb04d60d7c71383798426427480c823a8517000c01b837905ea315c072828b08460c5e16b8316898312e4217428b89820a2c62b46f386560d42260cc57084709ec7574379800602b41bc83f584c6389a1bcc0031d3200dc62b80ad1c4e0d7c175821304761d043b680e506f20d2c4158d6687b703cc0884003806e15e400143b581da0c7a0fcc763069d01f60f280c28007000c03e8037015a07e46d8826b199e00ac02a86e92056379a0fccdb103f209ac1da86e9213a36721dac2e5042e40ac82c8fa9076a0a620fccdb107b6364c13580df05ca085c1af8fa90e7a1d04808903f0e5a1bc414981f900aa0ae40d38029011d0f6e6d882e5042e09ac1af8fa90e7a404481f86f10526015415c802d205e34ea03ec003015a0b94035804b006e01f406f80e901da1dec1ed8d091bde3bcc015826b213e01546b58ef50dd203d40b5908b0fae126477b43db8ef60b9410b8389053209ac211407d800602b4135807c82ff33b481b8d588227079c0a9407d800602b4172821700fa07440898d0900560154374905905260b0c71d411383a22fec3bd81d305ca085c035804b0de640bc6b580f3005a015437486eb2056416436f870b1f52267c14c85af0d6a0e2c0bf811309d620344188ff080fb02b400182e5042e01ac02583f508460a641c4838b17f6342401580550dd21bac377902b0fae3de4385872d1f52267c24983590d6a0f6c6b5875d1bde06ac03e81fb08da130426f8ef287b71c441ed442385ca01ac025874b207e413c829908900aa267c24980310056107c2ed8d0f0b26344a1fac037015a000c1fa82e50de6108c6f7909f1ad6010404781a705ca01ac02581f90dea1cac393803120a61f5c771899f0926107c2ed85931dd5108e03782e5042e01ac02581d9205e35ac079802d00aa1ba481587d70dbe267c24983cf0846030c77582f70e763bec2a184a71ded0fd6172821700d6012c1c482990e9640fc82790532112427402a899f092600c420f85db1c82164c72243db81e606b436f818700fa)) (q (ReplayFast.packedGroup 6 0x13cc28f481d811a20660cb81c48ffb193c36b47c790261fd431247858d3a174a3c1c4f10a351dfe0cb877b88ba15c23b1c4070bad1d4615283a28c47194c311474f8b6618c23a5c45d0ad51cfe2db85d08e771fbc3ce47378f5215fc39ac7cf0b391c661f885188e2f065c2b647118b6e009a387c57b0abd1c363df870b8f56142a384c2fb07911b8e267864508f51b86098851e8dbf16dc2da80268da71fbc40a4695897e16722fec4f30ad517de09983548b5f043c0da4579854a18ca2abc5b30ba513be40a83270ede0e4220dc2a507390fd615283db865a0e721ecc32707210e1e0368067070d0e4e036806b06c90e2e0998356870f133c23d43658b52189214bc329076e0e4a107c4e90ac10026025878d0f1640443808009047907ee03684a10fad06863f686e28313010c048418783ba03ac85a418585c20ef20bfc5b90c6105d668f85dd1a2505ce01d8090819b162c065c4f90ad5026e0ef80fd033902662b2874880a3039401f90b28073073437a403782a6056c299817a806b03dc0eb81b7033900360ce81a1020a15aa001c0370006003401a8c5707b605946f2403582ba039401a8de502c2206c6b3403582ba0394145403380d2012c17581d120250036001809900a20264062800302ba00cc0068c251b2603247df8cce801b00cc04c809f0136031400682e5042e000c0ae8037006a00e40658be51862061c06481f705ea305439a8c8700de03d40f282950e1a054c0aa90b9191a32241ac836506d6148c2968c7d1f521a8c2ee873d0e821d142d287fd207e1f1c3c182990b1219941c583870aae1b4c323880a81970264062800302ba206a01cc2e507ea03140ae806300ba097c01d8737052e03240c4403580660264001815d006e00e401a8c3101ae321201cc3d9018a05747df83f4806700cc01c8fb9184900e606580338132031400682e5019a309469d8d9d1b9200e413186fd083600cc15c8ccf0076083c0b940cd813203140068003006e03342bc817505ca061c0c2876302fe3bd20c2c2e5042e05747ba8f9d04be069c0fd417582ba4424172815d030e083c01d806304be1d8a066c03703b2340c04c8037001a05d406682e5030a33b41318762830b00340c38f9d034e0612065c099018a0034001815d2212032a20ec4b907dd032e7dc81868133000c04c80cb083a05946c9441d819602640068003083a000c0068099019605940fe8dee8847170438c441d85ca09ac0b28e0887e717dc2fe86a287b70764074815d041907f613583f2813300341728217009601ac001815d006e032c1ed8c251862072c1fa809901da061c17a8c8701ea0794845815302aa32241ac853718fa128c8448705207e40441498fa9057239f204cc1cb05ca085c025806b02ba321404c8c6d190e03d40f2908b02aa322429184990b3642243eb8703207e1c9c3e382990b1206040fe40998396085c025815d0132126424b8c8918fa03d40f3854302a90fd66188161183d0f6e01b80e5001a000c0ae881b07b50fce172873e87b70f6c6c981611a750f6e07282e521c643d414b90751ab205846ee429799660584671428b83b20832102c2f5063907ee39d80f310323bd20c3c2e50e15061601b800302ba3dd412f803b01d2003417282170e7603cc40c8e3b00720a5c77a80930dfa12220bfc21702fd05d607482e5190a35dc726803904c6106c0198f430572346437e803b02e50036001800d189a032c0b28dde82230fa41f386a28197000c0ae803703b202b6074820c801b00dc001815d01ca206c006409980d60b9c1c49024806b039440d400d8006358400681611bbd003601b800302ba386c6b08d9f042a03940068cf3206e399c0ed9114801b05740654003806e02b400180c5013a026c01a800d18ae033c0638de519f202640de81d9041502666d28e271ace099404c82f503b604440d3820a813309941098d671d320d2c1af91050475003601a80030132026c04e80ad001a37940ba80c903f633e20bacde51b4a2fd40258d6701e606a4713821300720f6c1a587090e1e1c4481586df0e721d3c0c384ef04c6084c11d823d0b5e08bc19483a906be0d8434a838c822303cc10983db0e121c448158185222208ea006cfb9006e02b4001803507ea369404e8d6702220bd471382131f3a069c1ed8709205608ec1ac800c82e7122404941119d320d7c6b38f9d034e389c10983db047640ac38440358006027406280ad006e00d406780d3018e04446c98dc7199e09ac037817305ea076c85c8dbf087236ec24384d882e736c410b835f1f521cf481f829305720c7406091208223000c01a80c701a6033c04e80c5015a00dc0b98ce31a3204440ba8d691a1105d610b838905321d2c829875d06b209ac7d4411182ea342417a8717196603cc0ba8d0903b60bd48818709040a069c0888cec840b076c102816f1a3505d6135873e82e7000c01a80d3019e0314056803700de05cc13583f305ea05d470281e5052a42e4705828b1bfd0fce0b98003006a033c0568217013a0fcc2118dee87e7085c81782b90ef60a4a0b9c003006a02b401b817304d60bd403780d3019e085c04c809d018a012c6b48d4d1c0a03cc01681e5052a42e47058dff0bba267c3fe873d05721b841e88df90086425a119d039082105ce001803501a6033c05682170132027402581731bde) (q (ReplayFast.packedGroup 6 0xbac1af876080f7031c03d8054a24304142b483c6a237038c031511982ca033c02a51178966159c2ca51158b7e116c31850a180320f7c82e832b214119b60f283ca8cd719ac060866ca2270a941694d598b4e382432a8d58a2231a5c34e82771ffe0bcc12b42cf859e442e021808ea21300fc02e50cf81ca433a882c6490b8942962ee90a4a20710dc648510189d21422750c2131d4137766ee85a2a1fb15542c850fb8ace067a87bc5030d4543d60d781a919a13c36786843d1e6530ce2e88c2f8d3a147a616cc2d186610dc61750f18b621742876c6550bbd43a621c8f1ea1cf10ec7a850ad842e207a4cfc2e5133d0de613283789d43098485c4dfb832e42b26fbcea10bbd36466fb843b1bf533862d4863d0b8d33362d885d28c1b169c2e246098c1a1a5c3044c23984636440d68ce0984706bc0d48ccc983711743184c19811a1242609cc131836303c0d58c189827439c60981ad1845439e0d781a918214396116864b0b99438e1a585c89d233a4479e85dd1ebd43866b487cca1a7434c7e94fd98a4e3f6428450df97f60d4286ec5b10c1543668098734a17b1acc85e8ff8a1af139c7fc859d21a71ec43e650cf84f6018a866c01704a942fe316862f0c0906160e68184a1730b7c40f50b18d3a1a8411250ad86660e7a853c213214b0bb411e50a18a3204f284fc03f00c1147600c801f004a3da428e509b9f6610ba84bc6670b721812849c0b5016619d2843c48520ef0f7c231501f839a407a2b2c565078d41d67ff8254a0d315640c5505d89f641561f686a2931b02bc1ef8045004d25ae0b3815484830b941204947808a104a066c455019924a620685d6922324a44a38911021a26324a3c109021e251a494c92912d6042c550505182aa006c061504784ae0074061503789e240d636186a2a0471924811503387fa40962d485c4a0470fec2e2501d83b6373a80ac63b0af64054347868d0c3e403c36b50158af618ec6c98fa2a027190c1fe882a8a0f1a3c28385caa01720043414fc587623f127e8c5b3053e18ca7e2c64d00f211fe40987a108fd3efe36185489f7b0cc409083549f4715ec2ad4f9d9f821fea7bcc6510b5a187a7bac1650b453d8e04682d4898f01d403984c69e930c143404f2b8fbe200a78ac06f00e60b5a787c7a70f62149a782c07500de12326cdc6a71b353bee266867e9017169c352880a9def01d4038856e91cf16142bf88e69deb134469a4ed3899e4032768cddd0b3d3aa67b686d89af30edc6bc4e958f0e38b63d785089b370ca41db88d09b3304b41ab4d8d8d3e0d42680c107038933ae6a081ab194922c616182bb1a01223667582bf1c5922164428227045a2192442c85704522232425c5a90b8d2106274850a907b01d4038884e907720ec425883d021e2102425c10b0212221241dc83b108a0434425489d80de01cc0388cc11b320afc6cd484f89e615c2426cd8d1da2227400d80b702a6056c05c83c31099179e2f386a2909b02ec05c80b700ea01cc2a78ed50b2a161c31a8ed311622134427885310a215ec3298f04916306044584d3590261b9c33f47738fea1dca402c8051025240640987e10b891b4e369862091af20b436c48d187523a5243ec07500e618ec322864311ae43fc468487b90fa2424323887a90fb18ec320887c91f723ec321863d121123ee47d863b1201337666e8d349b1b225c1db889c99bb3aa46a381ad19b934d669a8d8c9de713842464eeb8af61572771cdb51be606ac6864ed580ea01c483d4ed380e236d2768c06f00e23b3c3ae81c49d9f01bc03881c29d9301bc03881c49d871fe44194eb18dce204a757c4e91d5b1c2c4084bf597ea142269acd35035e3322754c1a9035632b2672c1ad19c93a9617c821b04ad3a8e02180929d431a2c34785249d33190432e87f7106238ea74ac641051e20543b7838c9d07088411186a29d030ce473ec6a304460e8a73dc5970162137a739c4a107aa17742124e67991a11aa730c06d093e1f5a117c265042608ba722c12906ad381e7a4859b1c0d39060f08399033938ee35686d89c3703a40ed80c29c1712e42194c679c16319c1358e649c17099c1398c549c13190c6b34e0589f615041f486a29bff13e438b4df98b52172a238c47108de32ba6f7d06f0ab9379607580dd1969377e059820c80f7421c03d4ddd8faa20826e7c07305f6030a6e6c103078d372e2dd86c10d45372605a80b30ce1371e16e830b206a4202149c2dd042a0aec1494dbf818202d412b801700bd36ee0ef80fd02b536c62978dad896e10ca626c4b1189936961cc8f4c9b3f18846cec3b305120e726c9c7c3106e1f043fa86530c3e0c8634586d686330c8405983189af30a3c3298ea09ae702340e34d6b89763e3a6b4cf6d0dad359e2d385c69ac3139c2854d598bc21f9c3ed4d0f89ce343a6a6c8310b4e1f742e34d3b8b3e344e3ea88369a1f41ac28587ab1065340e0928352991b13e42b6414181ee067209dc141002a04ea644c69d0ba1321617d83ca98fb13cc28c4c6d8a962f9262fc6a51025315e25d8672989b0f942174c3d8fbe1fca618c08d05b1105e5fa850e881f103c00c8416984b134460fc8130dce1a0a5fdc69f0bad2fd63d7882097d315ec2cf4be589e6146a1c9c63d07251ff67b687fc92330cb41d1482b8f521f742e2868f0a11188e31d8622904b) (ReplayFast.packedGroup 6 0x49fe1d983a0975b16145d6527d8d3e0e72938c3b124e149d62799274a4f716dc2e9527985420b5a93bc6bf0d4549d628c8be524e70f7c4a3447d904201e439187a308f949c603c847d88fa06d41f881070a3d1fce3f987eb0bc1403e32e9233201e38ea937c3330d7a1a8a524ca5122d62922936d25d056149ae31f9269a466403c92b52678c961fda716c3fd1c5a4092932d0331c5b38b43f15263845a08ac4d3505d87d64172918d23112d148fe1d7923ea4bf1a9c5228b7924be2dca930c6a7179229c45e9925f875a46da82ed05d0a9e152292ec5b70bad496e1fe8508a4b320dc92bc65d0d5a1b5a92ac4e917e948ae126922aa46f0eb491b5253811a0b5a928c17d0741493e35d86a2a49b0c8c1d146f9833e1be41d0524b9d42329a924c693069d488691087e2a48f15fc36b52458d7a0dba8c6c5ad0cba4632388c5d90ba6102c38851938faa1ee43d786af09ce15fc8c95243a43a11540cb915d0ada1a74350839f0bae121420581c323c24072920cc4d0a912fd63538bf4a47f0eb44b051e18106070c8f081c4a47b0ddc48e523b87660e7291ccf6b229948d651d8a510c7e48d291bc22d242d48b69168810a0ab0fac82a523590261fd491952278c7a489a919c5ad0cba187a50bc6410c7e285a918c3b11429458640887df220945668b09159032e37fc0e1896b038948be1d68a2aa45b1f7c811522b8d824532914d2290c961924522522994e219345bf52278c8218fc52051618042008c8b0522580f220843d1847ca4470d3c349850ca4431ebc287521f850e05cc16c521d8a02066c2b64dcb8666372a90dc3e50962119237cc19f0df12e9627484e7174948661ce81e1033d485e2d4863d242b3eb42e352139992335c36a8cd2a42312a4270520f8d72183a906c6bf0c1d482e268857b234a3d5a904c57b1e9d481e03a8f690a32146c1ef9205823e009a901c193038948062c2855aa3ff344c2ce51fd88d612a42485175a2ea25fa8fdc0bf079545e68bc8a92a3f315fc5d246e188121b828fbc5190a3e154407b8136a3eb0e9c57d51f3874e2c228f8c02100460adc060846aa39b02f405f91cca3df0bec0f083c8a3db1ef439a51eb8046006409e4bc78cba2f1a8f4c021078d479e27d8026a3cb143c284834b0a0d0d9631e8364a3c70e6c35142018402030a8f0c2030279477e107810702fa07128eec3ed08d5476e27080eb038545c63e188370dad459e8b39170a3b31afc2a451d78d76152279fc4210afe3cfa8eac2630bc1474e3d787e2a3a312d417e91cca39f0f7c2eb51cd856e00942354a9f953a2a7c55251a1a3422a528e5c10f1305472634e86970a91471e0ef80fd033d471607584e0a38712d433851c18c2216c48d351bf8c862d528dec5a70c8624028ddc6170bb143c630890f0a37313446ee51b79ef64652385c70b0fe546d63f891b3900219fa8d8c7f1235f20048d6c4d10cfd467e2c2919ea35715ec8ca906f23531ab432a86d6953f2a9c80a8a9ea33b46745d151a78d7218128d2cb5d0caa2d628d1c3af12f546861d78984a33f108479f519d8caa2e7a8cdc9df06e22b728ccc6530cba2f628cbc6530cba2e825c4c57b0afe2e2282ec0230d7641741998152a2d3194c8b4519589d23e8a8c9c5090a4a10dc2ce5191804e0cec27ec4fd0d453f762748fa31fba14228c7c0bd0419463621085de8c4f16b432e8626a3170ff47e55189885a183a8c3cf6d22fd46166878b3ca307102c2eb51818c260c7a8bfc6551c7545f62058490a2f70ebc4be4c3d987a171a8bcc3af130545de15b82f105b145d60f9893ca2e707cc4a0517195060eac4b4516f950e0ebc4bb4ac384360be415b4aad958e2b0c55684d11fc145b631d863d17a945ae32e8fde9b0735446bd859b1b0545a632e8ac489df0e9c2775167874e0ebc4b9516585fa19c2876c1d7041500de0f380368073059401c48b18d5a43b2446c8b11119458e06c91069cf712b473d505781ce206a786c4bf1e1900b60169056a1d343a479c50158ca64052834c1d320d140ce31e90329b2718ec6c9422f805e08ba70dc0ed2245205e17a8e1a870f07742cb42e78c8a0e1a148c2e70521203e06a881685d30ba4407512b892a44aa88dc1792235445e0f19116a1f7078c87d42cf81be0b3a4b5c1d912d537e631e8df89ef318ec7bc50b381ca42ca1ecc3a707b104160f18104a22317ac88850af807642ba04cc1e301311d5617c8754a2b3456404980170032458615880c108c9457e0cb856ea2bb065c8adc56d0d420e8a1ecc06900d60f628acc0b3016a0ac40128464a2af12ec8aac2fd0185454e267859ca2a30eb443848df80da237c7b288eaa29f065c89b514d86660dba8a5c6af0dad4526179825aa28f03d400a80230f0610528a2c6430b89450e34f860aa03308fc80c8054a2830cb41cf513f82b22fdc0bd50f3857643ca89ec4b505fa18b4337513b8426098c11d4241842e090287ac3a7124d439e87390f50c8a190c5bf50f5a1ce2f843248b86a1cf18ec31f863d1701294e52986471745339687a8ce51b293c3621d8f0c8acb039418f407b9932439c79c402b805601ea082c1050ac944e610982eb047505ce06d8172a26f13cc2b6513583c60502898c6a3207244be2de8026a25b0f747be512b87a611bc225512987460f32892c5ef09813dae10d8f6a818f))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9c4a283b3077e470c8e08813102a2ede3fa8f6d201e41ac0648bbc8ac3158403c4b9594b22e4627685851b26156a2b0ca31229e1aa422383ad0c82204c40a87f51eda1eec5a88b410ca6188c064861f05120ecc34783a102fa1582538d1c10c1612d41808670948b13b490049a1866648e24cdc551253d0326329861f0d161b6203cca37019201e42e58b3125462d5411692990d5220447ea87ab1306043c1fe92228cc31aa440888131faa19841a782cd00ee34024b3c54f0fb318547cf45cb80f24a8c0648447169e2cc44b389a107d60f7c38b84670b961f6425483ad14e2291453284cf07fe15ec78c47d980f24a8c22387d924c20ffc92f4967a5422d3c0648b3112ce065c6ff915d243a11542b686a1073e0ac41d9801723c240740e081072309259e22380c900f24a8c59887d907fa49823ecc079254628dc223844324c106c635c81971bfe457422c84550ada3dac8b2869d231101e63ec929903620fc4354844712ce255403c8a6b133648945bc49678fb206c41ef83f1019201d4223848108162e545988bb71722487409f8b5d0c8e259c013810f09a20ce42db8d7d0afe297427c924e976f2cc494c86a910221eac1f891cb0a1d2e5694c86a9172a2f6c535899b0c8e043c20b4b6d8c2e1b323ecc1b107be0fc406484471342490c3ec8b6d1723294c5c8864714ca13442bd91ed23292e467ee8bce96db111c2e583df08d612d47e384812382281e9058b468fb303240d883df13421aa453583ad0fb12686234915922b91f665ed8a6b0c8e2e541f88447090a490c5e184e9102220543d587bb23be143203cc7d912aa01e223dc57f0b3901e694c86a910421e8c2238983146e2c8c267807908f51f66354929912aa29e44d18b8700f220843d184cb08f506c60d885e596ba191c51b41b1969e03244d092990fb22cc435488210e4620547b688110fd61eac87891cb1ac2260c8d28b59167a38ec35684f9191a1aec0be81b1029a153c2858adb0a921a3c1af84190bc9268606487d9132f457492191588fb303243ec4991875a20b22e5c6a914f20eb42e547d9969e1f6452990f1088e2d743238a65235629d24a2c3330d7a48e23ecc6a9088e4a8487885cb25421aa440a8f6d0f761c648ca8b468e332e449578b9e8b972e8c8db8bce88fb009c19c9130836345cc0d84443845a3eba064c5cb09e62d3c06492a3229e4a642b6817d0e32172c8a789828193172c8a7929909e615b4354844708fa03241f8840707be486c4aa846509b2265c25a8f9d23ae47042688b6d1fc22e0a064c5cb229e13cc2b6847d253205f435484470a3e146408380c912aa110c41087230f461f543ec81b103e62514938929a928b15444a247d99312133c2a5859d0afe2642064c5cb09e6147c0838519229e15b423e929902fa0324221864721e2152c3358a75189a297432a8f3e8887268c503854b0aa21c945df89590fb20c1e2bf8ffc819313cc28c851f020e4a640be86a9102220843f587230faa281c4d081b5036201dc06481f303da124425f859d0b0215fc183854b14b90c1e25f84f30a3e041c03386a910221e4c7ea8c1f06120c1c164834f064a0df43b487d70092013422149a18a3247dc878854b125226844c885a5176310844584a07934615440d881f312b111f694c817d09e61aa42238bdb14d611f4203851921e2152c5eb866b189a2ec42ec86550842185c7258227140d265e5c38a791346132c7e24955a5662e1c3268a7888fb2f6c959847c8b9725547bf83f1223e4a8c7e38447169e4ac48eb92a10b962f3c5d484d10afe3d543658f4e8b971aa494388110d1e13b43ef8bb714ba08b42e54955a23e4a8c7e386a9169e4ac428f8519256a2f3c5328bc923ae15441d6822d175225542bf86af09a2138c32a8bcb1ca6265c95bc1f31da1394e08f8e531b96055a729c46b0952394a95ad2a323ae15ec35484472542208494387d509da16742688bbea5634a8c2238b4709ca1aa49509286a23f447c20392ad87be11a288fcfc7088e447c370846708d212d41f586a9255a2f3c53292b32382475c1d68bcb175235a640a86ad0caa15fc6b452ad8d524ab495992a125614ace322864714894ac640a8f6d0f763d948e091d717764abe2bd91a8a55b1aa45c38a79075a19348eb928709da2efa953c4f123ad1b8695386e10ec54aae3da87bea54f1a742eb511f9f8e1aa42238bc317b629ac32383ad254e11a41f591d7176213b44108585223d4a9e8788bd717b62f0c7e3866b0caa4a9c28c86e125531b2c2e852a7a1e22f5c278919f17614a8e95186470c8629c2952c2e320114a8e5f0864b14f11b86203851f0d3e16dc1f682b108d603dc05f84a90dc2067a798c041011d324678c8f3108723242950c3ad146d4a7e0938520a53b07cc0d8529b8aa2248a38cc6a9102220847ea87df0e4613cc5aa929b146e08b438c529b820e04245f2855112811c660d8834f03e61a444a085cb0aa21c6294cc3af075a259a23ecb79133611f45355297875a28d294ac3ad146147e62bd91f8a52708b411589aca3af152c8eb52918afe49a2947cfd50d220d3a91cd23907394a3636085bd0d454a2e1e58fd6a513010406f808ea50f3dec7d152818d3a1a6494046e180ea1b8401383df092206ec28f42b187460e7c17d82b0a50b132c2ce5283866640da940c2530c1d) (ReplayFast.packedGroup 6 0xfe426591ab220211243d4892b0e693e8e8f68fa2a3570fe4265850908f21e843d6517d8562005c01282a7082249b28a7c1c1038a03740494eeb802e00942084b7989d23baa52aca550c7e190451f4a5596f2193453546138c26174a529ca530c76190452a4f73811245f27abc0190112102c5c34ef38612307a5e6c33907391c6638c8ba2972301c4563c5b70b6a3dca55ec5d3156f1a7c2db82b0956b2fec351488f873e223c19c8f72955304f48c24a998d2e174a52bc0b714ad2a06256845509112966921915e942f12cc2cb49bf80de01d405780bb1de526ee64b8f3708763d3a447c0711fc1220e5fd839c8dc301c400e82b08bef03ac7fd453189c2122203cc5f70a62101c26c8405137611a420680790dc213c42a586bb10ea3dcc4df8891111e220c44484d108923d0a370c531080e136478c89bb081a101403c858f15321b844e184d11e9e144428b8ec91ee621d435c866b08623d5c3298aac937f222c7b949bb89e6453c0cb8571096623b2495c57b15691f4e842857723d914c63e984f3107a453c0cb85190ae2295c25985310b2d233e3058605049619c23e9c7d30bef0cb42fb46e19386296446786b91f8e1b82467ca9b156e2f3456347d380f22e9c4678a9913863c644cd87d309b22af44958aa909a23d52495c4d91532185c30889bf0cd616d49378a591376285c4958375150129665578a9b156e2b1c562857714b12af64678079174e1f4c34e84f5137e1742554caaf15362adc2c284cb1ea926fe26c8a990c2219ac2188aad137e285e26886531eae270e2bf857b155126fe5578ab7158a45a48cf48cf991204c47e285190d96233c2e84955942e25524ddc9bf137611fc4e14a9995622aac54c8abd157e11245c85195a0d62aba8c2cb95073e45ce0ed81c09fc30e7c1d0807317f53f56038807307413f3605780b7041a3b3a7b9cbfb004e064c1584f458b363b5a729cdf31dfa166c7804bfb86720cec0134bc38b6e08925d5c2eb06f12ea65d4837306ee27125d4c92f06e22452467c5b5119e01bc5c34b958382071406e820c970f47f42474b69891e299607084e0947b2b541b9893a80f301e427981970ae2453c25988ed107a295c2cb85190a6314c443a8bfb056123b6203887987be11923e9c58f10f22e9a03cc07910f21f4a465c3ad201921e620684050b1e13c47d2854b0a36047c43a80271f6602dc2ca4875867216dc35147d380f22e9c2c7447f8892405203cc7d3080e3c643e9840710f201e435488ed09b221d472988cb10421f54265859d0afe232c40986e707e211fc6ee807703d6070c0388fe1172a2eaa465c40d080a101c5ba88cb172a194c2688b690afe3d5c7a7866b0a2216c435c8bc308f921d620386a90af629941d68f73202a194c2248875172a134451e8b738d5e47fc36b4a65902220544108bd70f6a3db43ea84490af6495c2ce84d1080e23645c28b9516de1abc27686d70a4a193c20c91c091db1f4c20388790d522e1c5e78b7314ca23b45ca84cf075a2ea4411c8210afe208a5c3c6a90af64a8441087d5250a101c5c384d10b392f362248f4490f716b432e8d9f1c751f4e43d87d294cf2f345e7864114cd2f3631d864714c921ee644813110f6233c2eb47d38fa6394c3e988790d522f347e686531faa15fc3578fd7905a1b5a7eacba716693f365d3881517523db42bf91a921e22f2a5e6c6a9179e2e9c40a8bab1eda15fc92b90f117991f4e43c80790af63f5c1d692a10fa63dcc80a844914511f4e7e68fd5097e1f4c3738a391fc3194c33f4fd78af61aa4409881510421fd47b687bb0faa3f547eb8bd724ae11247f086530dae1b74345914b8d1a0ecc310855d223f0a249284fe1a1e22e127ebc6a910421f5440a8f6d10221ed42bd8fd72352454c7f04ffd8c221b327f0d0f117053f5e2bd8ba7177e13b483583b3128a3f4c57b4fd58d2a3f327e2c69d0ec53dce2bd8a47089213647a2c4cb1e893cfe32a84e29e33255431f86411451394e1d68a2e9a0315fc59a4a59889249a2522d257164121e643c8b40919f1a742db85b5240a147a43ccb4f00f2291420384d9119e0eb45368879147e2e5422484cd14b216147a248cf948a101c5a78bdb0d522d443298813102a1fd47b687bb0192233c7298b95881a101427892a70a961e0c08f8b950d76009c19c86a2972b16dc2d8909a948b2d3c03c8d01148a0eb45368a3f174e11245ca4a4597b61aa45228653102620543fa8f6d0f7603245d38e5396d616148a540c98ca611247b980c90c3e0a241d9868f074205f47b84e4b8d7a15443664a4596f611245d3881517661eec5224d018d524a547e684bf17b634043298d349afb12bc2704d01974e43c45d98bd90b0a20b492b4c898a42147c3658c8897b718ec3208a6c97870cec3514ba789e2152c28c4ae98c16181c538c4b9085901e603a80790966445c2ca8a57817a07a47eb4079867e01e2370c5b10c2229c22b0c3b3128901e603c8447229e3f1c2b08ae9254e1b8423384b523822e9c5338a5714c618ec9484ba78af64054523926b14ed2ba62b0914f1f8e01e43548447075a19045e192a70dc2119c25a91c117ae204c40a87f51eda48cc5e68ae9174e194c35892468dc3101c3704bd7902a1eec40987f50af61c3c7d1817d0d1e1a343129045051249fa5e1c641075a453c7e386a9088e)) (q (ReplayFast.packedGroup 6 0x165a5edca3717b628aa716cf2b0d05321626890d897b728bc51984e91c592f3e2688bcba02646ca5e2c6a9145e48dc5a14baf8b5a1ad432882370bc12e5e5e282b0932f13a42ae87bf0f56265a427c197109d2e463c8844496372cb45438a2b0d4a48da57ad22724512bbe15883a3004200942818e8295d71a9490b4ac7a3a6173255ec4cd08f12ade0e081c3008204f2064c30120e901e606480791f6a2a4a55ac0b50b2d2a965ae84cf164501e603c819701923ed455e86110d96185c33591691dbe396c13689b8953f04040ab4a9d90121672533d0d30b3929869558f6494b31ea44cbc99710812956259846694970c243404a4982fa2de2522c3f1091127d63298f5892ab1ffc33f4735952e255454e407980f218440648fb50d962a34545857b152619ac8b48f5d1f163d4c38cc4d1152901e60648fb5151a3ed40648079150e1cd44df87191f6a0fc40648a8b09d214243d387bb16f205f455e47358e6a27d458e4a078f7615724fac73516361cd40648a8500f23fbc4fa858f0aa615ec7ad49f5865a281c03c89f51722291420885d4948b13ec522492b8af624aa39ac46d00f2032439a832d140e27d40c781931fde1e140aa8a458d762e443514a07825e0d5239bc7371f95265e08383528e6b2a34545873512ab2a942248a9e8e6b11b44aa873481930cfc064492b87f2132c7f4910090e715fc8d448098faa2022370d14f0ac7010c0e2450d89da15dc7e940c98ac603240cb8abc8193158c06486e1075a4a84517850d1452112480a8a388a1b21cc7ab850c8dc3158c66686e10ac60324495899693eb2adc52a49978d523c643fb8831132e2d1426c866b0cba2d2458d84cf1eb1265e5eb857b08922912495c6e10ac6032403c8f57157a05f45e780710e3224ac2018bfb0d5220543f791aa92571aa43fb882110621f0c2bd8b7924ae2cba38ccf57158e1742370c5630192333435486e100f22af40be871914a6299c2bd8b7920de2bd2370c0790d521b8478c8a6102fa1c62370c333157a05f47ab86e100f21c645298a6716f21efc56387ab0ba2223e1f891008e331fdc41088310f861c645bc8b468ac7032403c86110ac61b3c1d692a1147228d432984d10d5a138c2ba857b132e28ba2b1c0790ac6223c0cb899715de2adc52b87530d4215c425991cf08c9223e2b18a070c2e032444786a91e321fdc400919b0ca646b2447c0790ac6281c30880c90d520ccc447817d172d223e78c8bcb125648d451d84491495158e50386110cd601e44df86cb0d8a223c0cb8a59156e295c4fa85d708062fec55a875309f2158c6d6863b0c82297c8b58a7693eb02247b9896d03851d4e1d18c85073d158e0cb8a570aea2adc36586110cd6185c03c833324de0e8c1cf84e509f2158c14483b30bae36b42cb83f1095a123403b8bf51492465c36e88310ea61fc41668621044e16b44fa488f937e281c30880c900f23d5c5d7888f02fa2bac34f85d708062fea447cf57137e2adc2eb8403111e2fec1d182fb0cd92ebe7ab8a070c22032403c833315d605f455b8bae95d72bac5e7ca5314ce18ec3208b790af629dc3e1925895d72bac3548bcb902a1fbc41087c316f246aa575c6a9145624ae40a87ef12562cba503c6110d5201e45758f19140e265c2ba8aef0fee20c457a4aef832e2e5a503caeb09b23c6430880c90d5201e43fb88310e322bbc0be8b97140d2f1600b80211551281e418866b15ea15d42bd8a07179d2e5e03c833322f92bae354807916622bac0cb8a590aea179430887f710622e5c57acaf50d62469436b4af595ee46a457a4b97956e49bc27285d707e22fd2575c0c900f2184459886a91eae2e5c0be8ab70bae0fc45d78403111e0ecc57587a90fee44045334aeb90622bac35891a50db12bae5758af7255e2bd25d7c333056249bc0108025155205342814b978d522bbc5338b790af61f0c41b8b9714f246a453a4b978c8e2d72577c7f7104220043e18b79179e2f2c32a91ac841f1f9c3ff40c995de4a5410786a9169e032455e4a61956e0ccc52ac2b11dd61752064ca5500f2185c30887f71042205440088310f861fbc06489970aea495c5a640c9a3322e5c3408f71147e03245304b97978a2dec5ec844924652bbe94a86a9041e2d3c5ed87f7106201e49058a590aea2e5c92b8abd175e184436b86b115dd482e1078abd1eae083c3549295169e2f6c3fb8831156e18448cc85d70806223c1d98e3b1699481632a86809ee30c244eb4bafa332184455e4b97956e0ccc93783a3073e2af427284f905120ecc30891990dba20c441987f10f6a188434585ad0a4e2eba107c19702fa1aa403c9295041e29543fb8821102a20c43e187ef169e2e5c94a8b410d5220843e184e91ee22c72900c2f107392e5e5c78b6101922e5a107c19724022d3c5ed8b510ca6083c0cb8f5700e2143656385d2841f4a5435488210f8620443d587f7100205f45a084e9041e111c30b86cb0cfe12fc244848d07e206ec0dc90af0a1a05ec086893a9dbf185c30886cb063219ac76f520180f22caa6cfc8010ffe1fc47b686d70dba1a2c6cf51ff8ca61ac436b51fd8ca63f5a8fbc4b308c945f68be83a2a3db0fe47e54997832e265c2b751df8aea37fa8ebc5750b39472e23f8a84a36f043442051ab945e24ac5a24e9985124932495ce990cba16b46cf473589d2) (q (ReplayFast.packedGroup 6 0xa9c3528af50af60b343fb87cf250a2c92166c1ef1f6a0b1e54a83ad14710a9e0d88b4903df01e403b81b11f6a2bd416381ef0af60a9a163cb47178a2a2a153c6a5054e2a4c55288ca854f0a9c1d691ca851b133c6ee41ef945211fc51b407780f201dc5ab807700f207dc0f781b1051a22f435d8b5516862a3c2bd86530d5216343fb82c710622cb48ff91a909e2152c5d38783023e04c456b8b531b9611f2146c07700f207dc0f781b11fda0a32163c57b0d4e1fdc3df883106410a361968b43165a15ec268859d14b21f3a03bc07903ee07bc0d8828d16923ed41638fe30d4a2a545ae8a3916660eb411685a90f7e1b444098bd70c3a1d643f08447059a37e403b83f1091d0b1e7da81b100f207dc0f7828d16921a944a18a9516ba28e41d6822d102620443f087ab1bf20fc45d391b716650a9e35287f7102a20c43dd87ef0af616a432986dd22961b5a146c07903ee07bc0d8828d1fde3f8c1538bdb0af63f8c7f786a503ee069c163836515260eb411686d1102a204c3b287bb0fc22de40be85c70d161a442d59045069e3e5c33043658af61a942d486530f7e0eb415e87ff1b3e3db419991ff14f50b1e45385ca854f1a945178b47246e2a2a146c6a500f207dc0f781b1054e3f34146891d145e28dc50a857b0b520b1c515810d0a0a210450f87a706661eec5248b96858f194c1b2428d854e3f34352807903ee07bc0d882c70af6172c1468a9312820eb40868eae851b01e40d881f703de0a9c7e682c70af60a342e547bf8af61fdc40a88310f761fbc36e8b790c420ecc88f450589d214142bd86b123fe20c43de880d16f20c8c0be8b968b9707dc2e58a9316620eb41168ba707e23eba2e5c65316360d962a58ba70f0604c42008bfb06c90b1e5a38653058e2f3c59442c7974e0fc48d68f2b20490a9e03c81f703de3fb40d882a70af632142e542bd8b521a0415e82c7187a1c2a2e5c32d1662194c1b2cd9f23590a9e5a38b29051b194c5e741f7a54618ec320863d14e507be03c81ef16ae07bc03c81b1054e05f48fc8b3903ee2d0a0f7c2a702fa06c40f78fef0d4a0a3454a8b3f14722d241d68364851b0cec1468a2d145e172c51b428d8d4a0cec14687bf102a1eec842855d16f213944b58b268f7f0eb45448a930b971abc842865322e10a362e58991151507be153817d036207bc1464561a1c2167a146c7f9145a28e40fb8a2e83df0a9c0be81b10ac20cec35281ef0fee205441887bb0b9607dc2ae8b3d0d1a0a322e5cb35168e1abc146c6530dad07be2b0833b075a07bc14681f71511158619d8b3f169213b484287bf0f861ed441b8fd320d6158456e428d865a0cec0f781f7132e0d4c0998b2683ef1abc27690850f7e1f0c3da883720d61b5c1d98653128a3f4c56d41ef867622b459a8b47127222bc35785a90ca61b5c41888370fba1fc43ea870b0c3e167c2ce82c1051a07bc0fb84c91bf242243cb912a86cb3dec84242a780f20d948b5807903620d941538fef151e1aa42c691f916aa2ce45ab86af23f90d9603c90d9054e06c42c78a5706ca0ccc35e894507462bbc1df82891ed6049c4cd85511fca0c740e281c107e205b403b827d1ee6172a1b2c1b1054e295c1b283b3073e0e8419182890d4a0cec53e8a1f145a28e45178a370d622a0253ec3ad0cc308b4330436583620a9c1b28a568ff315ec86543658d4a0cec1b287f925422b6c35890448ff30cec35285a90ca61b7441888330fe21c2c14483a3064629f450f8a2d145e1ac427687f894fb1a941d687f694af3fbc4e18a5706661af44a28aef0766266c54983f1204a1f6c7b691950ca61b7252bcfef1386295c1d9839f064629f43528a8b152629ec54a8a89150316a48ff84ed1d85295e7f789c314ae2a4a53ec6af0d6229f252bc5a90d4a2a2c53d8a9515121ac47f8865309da20c43f8880d1d321c2a4b5c1271297154428d46c78af615fc4a5436586762cfc51c86af075a411219dc57b1a010a9e153833b0666055a153c2b10746088c52b926f0ea60d9435c82a701620c747b580170362163c3638fb500ba25ac362828117511b1e52b86c706c9295e0d8839f230a0ac401280210a06145452b83c102a9295e158802503621d4c05880bf09c211ac244496b8cd6270c54991691eb91c2e2d486208b9728b49318a2f0b0a395a2c6c3ad146506c60cb81b10b961aec76a8dff09f216342c5857106ca11941968333067600641ef928b229e2e9c059813d0126059c0e145cb832e45f4350850105620e8c00b914f22b2295c2cb80b5012625ac0e141b1832e06c435d8ed51bfe13e42c6857108b20d941998bfb01124a2c7b28ddf03850d9673e82b08363065c03c8edf0d4213cc27f82b1002e10540d88a571502165a0d8c1971dbe1a84158801709e614045548fef23c20e7c1d983a30512139403c856f088e06c422a913d09c240740e081070b962ab43858107032e0d942b74aad8c7619045298d0f14bd1c2e385850b0f5a2edc3d3470ba01e2e621b2c4470c7a0d943858b8c8b971bfc2e58aac971b111c59883650fea20d4835900f17192aa60cb8edf0d420ac400b850109e63ed45545159832e45642b7517d832e1c5c2b88a57142d45ae951863b0c8229ca86cc63d2545434e7d690249ee70eb411690e5059a1d643f24f65824602240e24edf832e15c438b845514ae) (ReplayFast.packedGroup 6 0x4c1e1f18412a1334264185530584de0152981c10102b521e62548878a603111c2b552f9802a4be297fc1e303394bf60f38158a5f701ac0348cc4a00f0b8c80391629b8f085415d8dc6a08332ac652904119514be60118412a5ef0094011833d2071402603582dd0576402297ac0e700c50a2e071828aa5e7039c27090af09b212a424750f986e22a32832d0f9002a4192978c5b125df18442e952ed84360be412a507381ea41cc0a9511f81ca0bcc18f4b95a23e2e528d6c0fd23593f0e01e8fc2921b0d2c0b081af12194bae01e813ca5d3038c106411582b2055c0588114a5cf12c41f28434a5cb002c007881ea5c715fc970c93703e625e296fc2f721463e3a96ed1110bad4b6e253849b0b39184e2d88612a5b31d1c13e52d781ea055a96ac30104b54b4e34f85d2a5a33dac013811906a54b3e34e856d0ae20fb48fb4ec39d861b6a966c65314923382882c4cd07f619fc7959104a59735641af8e08834306842ef52c9876608d41b752c78fda20d2962c1d507724a6a704d17f2086382294dc0d9093240228dac7f52535187e8da861ea58707cc1d58ddca5833f8407e802693d719144f552bf9fce142295ec18709561522155c2ab053a01da95dcfff04b12156039806f05a2215295cc5f50b2542d607381e921694ad603982f901854ace15982af044618c287dc0fd21f5136e07384daa56318b48b252af8b6618ca5e5c4d10c862f2a955c7a90f214a8e2dc85789f3b19147ce52a1888e18c2842c181210914962738524a53f10e478d4f498dce3d2294dc70b05120b4a94cc7a91f9535663568d58a2c70b8c8b1523f811a123a385c63d0e1548c691f9230a3a318b48e850258c7a4092850c3eb214144e61af91388e8717747398743047d4a5602a800504794a460b591aaa4cf1a94933528b8b3a344c36d52878d4a1fda942c0451f9204e293fc045082149c61988352a4db03ac831526b8af63fc2930c0bd017e19c292fc06f00ea123a874d0e9193149660388075016e434477b5251880e1742926c6c1049a2ba2921c0db012548e62da84050ba148de7cd81c6a46b17642e985b5082148a61228224a44f075c106522582920f222ffc5ff0d45488e68881c6a43b1b04305521b89e613dc1e352178e12076c0f081c2a41b3b240938fcca31f02cc8c7520b83ae0f1a8fec045027947a60ed81bea3c3009c0c98fe09e3b13ec1f74e99880e1242718c40d1d3113f635f84fc9c4f01c403983a299db33b471882bf1c4d3a4e78e8ee69c4b47a415742c9911a3a4c67b82c91c49460603a91809d2f01141ab4e2b83d20e7a67dccef1d2e34141618e3499df33bc15d82c919f533be67782bf1c55349e72b8d2705923b6a8e7c5b50806174278ecf1d0daa3c828e5c60915de1bfa5e2c195178940d627c9034a36f0bc417b8632a3670bc415751ad83be05527a2cf451bd546ae0ef80fd02a546563dd870ea3030f7c013517d85f60ada8b8c1e50202479c0ad516b8266147c8adc6a106a545661b781e502a92ede2d98bb6a29f16cc2eb514b85fe095a89eca170ae119d61818674a25f063488fc1d9038143862da85d69d970ea48334ec595a615ec56a4c6198c23b1421c8eca88cb14040ca846521b347dc2b844658ad615b423281951f65432e360906d9dbe1a8a7f7cf6b0d453f967b58d029f470f747b54ed59daa27127cbcebd1c7a0aec74d4f7b82021a8a7b9c0b301620f2220bc6a7082d36366c685d29ed70cbc19880269d33101474c4edf866a3b7a7b2c5390a5a1a8a5dbcbb70c653b7e19b802689b712b426d4ed5876e2722757c30104ad3aa60dc81bb02f53a660998e7c9713132c2d1494d9712253273ecfbd06aa0cbc0134df995b6197456c4def9ed2009c08f851a971f02342464b8b824a0d5a4a7c6a106dd13be35484ee929b2e2c2c28b8e8d8f1b1c4a785851299377e0228411027a0cac81c4d9f95f60edc56747678ece20ca69dcba91371343e35e8d0e9a2302d405f820c9a1f0cdc1b7420184060802680c6a7201930f60ee81e303852f6e268873697af08340df4bb78b6618dc25a8bb6979f15ec7d14b9989962e625e2c5010ad92ede16b85d305a6020417b91811f1d2e361db8a828df716cc1528633171a065c8ad83a1060607a437d4b8d972e2e325ccc3f91e2d2e5e1529252971b16cc15286330c6e12d48e7846296f31c5c8af84ff08c92c6e32984e288870eb42214aef8d7e181a089c1130a912ab612290b09553065c2b84aa58a2a2e1a540c0b301620f2a53ec3dd08611ffe35787fe93f3139c4fc4a5985ea0f2a52bc6c10c0d29263ee91b2945f34447214a07940e20523dbc7ed0f6d265e357858509da37bc36b49918ca20af24c6c0930385251635f86a3119716ec897484b8b7a091c30547ff8f6213b42c285268f7f193c90647598802147a348d06d0a4d1986349855c8583041c1f88520857b192c35282bd0fee205490b88010fde1a0415d870a857b0af440087dd0fe2212c160870a8643263424840798f6a149a03bc07700f20c845a545cb9d521ffa190c32100ee2d3a190c07714623ed403b83208b8f0dd44eb45aba52a2a32282c58516d50d962a986cc86431a9491b8a8c859b152c3c141ef9a761b6a0d8c7f9075a270a03bc07903de2d5c0f78077036201e45aa8b1f08fe2d0a153c54f0d9907be03c807703de)))) (q (q (ReplayFast.packedGroup 6 0x36fc217539181ca030a925ccb9013e0124062843b196a37940768ca3272232ac0e78cb300da39849c582df249632b29c8c439087632bc65a848109b14e3e1388ca4a71b03b49bf8cb4a717073417087d6a12718b4849409fa6e6303c249814d013e32d424b8cb1271342549bfc43d195d027e9b98c0f013e02ac249814d0292057480c8cb10946165c65c501986b242546a1842d195e176c360811100620d9c653826b203142ae16f82e5195642ac654511184e632ac8888cbaa60b4c1465250b9809a125403680d7086e1bf46578cb719720144655930b270a1c043eb90530e4e1d6c85c937f09a20c449c3c26d19494e160e481cb194205c429980fd02a94e0e65b81712115492e1b48ca6a17312540368ca5249642e4658524b9b62176c2fa924aa173329424a806d2172427c9b7c437195d42e612f827926de329c65e91391d4232b42ed8f108dfb01b465d8437195e0144655930b0dfa328c06b8497009a073c2cd87050fae404439390b926fe02d4884530b85b60b7416f82e31952329c65e821b04f24c2a85cc6fd1946166c0e7806d086e32bc65d8051195600fc06b84970e4e4dfc030825f04f24dbc6528ca7197a084c89c90b9195a176c886538185be125c02680d9016a12ec25a8cb9196601b437e8ca3039e166c3eb8727086e32bc884937f82ba07fa9bec6fd1bc90c3e251830f19714dee37e8cb4a6ef09e43c643d19f0232ac1e88179196d3e0613d878da23632da1e8c0e3221232bc7c08ca504c2329c13c806284c309841e885dd0f1a40448535051a19e32aa7c0c52301c607640b68155002a3e0402d8cb526de09ec65540338a464ddc0ec80e302da05548d6815920a20054650835905ee0c0c17e83011f02016c6558cad1952329c65a825f01b2085c01953778a4602fc65b817902aa00547cd46fd887610dc6078cb70dfa32ba9b7d377267710ec60750cda19a017a856c06b215942d60e481cf26de32e27a6c23f0ec240ac000933a9b4b09846524879890221e2187c49d092e32cc65a807521690ac616f804b103e1c141878211042e1f2415c8ca90cca36947a6861b072a0ac22b3c1d503a232e42b38ca0a6f317bc65d50fb83d6072c65081c721f54dde171867b04be036413c8ca7194a177485390530ebe0c429b8c1e526e205649bac533196d4dc69b88c0f26e705c465b537183ca10ec65b8cb526df14cc417536d84c632929b5c6d519594da629b8cb687a317741e884a508494d9e2a185ed8daa32e22f3c5ed0bcd43d604081c69aef146c7d581409433286463b843b1e2d286621b8439191d258e6b883a9150514d656b83b7160514ae29a852b0d45150650f83b7144514ee29d85411ffd257e143825a923f2b541db8b009237151c351490b9216246c4b1810d12bd246e084810b1431242e48f890b021e246a300c6011c1535c61d683a7144511d687a893088e711c46b8446f88de35dc2398cb488df11d42378cb2a6cb00642175363808204fa9b0c045027d4d7e01f805e9c47388c1388c54a6bb0e8c0f0839c8e1b4d6c48a455b89d21c342ad535b93ae07cc4ad53598b2a34e40615357820606729aac9b924c6276263dc43b086e31ea9a9c54f0b1d4d462e9840ea4b3005c0128414a28713c493b486f82663b22436c86f10fe0ea44364d89824a3b2269ec4cf0b453396274810b0a1521a66728d3c90cb21a49a188649a83101c92f486f874e0eb44374d3981764962698c69b0d3e1812675c0b9016e01cc038934f07960e8266dc6bd0d99336618f82d4984733ac69841ad99b236240d68d40920706b466d48f1984634e21e1c0b9016e0f0a474c69b2285234e48288f1120623a423f88d2a69f0ccc713534d80ea01cc31b534b816e01d403890d0985f0934305869f06dd24660398071123121664348855051e21623b1c407185e1d8a9a4c2d721520b629a3c02309fe4d162b892ff0ad54d0e039807521fd4d061529113267f0b5c99ec0df0121183e30786ff0c614a4e1818632943b134455749c193822ae41148a1c94074a4c53482271405120e24180e10952137299dc6e900a94ce62438188a66f097413e53358b4e2402869c63d21a5264e0878992a667037c0e3500781b2401a998c5b90c654cbe18a82d8a36b0c148da532d84aa08741a8532b8a5e1bfa994c4f30a364c9e2b89135a26a15aa992c4191fb54c8e15083a2a23b005c88e53218082025a98fc32f06a14c7620385189c5b190c13882731c5a17328afc45d22bd4c6e25d84b302fd38ae0f18e2a9bd3034c0678de8a1334c1413790988d231abc34886daa633139c357906b0afe1a42921c03b24854c5e02285189fb73f2c2738fda9ccb0edc194838c8c43194c3104e398caa1ab42714db780e60bf49364da98396073c0e68db69b2f06bc0d48cc2929f1a644a74d8f80d601a46d44d4b960a0edc56c4d4985fa0ada6a1c4ab0865337e66f826304da399266fce3904ce388a665cccb035a06a466f4ccb999606bc6c74d399a7232c2699cd33194d195e33886570ce534f665b8d3d0356354269bcd370356352269ccd4b035634e2699cd330356350a53fcd53197606ac69f4a21835e06b46cb4a13942629fc1138a20942708ac1148a12a60b00bc9825315860619c2989c021026d4c4600f8412a61f3a0c157530d83c20e64006530b8be2095a984c555033d) (ReplayFast.packedGroup 6 0x32840538369195a074407f810106da1a8c1ac80690022061465e84c3196a125c382878103a200440108fcf077a32a41c0862b1a91130e07e8ca1014e0d641b48cad078632c40108257030a32f40a2814f0036072493684af1946030c0738c0f02ca24fc2108936830b097c02681d100d2004400d80210392129438287810dca4e8465a83d1018637940768ca3195643bc0c282b91f9e0e041578ca887a332d425685ec8787029c1b48cad01fe04041b686a3029e008c2fd857d086a32f425b85ec814f040407f802104ba029c65880ab8bf6180c35140a7820203fc010825d04aa03f4650801101560f0c60783d1014e074c65c84ad27490f4606883d085df11441c09394814f028c1e18c0f197a1294026825f00d2029c17740ab80420954261801b0392030c062810101fe008412e80a3197a1294026825504be03f465080690022029c05582ef9f024012055c01b0392030c0e58ca308763792053c1c902ba056435f86a30bd632ea008c2db014e32f4010801101564e6c12e40ab814e32f4008939b00220b6c01082570ef232ac17093a8814f0bbc65682db03920f2c1778cad06d20042052c33701fa0da41cf40a38bf217fa008c2db194e0bb465e80110ce2329c1728ca905d632b405183990046006c00a801105da32f401081c90c56029465c80a70a8a4642053d3990a021662052cca705ca32a41768cbd0c5a32cc30d82eb195a028c1cc8ca107020b7c655801b0022205c651904d196a02ac05380f10046166c2ac90690e361e6c3e584510b120f542918a711961028e65381c905d632b417287091951004665382e519520bac65682ed197a0b6c01081c900220f3415b83370c560dac7bd401185da32f425a8cb3097232c41ea84bb1972413465a82e519520bac65680a5014603c41c08399194241a438a8ca50426004401786fd181d41361768cbd039212bc855504b896a18a4733452ba096087410f852b196d412e01284309d4303b413d937300c536de17b906289b705bc825429185220f741f28cbb09b600648598cab07ca32cc0368cb5092a32dc9858033194603546d893850bde17d465e8ca70cf6012c3eb82672099136e24784da852312dc9d5842c839307240f38cb8839342ec6079051196a1e9482c8cb10522329c0e480bf01621264848815d00ba329400c842f0bb642047508db6a123414465a90bb181e00cc651859b09321e941488ca7009607240f281df195a32841758069212142ee8288cb520b232c405f843d196e32bc29b9094a10301a40ef8ca08f4b034c06b87a4a0b3414465a933b20a232d40588cb702e2017401f936e861f3a0c15b42918522076465142918522130c0b28291061e0f42828c0bf01621382187c30f122f035406887a5994600cc607430f85220c3c3af904f122e130e1e18c0e861f1e9418781e5195a0b84185830509860a446528287057632a47b381e70be2036606c8cb8922f0a4465d82771956034498244c38522329426183d08ef309dc65d44c38f4a303c0178359061e072406880550dd21de40f28cad01a20b8484c83bd05720aec26147a587860a42261cca907021d52148c291181e1e940a480b100c50a460ec8ca302ca3e040ec8ca3019e077c65081e5195a0c3c05880bd00aa1ba437786f120b21cb4372891704aa4bb41088ca9194a43cc14884c31955245e0ec8ca303ce32e418781c902a2052448b857f03fd40762fa82569f0300bc65247a5816202f4866430f8f4a32941368cbb061e32aa6dbd05119752f9e25284a7094232c465c932b19651e969c78c0e8f1b017c607457d897210d2187c57d061e32d22bec051195e15f42fa872f886e32c22bec27505e642ec12b44d781d24312238c43b19610f4665d827719550e0e13c9392861f09e417983b481b31b5465e403399760c3c658803301b232b2187c0e3061e329c13c93930032017a187c30f197a449400c8f9b196d0c3e652878d04be0c3c656913920a61d7c13d8cab22c632d425581d902da4d9c39740d9a6ee329c65b80d9223500ce1e88cbd0706329c3c6827b195600cc257938119690e0e07183830786017a1c1c383078709e465d4383802e0bfc12b8cbb0bea17c465883d119790c3e2388032861b092c13f41dba276329206ccca504be44e4829875f0e7a40fc13d8cab05d6084c1e88cbd01b232a40ec82fd00e6038c6db8cb52702030a06cc3d1194a2f9c15d829321020c3418583830c76036469a403381c6329410981db203a32a4172878d04be09ec65582d121d60aec11d873d207e42041c084d719620f4465e8303061e030c0198013078621dc0a6805c89af038c80e8ca9194a1e3413d8cab05ca084c12f81db21d608ec39e903f05264ec465e861d19661854626447188e2329c13c85f51b7d11c625884ab096e124c07181db276232f42388f81195511c61768ca50426012c659806d197232d413380d90cf64ecc657847121d608ec39e874520a61e5c3d28701225615f426b53b381c605b488453b18606449425c801f018543ae1ac90eaa75f4d9c65e53ad9d4232929d5c52f196d4ea61b48cac84cb0da40ad823d81fe3dea10ac21505ca099411e53a781ca303c07693a5887632d29d1c2dd057642629d0ccbb04f24cea9cfc52302b54e767b3939b8be232ea9ccc1e90c5a4e5e2b88598a72b186c15b53938bea)) (q (ReplayFast.packedGroup 6 0xbcc65382f5195a0bc465481db19620d7c17441db801e030486d41d381fa328400780a319560bd465682f119520e241798ca7042e0364060801101e2008c81f90290532062c30d861d030b15542358cb28147028c65381d3181e09cc07e8ca1001e0bfc65682f919520e240c241d381fa328400780a3194e0bfc65682f919520e2405980151cbe061648b8dc71949028e00780b3002a028c12f82690f19028e06c800f018203f465080690022008c0518cb9094e06146588827122e42b465482fb018e32b20c2c9170bba4eb2051c0230146126c25281848147012c48b80d9001e03f46508069020203fc00880230e0a40440518cad01b203f46508069001e030401191271962177406340a381820bec6548217214a028c65840d9801e030405980fd1942040407f802303a6072c65c8ca30066303c0518cb1087602962708cb48147150c65d8fb70869003e07e8ca1004603640078cb10146074c8938cb88147006c0e480d901860a546518de503e232f426b8cab0cf6126c0ed80c5014a32b40518ca701fa328403482ef05610a560f88cbd06da0a52177c00f196203640118826852b03f465081cb01b2003c6588023104e028c653804b01fa328403480110036072406c80c3018a1c0c816800f19620a5465981db014a32b408080ff01e2008c3b090ad06b232a41e6838103161554235862f0d46151c65d85f30869003e0f88cbd03b6006c0e480d9018603140528cad0146329c02580fd194201a400880f10bba12949be8ca303961c0c17787610012207c8168cb906b2003c2128585221e062a14ac1f1197a128400d81c901b2030c06280a5195a028c653804b01fa3284034801101e20f0c6588295029e150c1e68cb90702074c8139068852b0f0c65881f1197a128422381db0036072406c80c3018a029465680a3194e03f46508101002203c401184350bb60a549cb8cb8878707c465e80a3194e17741e141f181b219cc0e480fd01fe04040528cad09b607c465985db07e60f0c65841f18c5218b40f886a289b703640528cad020203fc2be86748787076c00d81c901b2030c06280a5195a028c65380fd19420044078849d052a32e417781cb06d74df465142ef80d21d841ac9370852b012c03481d30ec21c0c1ac902d079a0e0483441db8036072406c80a3194e3694655939103b507c61b5912881b3028c653936d01b1076e1358c0e81b3028c65381db01b232a4249804b01fa32840348101002207c465884b7096212e465c8573196632f40e985590c3a1c1c1e1879b13fe0bbc30b8cba83e307c465a80150a8907c60ed80d91952124c05a80a5195a028c65380fd1942004400d84ab052a12b46588cbd197217740e990ac83b7028c07e810103921e940ed8cb5095a12a42b981f1181e033c65184db196d07c665087a5196a12a465984ad197215642558cbd0066328c0df80d5195607c4750860883e300cc6518ca70f4a32d42558cb10bba26540f8937312a5036607e8ca101b2074c0e58cb9194612dc256937b1961036600a80d9096212a46588cb50a8b02d421d8c0f26e6017206cc0fd194201a400884930146329c0258703205a1c1c3cd80d9016a029465680f1002a008465983c3056e0e048348cb9096e12b46588cb50876303c9b8814500b90f0e6598cbd092601a4008804b0e0e1e6c38287c90c361d3c1778559197212dc2568cb1196a17741ea8665099a1132177c49300460054228844f07a611b42098cae81b3124c0788021097212ec25a8cb1197232cc2ac906907aa0bba052c0a3194e012c07e8ca100d203fc00880f100420ecc0e880a503b60f0c8168545092612e425d84b50e0e32c465c8cb30f36156483483d5071203642284545814a040407f85450afb179c65d45458ce60292261c56d08d512562be904b12350f462a1857c878702940ed80fd194207440518ca7009601a408080ff0022008c38183d119720f0c24b8495196232cc2a183f325cd0f0e01180ff0202029407e8ca103a201a400880a3194e012c0ed87030036072424980c307a232e43a083b3004232d485b80e71956303c13483c31962127465986730bb6267c654862d014d0f462518cb107870fcc26041db8036072406287a5018612bc65a40a58036072465e80a5018a1e941e880c281b3186c0538ca8814b32f405280a3194e012c07e8ca100d200440e880d90e0a40441af81da81b3129c25284a1197232c4659854325cd029665e85db01b21afc36080a5197a1b5465c931b077b07242cb40a581fa32841d980a3194e03fc0088021014e32a41af80a481b332f407e8ca103a20ecc0518ca7009601a408080ff002203c401180210d4616e40538ca9042e0e2406c82990c3a32cc1b68703205a062c2aa8fa70bd90db601184a70936129465c8185996a32c42a18f7c81b301a400880f10e9a40fc816908903161294250855519623f1c65940a7873e0ada052c1d10766012c0348289071209041d28acb20a6197c38040a381fa3284034810101fe0044053835906da05141b486a3195a07441e18cb1009a036412680a30b7232f40528ac3094a32a41c481850e0a1e047e74185958632a400a801b039203143d280c300b632d42548c0f1966444430e89cc81b3029c1b48cad003607240c280c50f4a030c65a84af095a03620c2c02104ae0f0c658804d01fa) (q (ReplayFast.packedGroup 6 0xcc607937f000e32c41ee8031195201cc0038cb10392027c6e780c3085a32b417e93ae813f00cc607804901e2245c0f88ca705be001c65884b1196609a425b8cb91cc21d6c0028cb50972441c65e4031800a32d404f8007196203c40f88ca705be00cc6078269122e012403590ad0bb610f465783dd09820a42002c2ef000e32c42558033181e03c40f88ca704d2245c0e480050152373c65480d90bb63e246578031014a1e64827905300aa076c7d440a5800e32c425580d90bb610bc1e780a5196632f40e480050152373c654861d013e1134236912281b302946598cbd000e32c425581c9000a02a46e78ca90c3a07c46538217013e03c416f8033181e09a4007899f0e7a40fc3cb829907021374236844f0aaa060c0c54005814a32cc036800501e207c465382df122e0294659806d0066303c024809f0e0e1e6c65e81fb0eb6001c65884ab04d2176c21783cf04c1001604f80f103e2329c16f8033181e09a448b8049001e072440f8761000a0d6424b9004815332b425581c903aa32e42a18596814b001c65883e526d23df204fccb70926027c65c84990149027e5f38cbd000e32c429793791c15001e00781c9000e02a406c852302aa027c0ad4007801e072465b826f000e0d640ad81530a6605bc21a8cb883b70d6400781c9092d001e2508cb50066303c07881f1194e0b7c13482ef197a10e46578007042a1d0c65984a903b508560ae800f0392148c0aa400783e2329c2508cb5042a00cc60780f104d20b7c11f902b0dd21d143c7826f122e32dc00781c900aa001c85a84251946148c149c16f02a909be0f88ca7094232d410a80f105be00cc6078269122e003c0e480d90a46056c0aa835902ba3d3210ac5dd04dd036606c849d094632cc10a8cb881b3128465a80f103e2329c16f891701b209be1778cbc842b128465a84ad0066162460741f18066303c10a8cb508e2085465a81f1018200cc6078cbb25724dfa10accbb03e20be46548301197a03c410a8cb10bea3134659861d04dd08560f882f9195201ac17f8cad060232f416d80f1122e00cc6078049094a085418b8cb310f23dfc30d85670e0a32948478292862f07c417c8ca9060232f430e80f104df245c1829387208108560198547181d07c60788033181e072410a8cb5206232cc1378cb104e607c2137c215196a072425580c3003e32ec2fa8f8283e3085465a81f11f3232e20f8c215196a03c400781c905de32dc65e81f107e6073c651816f02a507c617183d5093a01b448b8033181e012400781c90e021e2c137842503e24e7a137c2e3122e01b40198c0f00921c1c3cd81fb0eb6098617183110ca21364236844c842b32ec25380f1122e00cc6078049001e07242fa83c3194a32e4017826f0932085465e852b05c609741f98cb7189a32cc0368261200908562fa81c90972136a078ccab197603c410a8ca705e617d41e842158066303c1358ca50b3232d465580f1062e00cc60781c9093e1ba48158215214e32a465e84b92151127e0198c0f0f4a003c0e4909d02ba127a2ccccab1f0e03c22c4c1db0a8f10e465741db89021372078c0f103b61382078ccb1006603c22a2d2ed05ad076e658831703b6030418f41db997600cc607825f04ee3294653802f0a8a32f4853874520561e3c3749119194610ec65a84a91966076c73945458066151c60743178066303c18b8ca70a8a32c42bec5dd197a151e17793a48a8b176c2a28cb51c363e24626848e8a8b00cc60785db087a32bc1ee9369086109860ae82608a731ce437844db8186007c21743178bb632ec13b82f31d4a0c5a253ccb1094300cc99d449782ba054a132c2651959125602f8dbf26c900ce0198cba8523401c65e42618a6e0552019c4950a4600cc65a82ef194a32f465b81710a6e433c97a90c3196232ac13c8caf04c2329a019c4950066328c14881cf1972150c65890b921f632ca148c49526d20a4465580510e5e32ba24ac00f03924dcc0aa4291892a1e9424b8cb109420a4465c84990066328c0ae81ff0e4e4c2c45a88b30fad128600781c9093f4da40aa44978066328c85c8cb3001e10dc657803f2302125c02687a5039232dc0b8909f02aa329412f85390a5a40247418ca8892b00cc651800f0b364e0c65c4435839e328a1f9c1d527510f4665d82770a5640721e1cdb1196d0e269d18ca886f308741b3825c86db0fa431842ef852a32ac65d84af097e35f46f280e71946303c1778ca7196e0db416f8165122e0d641bc8ca486db003c0e481530a9e056a177c0b305d317c433942b187ba449214ac4af048303b427041f186d24daa0edc00f0392148c0e9c15502de32da0c5c3c7194106160768db681e34e9460740d98bba3694004c00925ca1092051c4bb0b2d0046055842e801f0044078802301fa03fc0808ca100d2003c06c80a3197a0bdc18182fd060232ac6568ca9194e245c1c4804b03a6061465883d1197212546599069093e409a0c2c00f014632f417b8cab0602329c1338303195a0bf46548de7001e028c65e8301194e012c07e8ca1060632b417e8ca90712085c17b8cab122e03640608069002203c4011873d20a640fc81487010532062c24e861b0309074e0518cbd020203fc2be40a3801e028c65582f505e20bcc6568ca9194e074c39e81db0bb60d7c12041db83a61cf400780a31956) (ReplayFast.packedGroup 6 0x1f7437382f912ea101c4bf865f0c1921262a886bd0a3604b44b4812b023614644c286cd12fa21243ec86111196432c4ad897f0802134411584d91ca136c61f883fd21e225fa6d2c0d9096a15e26c9cf6704f935265ea857f1771339e2e082a30c65125615282d4870709e41c185f5004a1254059825690ef01bc168887699ab01cc8ab4b7d96c60ff45be4cbd8b0a2aaa65dc5bf0b8224c2496c05f01660952489c2651226043c4964cb9878a2fec3a94cb7891a442c244443f9f964aac21f4cb58f9a1672659c5a7204532c615185c1245132be7e2931c995b13b42bb90bc99570dc45674ca98d4a434a0f8c54b03e1329e3278bca994b40049794ca39dbe009c2e090369443288467381a919a93286009931097472e8c31f8b66988b095c75282f305a130be31d863f1535303e329863b1a692f26334817e92e72f244b943d387a6112a5f3cfc926c12f261db89708bd317a42c94bc783e6249a5bacf6d1c752dc635386a9150d26f635386a913792b2e3218a9a95532d9431d8b6693cf279c32189ec94e3292432189949493277c54a8377128528762d98a198c2e174a50bcb570c7a2d72503c27715860b424ffc62f0d45273639c8b4e933f3d9c12e8301255d2656547893d06ee2762299c533013632324c7c0e704f925be34d86a1061d258e1db906a92c30edc7f8495389a213345b84931823604ac01346618d5a198248dc6af248d245e22c93468c4318ec31048798c8638e2232c02108c90a4635f8290904f0ae44b1427584ea447a40fc1691f851fce0688de88f9705a4839428b82da0a2a224c4b5256106de0db844883bf019c97d41a583be06923e4c6171b191e9607093388f1f3f246ef478d8d8642823c5c6a71d290cde19b8f7a8f130f9482e47818d724622232c01508c916be1d785ae8ef30cd494647718dfe44b424647618c6218dc25c91548e9b03740c4474580860f7c2428412842f286410b8f088d2f1a5c34f84248e8704c408f88ca8e830bfc12d4739928207cc4c1472f89b2300a394c57f25151c9e2bf83b720891c6e32a85ca8e2b139429342f98c8a0be2382c6bb0d991c0e12982248e034c0c5fb851a8dfb060450346938dfe12222efc4370bbd19d635285a70c9248b2332c6c1185d177e2d385de842f085c79746618b5a19742f0465f92fe190c4c246298b7216f415b460581fe0cf22ffc6430ca6292481245fb8c6e18c417e86728b97172c33f41fb8caa07ea251c517094517e6035905a8be716c493b45ed81ea044a153c6bb054d1666976825b05fe0e722c4c2ad044915f602285171f9204f22b3c2ff04b915868c387da8abf13e43a545478fd622c229ec3fd23c907e6354810d0a7a1aa408681f88a7b1a4c756452f87fa0fec5b3452b8a664bf226ec5772019136e2f892d489831acc3d887e71bed129e41887710f7a19841c744a592c20ea44b944a3808a47ac20a4111822210b209cc017004204e2250c021004a3bac3888414893f0114394449d80861ca224bd1ff08e3410c81240fb81f6479a226d13520f5067e07b819e889303dc0eb819e886b01040484425822210c21f9c05704f90f462bd8560879f13442658b748787287455543bd8c6e0b5c25a9086871b388c135826318890e2601282af056a0bf488a436b82ee415a18bc2a505ad0be6267867e85df0fb423442e3978e2f2216dc12f1fd50a4e204851e852316ec214860484df008c00c813684cb0994085810d12dd09964c78109154d09861168d58847f48cc2d687f2842f286421e8c7e842b11246c9855e83f7190c2d3867f1e5617120f8c4f12639076e0668f8e83ab15343c141d38ca219fa0c1c333030507266dd839e83170a3c19483b707520e320c1c717155238ac50b40f183d2165a06cc2a50c6d031622e86368153038404740a58d3e1a5c1b7409f893207543eb4033925e0edc498403183c247a2008c0432301003e3358673096a18da005c06f01124782004c45702fd001e2428ea2800b001400480ed196a001c0198c0f196e14dc2384009800e027c655800b194e001c291800926ea32e2004c2df0066303c1348005094600240e7836a801300140628033181e15f4004400b995600140628033181e0044658800b0dd24c140b2836a801700446588cab006232ec0e4800f02a60da465682e106ce001c3618523014a176c2f5800b0d4614f465c40a58066303c0e4800f02a609cc1b48cad05c200140628049194a32dc8458cb909460fcc8048e61195232cc36a9093197900460e4800f0062054c1b380070d86001405a853f02220042018c007013e05746558005018a00cc60780310dd24c12018c007029a05746558523006232e405282e305ba32f49ce8ca8814b00cc6078cab000a031400585db1ece0e24652400b89461e2400280c50066303c02484250876002c6f284350fad00c60028033001e4df401b4007800a03140198c0f001e07240ad815502ba001c658803119564c14374924b000a02d41de4031800e32c49d38004800f003c0e48005016a00cc6078cb705264254003938d01dd001e00781c902aa05740ad8005018a02d40198c0f01da40646558f7d1a8642ac17085bb0d8209946534005801e07240038cb10062001425b8cb9039e328c05281d2800b02940028cb5000e32c40199389181d0296003809fa6d232c2018c005196a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c8b54a578b7a295a4bbc6430c1925be017897688cb008c232485380d2214a1cac39512dd1d6627a8758877b0ef43195005809240123c6c0230f1908fe32e823e8c3f18ec30f51d381764af2250c0170941113627c844c81ab03549c54d77a43635da882c649220942660689098a37b190c9664fd59faa4b023c4c6bb0f11220e7ea8882a36b0eb450f519183e62b528c3c0450ded45ce48783b1123938c64b883b1143d2c1e4378e30946f28dc1d48b0693072c1c1d58982a2c741e4349424b84960c4c13e4085810a4cba503c041007a281c13e516186ae0d4419791550dee022c8abc2d9227344e416b5155a4a630c489cc313056d44d678b8ec70cf63c82896c6a32072145493f512b8a6a192c2a04adf87fa2b7a585c3fd07f62c2a867c5bd219d44a67d18944a24f246423e4f6ba0b20d5a097c023085204ba149c32f20b20a4c7b5512388a6233a88fc9b9075a269a26fc4df1b152c161d38b04a2334a5c5485111a45e2a1a887c077104d442e8f98a9496072c0c1d38a8ea20f49840a950fb80ee2c22879c6531235149620c85249e3b16ec78e46fd89da161437e50ef83ca44fa826cf6b06a127ae31d89ea9c572a441d789809b2f03d40bd497fa09a25fa6c5c4af0ce135c60f0903a975b47e45d645f98c3a17e20ccc1991ae215bc3508e2a9ae306642b84d339c561d4a481cd331b2e240c6c54afb87522c02097c4fb022503ee5c58afb06aa04bc07d85ec95f71a84198811290f70d441ab812f1ed5209e6b888271429062e5158afb03162cc23f7c7ef10f543ae61882d9010e48d286ec405004d436e2a684f11d2a434e49881d4a19f41641a94b0994720ea4584458d8b1a2a3a866c3f91701432e46586069b930c5402c8286985f3a946e449c9874e27225d1cc2f15252aa655486451745430e2d890dd07ba2ba253bd0c314ed2e0e5c18be30c7e2e12521c6470c8a290a862cb250c9a28e2861c63b0c8e29d285ec9590c8224925c1c63b0c8a2e0a85dcbd917422e645c250b98aea2f1285bc5752601372612b82f305a529de5f1864114ed137e05980c109bd35f66e48d7c9cfb416473e50b59d4a3abc3194fd184ae3abc7e850b3881a1b7a856d09f0bb11c462ec84030e2142ae20385d8a14f0cec5a650a58b6e24c2105c0b5017e082a850ca3307522c0a84eca3507522c1284bc09701dd2f061ef893089ff13fc2b94a23854a48ea252c4a507560ec45114bad975a2f02849d2b30c692ad60588ab4a123010c0e3508f89e61a8a845d05d004d42267b490caa10f00f42905081a53220c21e0c3bf0782030a82cc13520b141ce839851b0a321004498507389ea3da449884090a4141a62de90688e871a743a1851aa0d31a742dd89310a35418e19991ad073d1276244849d0919417698b851aa0b73b7c1b750598242009a82bc58509da0dbc1d98690851b1914146504d875e2a3a825c14f1195410e19b9158a08313ec4a244a787560edc935857b0302129a813c08d0385408e811808d204d19a63338669018540c63339097096205fa816ce830569240635289008e171f6c3f7870a825b04b47fb502986260c540614f9581663e52813cbe50a3613dc750cea10389408e5f2851b0a4213dc27a84132046010c7505025a5ee104a811c563082508e6141823904fd4076884827ca0330b4c16b901181be0c7a804c28304fe00fc11c5007a35a2e52800d1ab17293f3e0f09172812b037c04a47f18fe21fa27e2c4230af10036006856e9f8713942b54fa98dce190c8da86809e27190c2774dbd9e463c4c2ac8dbc9f4f0a9493e80d8909f065c42784611fc13e1e8db80df06393c4678883990ef53e0625d90d09e23117406286350b723c427bdc74b22be1a747bd4de5832e3fac38b812f1bc93dfe0838fea9ef71174062930d0add3d36626856a9e57108c3514f0d841644fa77dc08109293be68d58c8c9d5b202417c44518f361142751d15d0e2e0a8427f4ea1a416071a74fc06f26c6009c7b48e9588021462739c495054a036431a869f26ba0612737c0e905e20c7a52bc25314ad398e07a81549cc310e47374e2184e209ac7104df784e637da700c4391c01397e1fe85a72316474c8a24e3b8aaa118a70dc6490b4e45826fbc267189d37a61398e629bcf099c61c41d38c76074a6f2c6a109fe377e15683a28ac701142b141e9854a1d441d0869f066607a481d85789b8f1a948de4dbf89e61d22393c6a307364c3a35bc6b70e4d34c663d8c93253e3cca660c57b079d032634f869b0d42182c0648d30990718c431b82fd261d25be17d896e98f73c3463d8c82997b132c2688b0c9867101c6194c238dfe1d3a5b6c54f0d762db2558c0e302f24d7c2904a038c8a3bea4e0cf071df2187474f41af940627020d6cc23035a06bc0d48cc09387270c65e8ab09b6f1b5477e4db19e3e3ce421b8f50999f2d245a88577167d214e033806d199d2146428865310a5268e797867b1d9926161db8b0892fb0c0412a45018d4613fe28084ff004d1d9e4d1863f13150d8e3b3836292ef09c488c4975876a0304120465f92fa05344bc865f12ee25d44c0898509a236c439b4975930a25f40a689790cbe25dc424d193106e21ca32fc14d12f225f44c286af0afe197c268859d0fa21ed438a465f8aa226140a6897912fa14641f88849130221cc32a8831106a) (ReplayFast.packedGroup 6 0x1f248958b0d081e12941ab835102ee1a8437b84d90c2a34c414382830dfe46dc3004917a4e2245c00d92d085fb18dc17e863088c34d1403a846120992c468818c82961b366407c42e9817a02c41744ae58d3a4d347b446ed9c7a34347348ebd1dc61bb256fc6430c922b941db8b0c940f076469046f78a6a352c37b89198b4e171465983fd162d1bde3f08c5e8627061416c424b9dfa04e6638843b1ddd03e607c8919109903e607c813906a20d5c34d832f065a0c4c37b804104961b3489c8a06849704e41ab83130dee01041a8832d258203e48b090df230e0cbc125855309b20f1429b901b017a097494f84d904122b7a125c351065a0cbc1258b10862704e41a886a1065a0cbc1ab80f9026a416495c8e950fb2474c189933d16230adc16b413986ae2c4409c803d0ded04e6588813885870b0c51d41398272406c05e80b1055e0a1c30a82e896230d5c1a88fbd0d421a6c1978f6b2572223496b901b0bda02f4058842905d1223694b8b1082af223474e40f981f20d441ab832d2582055c37b918721be010416b82d91cfa0f14104901b20a218e413b8e79191600cc6fe89729917322c6384dfd8a6a0d7c8c88d9f07fa37f273ed01b20a2124480d90510aa614dc1e282091cfa3d9c94f8adf878a180c4ac853512e60d7c8c88c2d1b220fec56f4e7da03641442a985370c2a3b020abc3510d420cbc1ab81351cfa1a6c198869f25724af40ab52c196221d1c07282d8a57b17b41f28427085217ea95cc3510662152c0ab52b38d7617b290ac6a524294abe49c857b1275433601190cc855f02f4058831c82273b9c63884391ddd03e608983570dee00f47da8351065e1a7c07c9297055d0ba618e9336855f054c05e80bf055e0c74319828705d209f294fc0330c054a5e058815282270d5c96b8357026a0d4434d86a101f2152c0898fa3174d4a1696b8356a4e3245c69c8026a27b0abc00750cd88c24d1238dc6ad0e3541de2df90531f6619ca70ec45b0c6d366e0fb925f084529ce89e856c948329cc32386450c862902539cd9b14e619345c04d9b8c92192c523492592ae24926bcd0bf07dd255e323864b12ad2c4602e803d06ad2bde727807a95e72bcc5394aed95da2c445e98d7914d12bce57b8af296ff43345ce4a3b87f60ff451d4b6197360fe45bf4b1387f60ff45b04af7973a2f846cd8b1295cf2bcc57b903315cd327e7a0929f193d313e627827104d63872820cf1f085d3b066988ec100f53bb6609826b1205313e61f8263189d3b960b585489dc33a5c7d14d218eba49c40a94d159a2a3482760c5172509322e77e843d1dcd31a62ac8c8a8c0731a43018439087a3bb2634cee518d210ec77044fd8b7213f482080269adf41dc2fd4473887a10ec760446f88de11cc6b751db9b4a443278fc0bf203527b678f84cb09a227b278fca0910df13344f2429390de4a5c8b5413390de04cc1494c9989b21bfc255848f01061382635c3fd0e6d114e82884d9004611642418453078e476a31ccf1f1ea210f464c460398d610dc6374505899a1412300c5b907de02ac3018601065a4c3c31c4d1588763452228c4510e0d4a5637f8e0b0e9d39b697684db255d317605780b90635316e4ac82671cda3174630843718b51416667895309a21412428c1ab10a1440e03a845b209914e634c83ee845f14e41174c8184c6314a007c00f0c6531e663c910319012b7e56f8ae085fb0bf415750538c6618d403a8422a09f3104728843b1c8d40be02284149cf33144738843d1d0937a66f4826704d6318a6f4cde918a139866288e7708763a12624ce0b07dd25667308c489247256432389228ebf1a5c53e85d08dfb0eac37e430b81a20b7c185875f209e414c94a4e75a05e33ea70cc26b1cf210ec7434c4b84e609c41358e189893313c6248437189539b61358e619cc210f421d8e6c9cc3398473a52b198b610dc62e52ab89a22a7294fc43b1eb14a6632985caa52f145c149c40105252c3e26c82168a2724641968feb161e144a867c69f07dd2c3e34f85bb219d0a3e587828f149d40ce1fe92212065028e93080a2a09303048244a9d953a1a0a563c3fd158e462a289c5130d45437e86f9187a30e0d5a946c6a710261f841fe85c50d1e2fd293ec4d1258549de9108976887f108421f50378dbe3b7c81b50d989e643641ef8570a4db0ccc48b8edea4c730c492982f1061d1d0e3a19282939327244dc51b5a36a29ea925c3b722fd491e039806f015e02e466c523b832e4b3a395c20321e915362a6872aa347468c545474d8e9a0b627e7d1e11f9e009a84cd0af00a20b62713c1271c4e48cc49842dd815e02e418e42bb85ba0aec84c523386720a840cfc3a326ba067a57dcafb14610a4e1498352a1b313cc86c9136a45f30c473792529537132c54d5177a2ee0b5a916c1d902a548a6098811f0dbd3f3e0c98fcf1971486e60c9181171d47fe93193550452285251fcb9f19662d924a4c6410c7628e2489c4d1147d09964898265129147ce5828a90a3d328a41d48af896ef13445bb51e785e60972040c0810185029e05383a4a3cb3da415090b0a3a70b4c16c8f6725b144be0ab912f02b12ec62d38bb0a2eb45d45a545df88620f9c28c41d38ca2177c0e9510f8182474a149c6a105253bde88792309d473bdc7514de59dee379243bc07310ed128600e84a0960f)) (q (ReplayFast.packedGroup 6 0xc721f6c1e7227d0e264ab864312410db656683b715f10cbe10591c485d348442474291884610740399052851f3a8404980b1078d03e67da80f8831703048fd40fb89f6493a07cc0f901f60c32099d243246d03ee012818b01f20db488a829122aa03ec8e781f705d20fc409983ed051e0cbc2298af2851f0f1478340fb86da03e4012818b222a45541c483c5084e0ba4099840303ee0a3c29c818b06da445407c802522aa0ba420181f7052204cc21383c5065e03ec5c585531e0503ee35d83dd003e009436580fa8b7713445264539a1422bcc57688130dce134433f84538ca62d52197c6ed251a11fa174c45303160db407c8291222a00948aa832f17160ba473f874709150ba6011802505d2054a23fd1972339114e31580f9084e0f142298603004614e2213c0f9004a0db40c5911522aa0a443e4842707e20fb2213c0f903160db488a87c90a6a00948aa829122d6367c1fe83ed8a6a1a946a5854103ee18343f083ed0d4a204c4c88a3687db07dc87d88128523062c30a829106da03e42dd8531065e0f7464c848887cf1a6c681436d87ce0fb41f483dd06da175407c916b065e00940c5842708fe22341e282b51dd23c1c4e08b6107fa467223fc357020e17ba213c3ed07d203e4197818b0c610f9e1f6842701f10db607c83ed07ba45ac30a87c906da2e2c1ab81070bde4b041f384d907ba0f1464543e78a6e154a1b6c0f903160fb419783dd0c2a0db41f38025056a1b2c23f44a5a58e45fa23fc0f903161f248b5847f078a45ac14784d906a20c8c58884a51dcd11fe6cf853521ce11fc37b856b16122bec2ba8c848ddb2c2451b8651213912961fe8b0b07f628ec4688b6488ff439c2a086f707522c2457d8a3723d211fc57f43ed8f9203e425283ed0c570d4435090ce87db062c1f6853101f20f7c00c80250c561bb4446cb8b25821802376c4d91a6236c49218f9b038e4a440e1462b81f20fac365835717164acc96b45ef8a6a367c6a58adf07fa488448c453981f22e2c44645318c2a469a0c5c0f903160c3643d8d891f99062e0c580f9097214c433586710bde0bdc186453187d20cbc25c85fb084f0f748b584290fb22e2c2a943ef803208e2197c07507ca21ea149c813082e2fd43f0850683170cbc0c580f90f920fbc33586150d721f6414984271d2e105407c818b065e0fbc0118b8b220d109e335925f091221ec25785bb119d0fbe3e483ef1d2e04cc20a802500460f8c17e921b052a30c21f7d25f247e21ec2df83891c390cbe0c580f900ea21ec22d84590cd6185435c8c5e83171f240c580f9065e391468181250d421a7c4b5840f07de3b247f2432f8f92062c07c832f094a3f3443d80250046006421387d90d9a107429c4427a2d6109c78e8552865f1f240c580f90c2a19ac1a8832f094b0e2c2074461816602d433944278cd60cbc1a8441d8cd6108c31580b920ed0cbe350869f065d05e69218179038d0cbe1f7934d10f50b8e17b831c831703e45c5818b096a0b8c7c791d285c7062c07c807510f6136496083df0c2a34c2147c6a5051d062e07c807510f6006401191ab140e054c058898c81f33ed407c417381da0c7207cc7c901f2062c6cc8351065e39140b98085122e3c54826841d05c611841a883571e2a12941e28169084e3c3405f90510866092a213c69b0d42109c7728f8b0495129608384a51a95109e7d18c4d084e14c2252c5351b3e0ff481989831b8e2b9c1db8b1485c703e41718356883b03e4722818b02e63c54826835706a2366434d869f0d42440c70e9115053e0b8c20e85fb20f202fc25d8ee517ed0b8e0b587d882e703e40c58351065e0d5c722817305860adc05980bd018210d49a4417381f239140c582c306ae0d44350869b0d3e366478a904d05c60a7c20784d9094a1b3420e863107ca085c0b9827b05b1107634f86a10c5a107433944a586a20cbc1ab81770dd90b8e30a87d912ce05dc20782831af21bfc7b7863085874cfc16941a38d4a20445758faf0fbe0ff451f418b961a1f240d1818b15e603e472282c315ea1f6433581f70a6a12941e2835706a2041c08c86a10d360cbc938902d051e2bb4408881309a21eac373867f165a21041714af5961a1f240d1818b15e614d407c82c315ea19ac0fb854f094a0f141ab8351023204a4350869b065e49c48168aed09a232cc147c6a717e60a3c5cd4cb3975a40320c5c7c9034607dc25286a50da21ddc586928d03162b3a57ac6150d7226fc57a4c5f8b763f1c8914af586ae0d4409481770d3e0a1c141928905e60c7405a80ed119e3e8c24842c38f922c3420781a315ea12941e280f906ae0d4409486a10d36025c81684d908c21f6433586f705862c465798aed09a23bf2161ce3d1a1a3a6c1618ee68ddb1b2c300c28723ce0a0a230c35702d603e20d1c0f903460d5c1a881290d421a6c34f8b10834703e465983c50c02006404b85bf0046009407c8c5f1a421f641a886a10d361184366913d034602f47ca91b7227e09e43764d218fb21aec6598025004600642df84fb227a118464180bd01820f9481e4c5f81f232cc3008b0d01f2153c1ab835102ee1a6c3e4840f09b20f1462f86028c032c343e484a50a6a44ac35286010fb2352c7d689188c0303e43008cb386ae0d4408c81290d3e0cbc9a6802698bf16fc37f83e7190518062df80f90a9e) (ReplayFast.packedGroup 6 0x53407c92310aa21af4290851b20e60fc427286a1048a0dbc1d9882d0c86192c667869114bd20b66548faf048a1a8407c86a517361624221c82d14f10fde53a814d01f248c42e184f3088604ac93683f71a4e07dc2a886bd20e61464847824507e216942e2814902d21f6c630827d1eda0814654904f14f32a4c1168a6b14f1349e65d8bd694eb15443ec4a4d8b8629042ae80f92462154435e87d909b20534693812b122e293428c86a1084a05a410b4a4d8d4a170c1f8911d082632a481c83e3066629345499335058229d248bc4f3122e31f4983926e9a4f15443ec85c3148203e491886a517ca252c290869d09ea0fc4209805702f6082c23185fb155b32a47d79335152608b453a466989e629ca2aec55d0b8619a4370c1270aa225ac839902305422ab2334c55d0e56049c7f185c30aa2266c4b587d917ca408c88e8a7d0d3a13d47b484d90b1e19a40a48469010e19ac16c82d7097a42a22aec5c30aba1b84520455d8dc21572681c88724492e6e12290b11736253a370c55112d641cc34e86a1048a42c40a4894f0e12340c03b455d824e3f8c07c8d271ef615444cd896b0fb20fc427286e102fa15747c7c5ab058e44647c0c4d103f515763528815266a1eec53190a70ab9349e0938fe301f2170c7bd858f0aa2266c4b587d9223a4be434e8f6914fa13643708d3300ae010c101920b00ee107469389c3045a413a7bdc127088715445f242c1845a110c1608ec094d729d4535887314b93de622b90929d831a9476044438c96110a7bac7dd0f521424287868f21c53dbe2e189189ed7170c8ff4f1da2d22a4a124c283050e092418e8f9126652df61fd8b7c9e23443c8e249f787fa27da11cc24d04713c361508bcc9dff0d1c5624b6380ae3bfa58bc5c50c1a1a3c2848b6291173dd4222488987fa0fec58b472b824e1caa443c0c10606462243fc5c30c86285a422c83d110e2114445887f210a222277fc08b025610240234c498802445422d8c489de7008419a824522b13b4e3218649164939f601f8414930302346b98e7d03850a8e15192528eff2604318450788b6009a190c08d245e494c6188d7303860a7c15183b501ee0c7c190848c83331dfc34e8198869b1424287834d0a0d3b2632784e29d83204494792149d5b030422b8e9f21253a86156800e9d3f115c25784889d2b12a48e24e7d81ee47f20c2d261030a470c5c7419988ba306c8af819703323e0270dce1b23c1213e0cb884f0262158c4124e79a3fa001c0e34e01855a18ca405ce01101539b61338d589c3b48c43278655254638aa70dc2ad11052b2e22e80d91f4e1a745654b759ace2dd43ed4e058672162215bc2b722ed38061a192149bfb32a499a8b588fd7169c3ef87eb23aa359a4e0c6431381379611692149b4b26641d78ab89b2307b480b45898b8216226c4c4f321991c0e2de87028b7f16fc70e4d7989ea3a526bbc6451da534f60208e9e95973c447bd4ab19f722ac2394c6af0e5108fe356823e93131924565466981b236942314579854a15e49ae8669001d1d9e4c487669a6f051436f424f849e30ba699c12321212af604386de9453191c3228a289407280c55e864f2541348643e88d89a2b1a8c852851a856f010415b419b83364362681c2450b11339632e89cc99c3420c1694cdd827e05ea66cc5d7185e0292665c14f081a101481b4cb794fa4ab425e4c8b881a10146454c6189e631825d5c1ad19ba304c5d5890299330a848444703866a1c0a645c11f206d05e6278878320ba053c09b417782ee05e2644c287246a00fc2ec4ac3958645f41b74c619aee29ca62fc1e7226d30b69148c88931318ec3228988983b4d5c5394ae597f62b92006c45d183603642fd84bb017e00321dec2a50779305e9a08043062d2fce0bd81d902b52f5e22e8c1b0bf611842578cb6976b19545014ae58d46423c5728d6f055a0304007424f9d4a093c80c42b7858610d405982b6973705243844923a17a18ec4914b8b80de02bc5eb4b8785460ef257ac5b315e92dee36f850096ef01bc0578cd8961745c42a44a07940e3faa307c5b90c1d1c2e3858ce09417134477949e79616279c5054b65970a19245ef4b61a5da4cc24f3c64513cd2c563238643135d1fc67bc87f1175d27e627489f8962303e498f8258961b0ffc70d4b0b8c92279a584c2591cda49ea57dcead1a790a3e14786e0924b260c5a644fb89f6249257cc4d109b911ce63084732561067e152819e95eb26342eb4af3906245fa576c6a716592b9e2668b7695bf15b40f38a7294d31abc3568bb4949b44f40608d6e947f16147eb498789a213344c34a37999634dc0024a07a682010418b49c197aa19245bd40a9970e0104054808f091202d48ee498da07243da4c1ce092592356207cc6f301f117862d385e0930312ec2fd495794821fda492cbd50c8e29a2490cb45165e24fc672898087130e2449249199232191c3258b56923328e43218a32922f49d499448d18d4a4cd21fbcc4d0bfa0fdc7028dac911b30b46c8843d1c010336066845d0bf51f260cb8d331bc91bde8d5875303ca0e7a376c39d26ba0f2a315cc751dd210f477f460381820972102c0ed040a480418e45ef9a2a305a2ead27b0c0114e629c8c1d02ca351a29cc16302c230aa27dc64b0c8629b2229c1d90e010a462e08290884f2ad4006441da36e))) (q (q (ReplayFast.packedGroup 6 0x487223cc479012a0fbc29745c98f1644041a187ad0fc21722297c52f07ee2d44324c73d167d14be1fb8b5a88f302541f7826108f214bc35286490d5a2d045a88b370c86195451f464981f214bc2d3858f0d4a135c6678b49167e2a5435e8421195a0c8c1a184251c9114be5a68b450d4a2cec5ad864315f109865978b33164e09845954479812a0fbc2b084790cea2c74592852f163111e63528b4d1642192440987f70f421f3c32484cb07f611e422391d70bf9158627991ad0ef50fbe30a824d0b720fbc92645098d4a2c32238c65308e21b62272c56112ed116e22d923e881335e46f7840902621482193d0711a69025619380f9012a4d3c78a886c864f053404a934f012a1e1c07c832709ca0fdc45344e581f202543c383270c8602ec05c80b700ea01cc35285c3107a15447258587079226fc90686351942234c40a85190b4e1eec272894f242a21142848277045a1acc43b43278d4a224447b890511c622842d38327195a23bc41e88dd07fa1a0a3c3c0bb017201d400f8073049a259c30a842d0b0e18223b8c64b1bc9073e1fe81ce8e7b0ff431e46dd89a21ca22e2c64309a21674404867e8883420448d429987fa23420d1c3fd2221025614c81a308820fc404a83fd01f244448b7923f183212a404284e0888311040d182990b8a0ff459586a50c862cbc349c4d1089d17160d183fd05322cca297c6430d4a35a2284c5a71015135e26886430d4a113e32a8d348883113c04a41a3829a068c14c809501f2110413f8f8f0572135c28489770fc61ebc7c08fcb166d1426367850884ff1af4126827e88831b3c07c8b33167e05dc22041a3829a068a1fbc6432519068e1fb852f012a0fdc22780f90b8a2ecc5ec81a3157d171607c83f7012a113c2e28b5a8d07139c359878a8b8b18f42e28aae8c7b1ab4210857f1fb517167ba87b30b13106459f452f8c861a9440887ab10261f848a2868f24b5123e2108b368347169c27386b31f961eb43d787e10345113e35e824d12ce09fe30a814504fd0a5637f8771091d09fe13f828300ae232c8658ae90c160a541ee869287ef0a641fb8b3316563e0459743f78532025459986430c2a259c12686bd0d4a3eb42e191450b4a09fc14186070c160a5402b916283471a942e483430f0d025614c8889053202541fb81a3089e05dc15c814d0a5d15768fa8a868a5f135c28489771cbe1f744008f81176a2daa284c25f117e2d340e7c4d1190a404c5e587910f9e200496d84450b461a0c02480d1039e4a9226bcb2f12ee1f6c3f38bb1164d113e0bb80f9166605342208b3e8887132c39b44419f961eb43f08ac70c1a3bfa0bbc7d90c2a09340bb43f78b862704321864905322d9c2e190e701f226241fb8b651eea1ecc20c814d16dd1066273857f1ff10fde35e824d12ce18542dc8b6f0c161abc2bf932483470a6435281a307ee153c6548441102620446e387e10f421b9c3d584188883170c20786a5266a136485d43f787ee1a9440887ab10261b9c3d087e11b8e32a420cc5c50d1e16942848b1714062e7a1fbc6a5102620443f087ab0c1a2ef47e58ba083471af430a824d028a1a94141804f00ae232c305841910261e542204095853202543ec814d034614bc1fb83fd07f62c4c5af826189a215fc43c41a38b86290407c8f8f19b613642e1840f01f2068c10b924304f61a94517928d266a29420d1c6ff0d2e382c31881a2812b0a6404a824d046a170c52080f9088614bc1fb8a3b07fa0fec1308a9688873e3c352933510264a343f08aa321ca294204ac54f012a05de0b88282812b05c413e82990d92051430a80f902ee48c42e18a41012a0abc2218333229a05bc1d9816b089e0fdc29786a50b86255c579444f8b86103c02385c3081e1a947d781a3266a16242118f2b12ca14043a48a3688870abc04a8305028a03e42e18a41033a05ac0b7844f0a5e0fdc22186e72409113e07c92310b86103c52086a5146e3ebc99a896482ef05dc365828288871a94413881285c7118417141a38d4a068c654844287ef170c5be42ed89a246f214cc3f709ae29d45528a79029a11b4095855d01f20d642a886bd1af241cc2188edf042209141b7814902d20ecc13e90292106124c1c092330542155463e908f08aa0b5c1f885a50bfa1e942ba82990b8a0bb43ed8e2b22f23db43f742998cd618f4321904f177e2f8c14c8fde85db0e042e287db1eda32a482786dd05333984176913b0e7a40fc3cb8299089e3aaa53cc14d197629e427a8c48954b15741fb84d70256170c55283330aa21af448b92331c4e3da481c8518954b15741fb84d714ea2a9435e8b9b004a0ada5cdc12b12622e6c630ce8305852a9608d812b197629e40a68aa50666106c8ed8fc4954b13d401280f922ce36242a8851907e24604318864f1da61a9440993350fc2429c2e2868b1fad29e609589311dbe32c226bc3f709ae1544290851b20e61024526c24523ca2e6a26bc3f70aba170c26c8a75029a2934335855117ca252c2c784f50a42104c65b8057008605ec16c8f9509ad29362e1855117ca252c34e84f50a4235bc209820b00ae05ea416c36f01363fd489b469189e632ec0f1c74b183603143bd8ab503c633521fbca4d0aba0fdc348812b0aa21af46bc90731dbe09141b78149238e05a413e928921063a042c48aa48d23157452683f714ea) (ReplayFast.packedGroup 6 0x412a23dc6a508f626e41a389d305da13444ee8a230e511c2e04a86a50d9e27242a584f10a320fc482e8779012a1a9448085a5211210a46bc92a70aea35dc4e746cf939211ee41087d513a6134423d45478d7a02542e186190d9a152c04a8a490b8629c430386190a8e1344367870b0e7b24fc1bb8a908e17359c32a87dd235d1b3e131824f071a4bd474345479372276c193834709ad0c9e4e989d713be276c6a6887283f31bcc0fc8547064e068e04a814d0b86068c27d822996562b1c59b41a384523dbc0d18b33158e2cfa0d1c6cf06121c2c0d19111075a2f6c544470b8d4a3092367ca2b158e28b2114c229223e3ebc359c3fd13a10c9e0fc814d03f2170c35e85510d9a025430c86950a8e0c9c2c7831913ae2d445188b3716820c242c28e36864f07e42e186bd0aa21b3404a86190d2a151c2c785c3012a186483483190d4a38d472b8ccf0c8613447288ca509b231048398d7904e6094c7be911f064d1a562a8906909e631f45f28fab0ef249bc5e093268af324544e889df0ac30ff4284d0130f221f3c28441f98de607e2263c943123a45cc505434f8e1a275c8dc89de852748f450a41f9812a131c2e18a71069e07e4524860709a215841498927075a2472149ca490c0e13442e18a710d4a1584149893483f3447c48a89b903f227421a7c0951492170c5388607098e1af42bc86950a962e9c27882cd0d9a0fc40228107023e18642e6913111961d0c3bc87e50fba0c8c4138409240e1d94400834f09b21344641867f1c9a40b4549861d1c511a5634a80951492170c538860709a21584493891d075a13722b0ca4906320ddc0298a15061238cc97a8c3889bb1344352893708f215fc26e8d77127215844994695812a447c04a8a490b8629c430386a513a60bb4268857f09ba27746bb89d50ac2273a2bcc0950c0e15e40bcc54b02f1181e4eb8a8d06ee24ea2bcd2311492170c53885788b53243c1bb89688af34a1c3e784d10b464b8c2ce4547812a3daa263c0950de63daa174c2e909b10a4e1fe82928453190c32589b4835f170c0d7822904da09c41158a1b0af63192252ce3704e6310a245ce2f04e630ea237ce21188503360668c4b1bce30da066c26d04c609c46234095819a11bc07c934f012a3f348b3446f819a02e405b8095094a4d3c23783c90b7511be04a80cd003603e400980b7015e083476781370b86129447d80bb00ea01bc00f801d2136138426384151076122c237854711b1131e25280cd017602dc41e86950b2a4a9a252c0cd00ea02ec05c8073098e19cc31a43d3894a19821bdc33308361d441df873d0af20c5477d40cd81f20dec54a80f9019a02541bd91a10b520f4c1a3834916ba181c5ad824d0fb2185491581e50eb2152c15e8b3320120ff46ab4607866619743678b751b3a1c2a1bdc0cd0b520f4c30380f906f5181e0668095068e0d2430387d924560794359917b169e1d642a5903316551d6673190068d6718543ec86b30a960af46ae46b3a456079430a852f1cc60cec2c78d848c0f0d1c19986bd124a1af41a3898305da2d621e9c0f922160f4c1bdca93151a097c1ac837a87a70d1c1d3907f05da2c021bdc3d30f321dac1bd45bb8d7a09343ec86151a1e029433286070a6e49840aa45a98b760334367809501f21acc199841b0ea20a941d983bf0b52003c39e91a11c5638748bf88351e92444a39ec1930846021c18b46b38d660ecc07c80cd221616ec15c80950e7a2a343ac824d0fb218541f785b90a962bbc653855c8e7b03e406686cf012a097c1a383a71c122c0444d8b050fb20fbc2a581cf0ab91ace07c80cd0b760ae4885873d151a025435980f9019a442c2dd82b90e7a1d663ac80f915211d6607c80cd2216134404a865510f22f2c2bf855d0d062a2239ec0cd012a0d1c1d3889911362c0412f861f160a1ace3ec861507de14dc332461f8d9e359c32a8e091ab21f6c3ee82eb1eda20048d4867f0d02160c94d45bb819a025407c88271dee0b1c199861f076616ec07c85ab0d9e134438d461f81f2209c1998ef724560e7c8d68f8f0d06068a2ddd1190b531f641f785b91ec90f4e2d4865309a244142e285ff0c3e16042bd83d28ac70fec0fd42bd849a03e407a92eb050509be1378758853341542344261866a32c2098c1310ac6147a066c0cd04c20af443f85bb0532151e35283f7165e1acc22788110b4e10dc2a3429990fe2ccc14c8b5a8b77033443f8261057a1a942a584f10a320fc46fe42bd8fb2152c43f873d07ee1a9459888130ca63ea469a82bd0b751cf643f86a510221f7c41087af01f22ccc29e8a948db341746bc84091dbe0914741836f24a6079403b8f7321064072130c0cd04c21a56352887f102a1a545a087ff166d1a56352887f0cea0cec268900c8ceb1fdc3d98b3f199e2d2435784ed0a4d098633a82608a5f09348d68adf0d7a1a74350904284c302542a987d90a5e098233ac0950b9346b462f866888f3250449d89370afe13443578b1a819b11e435e809501f219d434186d907ee0332284c4d1111503365a88b5b0b4e1ab41fe8509152a170c7ba85c9164a1f3c5a484f908ba03343a5869f0aea1a5424e46d9965e2ccc26b8b2a8d6707ec2688b2a8ceb19d423c45c989d21722341c54b09e2053c28c82cd20ba328c211878d07ba1dfc7df4675849a1f6430a85b90a6e)) (q (ReplayFast.packedGroup 6 0x1764388878f007e09221b2c0a9069e04cc35e861706c90da64a485e482671af430b86cd0b8a30b420684070afa04cc124434f815202542c6891916960d3c30a87d906d2152c0d782bd0b2207ac0e3874704910da604a83ef0a5e2ce42dd8bad0d5e0ecc82286a9151d0d3e04a8b57169624642c6834f035e123c54783690b36113c5a9448f8b522d2a1a7c34f012a2d5c48c858d01521af42a584f10d062e9c82e86d908262a3c1ee92a70aea0da635487f7106246a45a9434f812a2d5c5a589190b1a2a3c3548b531ad22ce2054c55d25e2157410480a90c0e2d3430b8cdb16a219541a7854b027628743358e171b0e058449d434f8152181c2ae861719b6154c5a88b4d0caa181c30b85c50b661a5c335848f1e8102a691880a903f22924149864706d205e41c291b9069e07cc26343858d4e0fdc4de42938526269a1b4c0a903f229249188369070a4b845b881f31ad224fa1c2c0a914920da418c813b246208242a98d5117da37ac485830907090da62e4923104120c9c1b4857b0e1a0a4c18492aa86d30c9c2c7857b0b8502a62ae80a90d7a185c2e985b3134217641b490088153157430b8cdb041202a42a5813b0a6619d46a98a1d12922732299c55d0c2e336c054854b246219245b885330c2e336c2a58a1d139a1a2e41087f70f5e20c449092570af64abc0f9897a8c93157430b8cdb015214cc2ae861719b602a42a5923104122874324866b0d4e11fc5f846499bba3b440a78711198102a62ae861719b648c432480a90aa519d6485864704c902a630b92390b8a16cc2e48f19080e02a461946498c2e336c2a985c50b66172430fc58f0cd6187c4e692e30c921aa478e8c0c8c934b8435792e31fae194c33a461f8b1e082430f86a913862fba30fced12372333a2e2c61719b60b042e8455d812a15745a545c397de3b422aec095123245d4918855d02f216a60d78591a3722d5a2c3c66b1aa9157648c809522ea48c454786a91da246e46a44547989e14162378505199d11be2378e21190113763508c1c894b1a9c35487348917100c2058ede85831af42068511080a41b20d7c6a70d522a820d1c643250d060627386af0afe151a09ecc19171e0fc42238fdc812b1bcc0d18181027a05341608095248e34e40d741a38582170c04a8181027a02e4057831f248e215444281a2835f02dc05d85910b86004c00f8415015e017c62e81af0916129447383fd11b50b0604a8181027a02ec05c80af00ea01cc35285511e2a05342c3934f241a0c7c7b7886d0c6a0b0441087c3108a08ac57588c28583215c1608854827b1bcc26e8095030202bc009805b016e01bc00d80710aba04f41068b8b0b5206b41388c128abb13740c080bb016e02542e1883d064e165405c80af00ea01bc039924714920c7c1498885113a0c2467685591c6d13760c0809510bd0fde543837712690f3e4f8895d13de1bf44e54327864e27521b3c1270af10c9e5458377127108a61bb893283f316a44ad41818de606020e7c64309b906061b3814d030207e404a8327039e2d444eb8643045208ac54641cf839e0f3c23a8b3f09ce462c357857f1e1d0f3e5938b330d4a190c26886af0afe138c58d900d0c9e2cc4951855c839f0ae404a83cf039e277a1e7c09513a1073e32183fd09a21cdc43081ce864f060404a8327079e2d445958643045208ac5558e5f15750f3e04a8181064e0f3c23a864916b50f3e0c08b33012a0604193864309ba2cba193c32713e628144fd8e5f14110c9e4e8832713ee27f431e8a0e864f190c19383f683030d9c0a683670aa2170c04a86bd0d9a1864834869503f21a942bc8127025617348398f69211249bc28c82b722ce0fc41ef817f0c9e06044e0882110263ebc3d186e7079e08ac1368681157d0f3e5048a0313c9060635e81f906ce15442e180950af21b3430c869520d2049c2e6812b1ed249bc83982b70a32426484483df02fe17c432784d90b8a313c1e78cbd0cbe132c0c089971631173635e8025066a094c9198d0306dd17161b385c3012a1af42a886cd0c3207e42bc812b024e41a435290731ed2279c9378519056e27241f8882110261e8c37389df1406273a2bcc5510d7a1b3430c90690d2a252c29086a109ee13d40a48579002e094c88e836f110e0f2464c86f90e560c7c7b145799ed2010c01f82d905ae39bc0bd43678de60d9a2a3c54702c23c3c6b0454789ce167c03cc0790fa1137635686550fd6200c340826d1cd911ee1a3861e86cf0d9c04a8607149211ec26e8475150d13761bb8475126911ee2bc860688f32fd4347890088eb0ff480984d10f2238b422243678de60d9a193c9b9068e0c9a1c2c7f71062274c43989da86cf07e42a380950c0e170c5388a4908f61af41c2854b09e21de428c905d07e2427c1b384751b96053c23e447588ea459c2688053081213646474385812a29242e18a710c0e13741c2833308f22a2426886af0afe1ca458d83b308362a4a23cc37708f224dc20d83fb89a20ecc394438588ea0ddc2688a8915061ca4357857f070a2c6c2ce85c525561f4c54987cf0c9e09b454585b90fba306c2e683fb1509137604a8a490b8629c430386a509ba2a24268882289bb0ddc26e436789e21de4352881512023db42d2868b2286422421492a70aea0d9c3df86d688f70254385833308f6152c278928320ba) (q (ReplayFast.packedGroup 6 0x19dc6ad424d89b219ac23f8c9e840b051438841ef8c761fda04fc09f012a08141308095167202545a58205013e07bc30a824c83df08140f7426197aa2ee45c08b7f08862e72126c6af012a15fc57387290b3a0ecc3e886650f6a14945964205813e066c0548a750aa213641028127133625ac8118be5223a29f427a8f6906f605242c78469010e19ac16c84bd2051081604a824d09b208145ab424d89e6417448b42058b1e2eb45738f4e813f025459c8095169602a404f819b0dc209fc0f7c09503360574124409f812a066c0ae825f03de09fc102809501520d64126809f04922ce204fcda517a22f4c8b6809e849b2ce41248ab913322e4c5e8810f09ce1954210850b0f5a1e9c3f684c111622eb42d2800c83df1af404a80a9033629d45b1855120e60cd41228a4d04c2146c1b785191d06052416982d72106121491985fd0aea07bc12680951671093635e836f076629d404a8a690db620cc3da8529049a10845e8424d8d7a0fec1b7420597aa2ee45ce88ff11fa2b041028bde83df2ee45ef836517c1066e0f7819b0d7a185c8dd858d0d9a15f480341ef812a07bc5a58b57163e133c04a8b4b16722d5c2bf8729091e0ecc1f741ef812a02a40cd8b4b16722d5c04682950d7a09345a981ef10e62cb48c98836849b025459c86bd049a185429788e920ae2d0a0f7c19b1de6102404a8b53012a2ce45a5857f16ae02a40cd808d03de123c0f584bf038e145c60c419b8b52162405484d90c261af430b91bb143a3bcc2e986cd0cd6487c2da8553062a10340c4802722ae418c0cd83c10b77163c65b45a98b12163635e861723761b3420385528b1302548ba81ef812a2ce43578b4b0afe2d5c0f7859f07661f347b6887307df2d4c1f785ba8abb28a4862453393a62a241bb89368453273c1148a8489ab1cf44ed44c793fa283c508919f140110662d9800e86fb11749a243658d5e495c963918c85c310cc79b429397f2307a0bbcc051a6904ce2d98c1a815305dc5a880a902ee04cc14992f102ba2d6c5998a95118e2314102814d167d0a4e04a8b5684932a3c45c88bb16a62cb4102c57f2326106486b88370f661ed426984c5123641ac3d487d10cc635842cf810f203d04ce0bb813301521af404a855116ae0a4c0a68ccf0b1e277c54a8a39044e395a0bbc133012a05dc5a592f1040a2cac35385ab13ae2d3451886550c8e3ac45254205812a2d2c05486bd0aa21b343088293029a16ac5468b4d166e28c45a086a90d5a19543238a3e82ef02a40a68176836315ec2474177849206c426892f102ee191c170417796e205dc2688205104e48c488c8dfb07661c6a170ca2b145a28d42bf90d6849306c405486bd0aa21b34308814d05260922163c57f091d092626882490c8e28d43fc848e849309240bb429389e631f482e84051dbe34520d8c0a9029a025409989190b1a134451981b1035e282c4ec41b1812a04cc48c80a90d7a154436686190d2a09241494133815204cc5b6861725e206c43af8b51169a2cdc32a84211e82155c335409f8caa1ab459586a7089e3f5c46b881309aa1b9c34088b3116a0df4170809f0ed106c6054813316da185c9788e4b03620b1c5ad8365098e15fc31e919307e220dc1eb891b24ae4692263ca5f0c82155c5df43658aae294a163cb5b098e0b1c1b244c78d4e1aa4553436590421ee42c48b32836304cc30b80a91c964bc45b681b10c76191c2688365098e1abc2bf859d091e1f4453b8a430f6a16cc38a81e2898f155c52e448f8b3a344c8d443658c76191c26887f90b3a1f3c3e687a91eda46a45358a6314a2223c1eb41b18266185c0548e4b16e202a40998b6d0c2e4bc40d88365040b13441024365904e48c43c28182840b113c806857f167506c62c781770d52270c605417789a205dc88c81b11c7105de22790a7201904ce054814d012a02a40998b4b012a05dc5ab8095040a191c5278a6f1092296a102c0950b1a06bc268900d0afe2ce2099c095169602a42a88a75012a163435e813309e62f941b2896b20ba07dc48b907324da0914416816904fa0c149448205091a111c1fb8bdf1a9249a45f043f789a2300460f4133812a04cc5ab43658aa213cc5f2896b20ba1a4448b413389a2025409942938b1a32ca124c58f0d52270c60441339232163454786a9196502a604a8133132a02a4124828f25e2181c1c2829314920fdc77b836487ef0e1452484d10526191c04a89950b660fdc81a83270af62a748068309223d0fde1498333104e0e14524836589a2191c505834f889e276a147cba719160b32124c133052602544ca8a490c0e02a4147838504923bdc03b834e866f0fdc4e842498d7a154c36686110b664a5412483370d420cd41998c83227a02cc05e80c100c608342708e79042d0d3e3238a0b0d9d0cde2d982490d7a456475290b515ea453c0628eea851f025409989950d7a0a3c30885b10d9a0b04878428f815204cc04a8995051e0cdc35e8133015202544ca8365069e02544ca848f0d420cd428c905d21b9123e3038a4909a202544ca908f195e0c9c2c784d924110d968598c2c869f0b042eb43379dee181c52484d10526191c08f876309b21194193858f0af6300c806428f8d7a16cc124914f081a101c2028edf15ca423c896828e84931af419b413381521af41a7861702660d940a785d30dbe) (ReplayFast.packedGroup 6 0xa403f81450bae2af416c407f8b9e051403f82f5063e05241e4872b04062ad4199898d1a663a8a03fcc3105b20b4c04382fb02920f2419982a1012208ca023c0a9013a027c132809d0d7a02940548029013e0fc453e824f2132343c4a7836f229a0cd4245807f0d9605ec09191810d7a1364127836f066a05244a7896b229a011c18292df0e9e45dc7548a730b1e151c26389c913ae27ac1fb4047819a011a09ec655088101fe0a4816f040607ac26c896b049e01fc6f48c4f063e39bc06082d70b2e06e42b6850480ff26f44e489d700fe0a3409e865513d104f64de807f051a278422089e2814b027435e80a50b6243c47fe82c10aa5029604f84d504fe292204ec09d013e02540cd409d8052027c05480951696265459c8367165a027458f83f9088502762738b4b16ae13444ca808d0afe1cdc2ce83f10f9e30643d482e90a16080c08390f4812310142068238805300a4054813d013e0244361833524f618441278bc306de0a8414d8151079102460548029066a008404e86c104a61c0c0489158813b00a419a80a9027a16dc04f86bd049e2f0c821809186de0a8414d922480ff2cfc599863d16b500a609e92f10051015633891c0805305e40a68028808f27b44ed89d1087e274a014c6bd0152027c09e8029008e1b3402a8091229a0efc03f90af0aca0b6203fc1f900521af402380910666109458740559d4a4b74169404781221af404f8333015202748a683bf027a10940bc816f005207e426c82b9028a05c40b58055008e01fc1e0831f0926033432f828913ad0276752914b07390246054809f027a05e40148c2f02921af42eb914f0d3e02945618ce080ab1b7c954402983f21af4054809f027a05e40ed8be700521b3484c817b100e1d32014c0a9013e04f40bc81db03f23f2435e8055066608cc1278043007e45340b782d71c8200a202ac17902de04f40ed81f91f9205c404d809100aa06240218011156a13fa02ac09b02923f2435e80a9027a027c622802909ba2dea014cbe702ba0ae404a83590052197c7768c13120606b410982310e621ccc81586eb0476027402a4091813605e40b8809f02de459c054813d03b607e45f384d926a6024425282490cbe0adc0c480b304ae151a15bcc451dd909263358a7d07e20af2048c24907c204f42da8019013602a404f817903b607e45f38fd11ade02d404884d9056d092604d91670152027c09e817903b607e47e48be714fa0fc426c82490a06010c6228547137a0adc33582bd898e27ac1e789f917e90ade0ae83590b6635bc79380c1016a0c7c32f8c130fe62eaa0fcc0a9013e04f40fc8178851311cc62d888d12b20b7c42e885b1b2107e60fc828921c208e2144c08b04ca0b6424882f5076908161028c9083f3100c205823883b7076c2a8894b0a321014498417982f24bc409e4179813e135430381f9149204f40bc838504fe0a2411486450caa1a4c57d83af178d0a2604f814f9492027c26884d5091e15d42bd832709f215ac0a78c4d1f7e1b2c388427f8c0e134413f4179813e1354524860709a205e413fc2c70a65099692e8cd884c3261c4ce42498822497411cc145004d081663c843b087a3c2a0edc69d12523da209ec09f012a04f40cdc14d1329060e2bd8fe9108104f604a809f16962d5c2688b390d7a04f44ca81830d2a2cb42bf86af09ce066a0c1c09516962d5c2688b3903062cb48fc86af174a066e03c859c8307025404f86bd027a2d5c4ca80a90aa215e4366812b023641a42e6907312623da426c8ae71b960adc28c9099230205fc2f88c4f13b104f64ca815d16722d2c30c86cd0aa20922087c1db17d1027e04f813d16da02a404f813d0336184c36186172376287493d85d325a61b341f8869d0b4a16d42a5857d08223224021831505ae455c144810f038e489c8c2410f8cd608240878b51169a195470b8d2f1cba24346c3410f841219ac26c8183040a2aa45d187671706043c00282391a9e33946c0423988ee134459241838cd646848bc818313e908165b882051bba08e480689cd216e1a2a11cc7c70e723772102c4d104ca105c599419b813e04f430b814f0e21060e26891a0827b04f404f814d013e136404a80a916ae2d2c58f8ae70306066c0d78239040a2d4a11cc61504720af404381c5038e0b64126c1d701590816322848f0aea15ec5a18dff16061a4a0cdc09516ae2c7c32284f10a962e9c82e87d908260f745a98fbf0caa1ab42ba84e2830702545a5820922ea25fc5f5828c827b02a404f8183029a1b0c04a8b4b165a066c04682051a224714248813d171e2d0c12684f908ba498a126c333093e2072102c08d1302306404282e8833706bc09d89110335076e7f38840833745d41048b4b16ae25fc2c8819b1a8a076c30a8d5283b72d5c5a986550d5a35541e881db1685066e33c867d1aaa353c6a984af0c2a118427041838d8613c42a58ba7059a1f640a7905d029a1a0c36c8136813f02a404f86130336185c8dd8a1d24f6174c725875f1b9219ac34e85a50b6a081491a84d924fe015c021828322ae0b5c0a48289256a16ec0c183f1049a468459f86af1666139c3c58bf517460d141a18d5c849b136433583f1049a2c9c353826117762e0c71586530da5098632a8c9e849b136433586af049a139c7e5878b0f5a1fd43108a93068a0d0c1a084171abe))))) (q (q (q (ReplayFast.packedGroup 6 0xae4117896e8127016c3e5809318a209c470f409384c609ac620403b878a3ed401d408795ba195456c4041863e284201dca81008219b417d82f500be00ec1688cfb134e28541b88a1e80830f1402d866d05f60c0c17a8de91a7601040498f95010e269c03b86330d3e33ec75483a2810f021c16a40938cda0bd417d82d3078a19b417d82f500b637a41368041037a02e41818a81134e33ec04780931f9e445403b41bd837a39d44d341bd85aa06f47ca40418cda0bd417d82d30cda016c17a8de91a760bec1818d9702f6010482983c5150201dc4d38f3119f50106020833284db016c33682f51bd20c0c17d89c50d6226e401080170766275c829919b13ba18ec268929880b7016c0d6c2ff0cd9016e136805b25da06b41ed8ed504e506b6136805b25da09cc136805b25da3b5413a81ad215e0cce1698cfb134d09d69768bcc835b09b4976825504b202cc0608f9f046617d416984e1035a413a139cf9705a6269a02dc26d04e6016a136c2f32022151418c405ba5da0ccc19b826d1dba0e0c7668341046642bc16c8cfb194a3b5c21b805b04ea3c14246803f07be41340d64337a5da396426d83371cb50d0612c825b002e02cc02f43379c6a42bc16c8cef194a394433d8a388667318c1368c4084e7013c13982711c6a45241798e590bea0ed4827427584ea31dc1388e4284eb390c13682751d8d0c9e7da83c4863f19543298a0c86370e648be40d5901e03543ad430f8c5a3dda17cc55508d50bde242843485cb49ec4be42c18d4a190c40a42a38c220a8a14fc08d08ba306c31a869d053e1dec17282d883d3065c15281e8830b30c417b818485471af487885b10816122c93d8500822f3b7c80140f7a4a6045c6b9902701ee0a8c03882f91eae1b7c2eb8403004e0a8416042f998620bc408b902700e235cc07b871105f20a8c0cb830f0ad22e3c30b83b4862b004c89f42f9822e35cc81380f700e21b1438842e5971e43242b542c1878e02c405f91cd05810a8e17285b323064d0c151802685cb100c22d4117822e2874917411785ca48bc04686171e2a49ec3889177022e480a172cd11062a0be48e782e4862b2e3c07582c085cb26fc18a8d1105ca11aa18ac71105f3185c91742e5978a07740568c30858313845c742bfa36e0b4a0f4c1e922b90af620d82a50d3e003a15bc63b0d6215ec58d42b3854a106214dc63b16350a3e26882f915f6200c0b2879308890a2633583011ece003a13fcaf70c7109962bf8b7284af090c10e86ec835f1a940d7424f83e6168a126c017262509262aa858e8477002c24642398caa1ac47b687e722fe0d7c2f042338d723ff2118cf4d0a9108a62d986fb054a453c1de80c5182d089e278854b0d76084e5d3851b080a41042f6420780260f12101c0131501044699892ed0c1d027e61191c0812b0254009855109ee13c43ec8ab117e5025610481110406185427884f3012a148488d8d11013e45ac7d08205064e14cc2bb8606840713d42788d110859025627892f10a2202520fccb5713b20c2451941119f3e1a6427886a10a2234440888209238a01fc69841db97f60e920e2c1c7038603dc97541ad9ed64d545478227146501860318061016200540a9419b8ca63c1a0c4c077056505e67918ee90daa3c920bbc6391f0643a2006c00d17ad03663a8869f01b1054635483af1025053e1cb8dcc829302f4058831e828b030485140af838e09340e240a9a0aa118a052c6b313b1027e68891c4812b07640aa80150046040428d841480ff071c0e281d725d1016e02d84cb099a29b202dc913148d015625d90c080531a94556401380b6053401480bb0172007c04a88bd268610b402a802919d600a404a805b00fe22f49a180af0172004c02f807316ee027a03fc0a500fe00a400f8013137e10448dd40a580fe185c725409d8d1a4afa02dc6f300fe4bc4014807f268602ec05c80b7015e01bc032801f0036004c039801d00e20254337809d208e016c26a831f1492181c10684e121361344052865110862a4c1bb8864814b3cd47448eb5192a375c76c8d251c22013420f82e504d6072c15f9016813b00a403f9343017202ec337801b0026185c7e68d39137e4d3c09b9167013a0294166861f116d029643e8d210c7e242204fc0af0176138405c866f016e411c039809f06362194433886b10c6216432e84d11d69027e18d80cc813b02dc057806f00e2081c41d8d53000a361c4288d3e80ff00a404a88bc808f383c70b867b1bd900a6379809d25e2027c03f80470d861b342a7860700520274147833714921344856927b09aa02942478655045213643c285750af619141fc8f5919260c9c0bb8f1b1d5e393c70c8717139101fe023814d013a18440148047051e027c03f8607066e029411484d90d962e62052c09f0c0e011c0a7809c812312cc2ca407f813a18440148047051e02a404f85cf213e181c5248385066e135412784d100fe08a426c8645189e24ac19384f924de2724349407fa45e2602023c09d25e2027402385d9008e029404e809f0f0a00a403f809105ea0c7c1018f731a6634dc93740918152027402380a50d7a1b342a890eb005101fe03f809d008e1af4969836e80ff02a404f824e808f011c05280a9013a00a404f86bd0d9601fc04882f5063e0ed42b280b50866085a048c0a50d7a027c02380a9013a) (ReplayFast.packedGroup 6 0x2a1c1fc8561151e0a3c329865515260c4454843bd8c2e1854547856315210ed61a181f306e62a545428645099e15fc132826d0e52454c5338a9307660edc3e7868709ce13b454187f7150e2a2c4278e1c870b4a5479943838c86195411c8954868707cc1b98a8c83e705741a181f30096004c0f0861515b10d0e0f98343075e0574025801303c20d0430b8add09ae2b5a1a1c1f3068609bc0ae804b0c2e004c1a0897115ba2b5c268864306b22b443568f3f23be3b121a1c01315aa0574025826f0c2e07cc0098ac915ba2b5c1d384d684df004c0ae826e85470f744a342278d620c2a098c08d05d2306208fcba71fc60b3400984f10d76152c2f683dd023e3fb41c181311f9a0a8c1a18e8324a608bc978822687073f8c00991aa870303b417443778b822e1a1a1c02717f64c8a183c4f107ba14dc28c407580ea141a151c0271f9a04da146cf0d00ed04be35f812e84e30eb41bb424f816642320fac4d1049d07b627c8748811f0b4c04741e3886229f428e41cba13e4184290407b80f629f431c41a386be072a099cf2f1ea6177474240d1a5960d1c11c82c0817710c421980250c05015605d88cb00a9028e4a1837515b901e61d4828c809b13c42f6400d9ee226b2004c3ab0afe00246bb83ab001211b432284cf04ca196c32c85230d5e15fc00680a30b1e39ec2aa807903ea07b402681e70b2d013625984b717fe2ff4036804d07aa114203cc0090d0e133c357857f00f21682051c00908da133c2bf872e801b186c3298fd7001a39ec0518c06801b303426f8c0280130eac2bf86af02660034004863b0ca609c43528fd6801b003409983ab0afe1abc004863b0ca643cc7eb8831106e1a9435487bd0faa421418389511b322aca004c00d001204cc8df8b55168e1a9437e400d801a00241d5857f0d5e078c352864303463f5c35b87cf0ca60c1c068894106862b6a068c3ab0012078c32186a50afe1abc7eb865301a22cc2138c57f0d5e18ec3298aed1fad078e004813309a209b439483b700262bc2006c35907560024099857f0d5e003435286431fae194c8d2400d97ba13441364009801a078c35c8271001216e429184d104ca193c88a842d0a62004c08841e386b204cc5a986a50c861bf45a2400d84e204cc0d383810a46078c006869d01361dea0f1c45d0b72002435c81e30d4213cc24e84e120a2109a099c2710afe148c36e83b709a20d6413682650b3a1f3c3de90850c9e04cc46191a5168e0a8c56d41338266027c5a2427184e20eac2bf84d10e5216741db87cf0346004c57042718a460e0c268826d04ca09c4591438389a20d6439483b700262b8a15fc5b3057e10621bdc1930b7e108c4418d710c650dde2d3877086df1344247436789a2190c809900a86cb004c655436188423cba1acc4d1058d089e5d38ccb044d0d160098d3a85cb136c172406182e201821a1c83d0d290d060098a3c866f004c8cd41e180262ea20a7c1e1029d00263338008866703e44e9431f9b362902148c5b905210c2e31d929884d309a4185410982120ebc94e43118b724bba186c2e521850bfe4eb82df802643e456a42d58d520eb4146c6471041026604c91e284eb3a0c16b427392ee1f7440087db1eda190c32a917f03f646a4962868084e3193c04f426f975234ec1ba8a7a84db194c132426b94c21432117d2f7128d06f60de84e31526193c2dc90310a624454216420f8c8619545d8820f0cfd08b600983cc83ff495c96386608397284c4db89a5045a271a0e2cd792115060e86d826e81170b64169808b0542009a0c0d2d7225d042e0098a3d151a24ec07c85c70097004c56a80930026012c0e586a50216060c50f86af0afe192c0c08acf038a0e2c4b88e31256d07160098a1f0c961a9453d91b5045a499c76886d10f6605843b292490a4d042e08581838126004c5688125159e0ff42848adc82170ae4085857f0d5e148c0098add09a206f413281c515b5042e35280130306042c449889515ba2b64321847b1ad1042e0c1810b01f207ce0098a7a8307004c56e81cf15b1042e00989c4810f004c567404b8126004c085804b239e03dc0ff830d236a225c5678a7b143e04343888013159e2b7426886470306340485c8ad28097012c0098acc8097042c049801303e607ac0b281611b1a29ec0438ad1024a2b3c26c8add09960fe4322841700960d1c61f4087802629ec5d484cb010e09920f9c10b03e6004c5688125159e0fe45c487cf0f52143c083900083e7042c2bf859f0f9a3db448d87cf0f52004c8f68acf160e29ec5d480878c26021a085c10b0126004c566822f002625c40f986a9075e0a3456e410b8026042c117cd8d14f5042e009809312e207cc8558acf0216082419f813b0ba6004c2d885b31bf2161a0ffd251080e350461641cb80262b5a0e2c64f0b72469c37f817e837b134414d41258a961c12068c6af0afe139c35388210f72149a049c013125d012e3a381c480771d747da80931daa00ec3e58c711be6059402581251229012e01d8fb501263b5402587cb18e1012e01d805b1f6a024c76a8e69009606f475e82df01a21d746f989c510ba0d8404d8db5039608bc37486ef0de21f5c39686e503fe0c442c084c9251508be4b78e3c837b1d7401d805b1f6a024c76a8e69067e37cc0de8d0d02920c640a082b91dc600aa0ded2891c7a)) (q (ReplayFast.packedGroup 6 0xc40488045000218bc0028031116a00f48d982af0442448435186bb0d7203ec01c403da3de019c023803d118e19ec3658d06807b019c023803d1a09011e03386d51a150116000862f000a0c3c01881bb0372120c45a8f87014201140238ea92486306c0d240478a9e1b2c023404583721d5405786cb008a011e0238038815f383401e8f44814318bc1878f870eaa028405740fb8caa22fa057c0131b7502862cd80a10a9e05341e28db68143166c0228d83107e057c3a38c8e808b1b2c3a38aef18ce0a1445f865513bd00063178005061e1d5401881a70002028445a808d015e06ec0dc84831f0e01142cd8d811db23d4c2a78747192a37dc0b086f4808b011446340af8062023435d8005116a18bc1878067015234942cd8d2919d2153c0eb918f22421c9a054c031000a0246254862f061e138426c90510166306c7124045808e1b2c70a40398afe2382018c00500620c3c00280310eaa01a401c8189056a030401282231cce1e0445f92e7008a023645a857f115501166ed8da10bba370a01cc031000a01a4033862f0072334c6ed84831ba63e1c6d7803d8cf6231a01cc031000a1d5401c803d05e205ca01ec1a700d2019c74a84831986331c65f81bf19a20004050806900ce0dac6088267204100e601c806900260f1444a889b076e36ca01cc0310c5e22d446384cf114615ec60d88ae806301a40358da70d96363a002c123000a023401881a510a500c60028123011a00c40d281de8063001409191d100721af41e281a5006100e6002812323a200e438480311b9a44844ff8310806300c4046806900ce484a01cc031000a048c8e8808d00d2019c8e68039242e484c88a8ce70162023403281d7031a071c0138045026100e609183c08063023461e8123000a02340488fa510a6373408286a30b2a019c036806b19f2030425d84b70c5205d445f4005824602340188039007a0244002403d807201a4033806b016202fc0c78cc5054a11ac1ef8130800b02340918031007201a4033806b000a3314669829d0892335c00983cb0daa3322002c031000a0e647b1801314b100167868193011a048c0188039007a306490d82db008a00fc6188317015e3f1c00980050a9e019c2f7400580ce00145f986cb1a56270c1a58cf0807b00e42408381186100e6032806d00ce01ac2468cf910a639cc150829d0636362c6848d1f1f1600f2018c08d00ce01b40c2806b19f20a94429818f024600c42ba8595042a12b44518d19099e231a018c18500da019c0468d1d00d633e415280310072153c68d40398246333c13788b4806303ec01c8123011a0434018814503be053c0c384670152125435e8a58830f0234911414587320a940df8d1108cd0436046812301f605147c680670072001418b82ef255a11a4233838307d602fc25a8d1124de1e240df818707360a6435c88bf1ece0d0c363894d021a3fac4e1418780ce01ac67f8cfd0daa33da0a2c06900ce01ac52a9117054a331207dc08d0072488c046806700da214c0358cf9073234240c782a5024603ea01cc123011a01b4033806b030a33e44298399054a063c684803901f7019c036806b19f245942ca8d1f007b1b5468e4039811a214c0368067024606dc671806b19f20e646848193031e0a84152839b034e000403280fb23c200f460a82d9028a097c01c40fb80ce01b40358cf900ca006407d88cb07d222fc335817481f703ec0aa4185824602340c280bf09660c5c2348789024622d41df88a2830b0c5c2334123811a0194034806700d606140cb881903d2214c0e18cc505420a740c38465024634440c88065032e214c034806b00ce331414e818716f2070c40c81dd070d048e100812308be3eca0eec197259e1aec64684f90d4647dc2c5832d040247aa0c3c1970386206407b845508b2064414781dd030e4d648178ffa851f065c0e1856d0d420b6440b839e8323047c1da4185877a02340c8818501f20c820c2c065030a0a3c22c887a851f01b403383cf1a3d06461de808d07a20644147806508ba0a7c189848c851f0ef404680f700ca01b4033818507b20a3c1e48d1e851f0ef407b83d9051e02341e891170ad20f521ecc06900d623e4483889f1e262a4a1eac065030a019c46386531a5a15fc45586bb24c50f46034806700d6214c662845d0892335c1e7c8c10793194c46343bd918e0a5c45a417582ea0ef467943b5838644dc0ee8668811b02341da83c084df01b413788c9202a23521dac8b5118e02341da829780d201ac451889b05ce1914277879d11021dbc379829711290ed60f483b511450f060368067116a0f043ce88c70dc6228a1e0c8af0f7601a4036870e84df01a403680670dc609bc3ce919511d5085603488cd11e623d410a88e4877f231c03680670dc609bc3ce87bb11bd0ef60098f66876b09bc460428f91ea0a3c58043838a3e209427a8468868733d469685dd1a2d0c468e691f1078d0a3e036806b151a23cc1ec87730c4509be036806700d61b8c39d862283e703643a2831681b30a947d380d91ae218d20dec0c11ef102262448491011201d2092c125068607cc1b98a9504de004c0ae828f151e1584543864309a21ac41c18a910fb21ae430a854b151215fc0de428f8c262a441ac836f151215d42bd8ef9151504961a181f306e62a541378a85099e0ed454483bd024a) (q (ReplayFast.packedGroup 6 0xea036c35700d701ac34d80690062004c35d81c900d901f677e835f1d0901ae018806906ea249c5468079009e004c54a84d100d618445478475150e154403e815b1512079c828857f1e9d01f60188a8d152a134412f8013059a1f2c0668975189d01ae034803106ea249c5468a9509a22a441ac8a890a9e01ac0d8806480d72a441ac8a8909f201aa03cc0fd01fe0e7c0348375006203d41aa8927028e050c080801504be004c5468a730b1e270c2378f8520ca05c45c68e5280db1aac35c8a9515222a0c11b924b06520edc1b1404f80d2013c1af826304be337c1c68e3f05ea1592027c06d009e388a036c06906ea00c462a806d124e05c47464073831603c2036c06d002646ac1538dba80db3154034837504be004c6d190650f9637847f58d63078a06a4735803312e605c41f386cc80d301a40098adc80d301a4009807909a201b4025861115b2123c1ac85751d8a3be45684069806201a2036c01315aa01b4039825f0026012c03c86190126049456b86a50c8611d4043807d159249f41c5897080fb1ae40098feb0a2600ea039c03100e501e60098ad480e7004c03c406980d2004c03980799b3229ea039c01315aa01b60098ad7002611d4567406984be004c034854f14f600ec1ab4069a5e2004c568806900262b62034c01306b22b52018c06906e2097c00981e100da3b140398ad704562b7426881cf0c8611d41768ad906ca2b6c35c855100621e0c7f1810712e20ebc760403195a200c4088407386e201a4009806d1d8a2b74009837104be07841b78ad9046618442a7807280db01a41b8801304be07840368ad704562b7423a83650aa213cc7d5851912e20fc41d78fb080db004c1b8825f03c201b41538add00e72b44357857f04be13441ac829b15b22b6c35c809f061a0f5a036c01306e2097c0f0861115ba2b641ac8ad10a9e13e435d806b86de15d41184069867e0b7a033c5b109a21ac42bd82b7179e167454984470f9a1ff4318406580262b4c1b88a8b0d623ed457f8329076e2d2403292f1168a08dc1b1924a80cb0dc45458b4900ca24e45a18b4108ea3664594406580260dd456940478c320a9a022c52d153d00f6335910d06060acc824403985f601cc03e40318d5e3b22004c4571d3e18c2002c2a5057d00064638001107e011c00287570faa07d445a400580122174023800510e20ec4033806b0c8e0c2416540098002022441f4001800200c442e4001801222040008371112900c600480390062011c0028871076201a40338a75118e22fc32a803d115e265c0da88ab020e0b3201ec009007200c42a88047000a21c41d8806900ce2f9408381b48073002402288808013000444a800510e201a4004871d0ede3b2c7da889a801322d40008895008e001443883b100d2019c03581b3036a07ac0838feb078a226c01c8e65094e1ddc457883920d63fc445585750b361aec27c854f0a923bf473f817a8003011c0028871076201a403388b5007a06d4083814d115600040188feb113600244634001808e001443883b100d2019c45a803d036a041c0d981eb029a00042a88be502f6163c19d91c720be334a01ec71d0f761c843fa871f0f561c9402388b5000a21c41d8806900da1c3c01e88af118201144408065025a22943538723000a21c47f5889b00f2231a022c723000a01144384065820e0194096832b0252046445284231ac240d4455408981f20492018c00100d2019c42388810b5e2292002c8b50002211c018800100d201b404483ab075e226c4578881065a1c3c3e087f5011a23041fa819f07663fdc0028894811b01b403583930c4e22ec97888be81130224018806500d201b40338881115e1c3c3e087c50f421c942d78109036a229441f81070aa20234460809111460b9c4634091a0e60ddc290408d80da40544634089806201a40368067115e1c3c3e28725036a041c7fb8feb112a129c44d40318002019401888b5108e231c0448acb08ba226c1d5800911561aec27c844d20f61d2c1be8c6d020615d40108015114a1a8c27e86a70b6622fc45d86550d5a190c7eb4089918e22d400088470062228c17386450f3a1e843b7815111020224503889a811301a403583ab07221a2440940478002211a018c06d00d622d446088c70c76188c32991b0800b01a4036870f20de49aa000c005000201dc43888b5002600c445781991146193402388810d5245444638fc105cd011e19687c88063004c44a88b5000a21c4000806d006215ec13588ab1fda22947bf855a806300c4440404585aa231a018c06900da231c16a87c30e1d00060098001000a01a40368871113622d444a83a9076e419c3ba87770f8620e43878ff112c622bc2ba80cb115500060028069000215d40098871113622541d4906720fa2582000c89b00620004009806b078a22541db8e9c807b01b403586410c4a1a143684031807a00c4022808d037600040dc806b00260f146f18d65078a01ac0b0883f0a9e3a6a022c00100ce01ac01e820719ed00f601c8013112900e61db889a800300c4002800103120c4405e81950ad240b435d80078d7a056a000c031000a0c3c3aa862f000202a445a8039000e472c45f8c4d1d21001e31786c5118e00f405980bd0552001c89086a30206022414b403da61e15a40d24039800202a445a80671a4613444634001800a) (ReplayFast.packedGroup 6 0x30c1cd8bc9025d04d61f8822f067a064c741812f99f604864d789a5092e26ca038c0710a96004c35d8d99059a01345d38f1f0b2501c65d3854b00261aec6cc82cd009a04bc2788121026a449c4269128804f01c401386bb0a96004c278821280e3152c1194027a5e213c44b581f10d76152c5d381d520ba101408d80270a9601c40098ba7080a3664278896b03aa417435d814b0e0a173c351807916da4aec0b4816703e20c6499081a5019a069a05cce5305fd01e60ea811b0026434c19e80b900f1069e00e887519723b547714071974e1014278896b0d7601c48698875013506962788b6d12d600c44ad40279e2a318401340a98d5a169c054419f804200942e08027055a414c31b84b51c75020615583a307421a7c949406f80de0202088c1450221066e64e8c691851040e088817502064bfa0ccc40109b1065e540818b09c10656094851a8327054417e81750222008497f4191825204420c7c151030506362aa8502830f15542ca41858aaa0f1a029c56d00a5060e2b7805282eb15c402941618ae6014a0afc45500a5054622e8052828b13e4029403b81f200ea064c21b0289016e009805a803f007c064414f80621df2082c3e1020902860508b08805b00c4016414d80620dfa0a2c24504ad04c6092894280c700c4031412d9d7236ac2ac8ebe819300940c140c7818e0322094c4f300a501d603a874e8247157c0294119a01e0d7c11f41118ad6014a086d13700a504267038f42820b145481740fba072251a019cb37167e00c44e980f91512004c5688033167603ec0688b3881f72cdc082803316762cfc01889d30c2e163c19d86551ebe287433540338062274c07d89370c2a29d40348033199a2ce2082cb3f166e00c44e980f915121aa40828b390c2e04242ab8b3d09a2303a084c03113a603e454483a7075a0ebc57e8a2d12f21bec50c80f72475041659f803113a603e454480fb126e004c568803300d229d40688b3a80672cfc321803113a603e454488a909a22f2c1b39013190a4a3432d86590f9e160c1d680330b4503ee01883330249035601889d6819707dc77b87f6818b0a542558a6481430b945b0408980623b52029c089168203140348053169213440658b350afe435c2ce8b450f9e43c43d480a08197014c5b680ca818b014c5a480c51fc615444cd8127166a101c97881e309b2254c1b08b4480a7014c5a084d11691014e5a48053011324e404480ca80a72d0c0298b3501f62d140658a7500d231ac5a040539686035403481051272014c0924105968603ec5a289670195014e1fe80f913aa014c8098b9081ab03147f68fe301a903ee10780f103f62cd41f88ba700d103c61fe81fa81ab049449c40c59682032c06a8a8b01f6031430b8557168d03165a1897b01e203141b98938818b2d2432181510fc21aa4062864310421ebc1608105054e2cd46b48b4514ea14f403441058c2a08e45a240fb84be03c406a80c5024a03ec35488ad169224e40f787e9100220c435890f3166a2db44b38b43168a26440e9800081f7035454540f180262b4a03acce700e9035607c80cb80622752062c031234603e44ea40938b82008415683390126031490c40c78cba031a064cbdd0ca62f7a063c65517c102a6353857b015102be26c86a900d6301a054c4e91d8501ae0358a8c81471bfc3b085b90d2d02861f88fca813f020c2fb81c281270ce46ef40919b2e3372046c24304f9021e018834480f319b47ea4069802600c44e880f9024a24d45998069165a2db45938b2b06b21344597826504da193c04f8b3080d300c44e880f9024a24d45b88b330c8601a45978967164e2cac36e84d11b3e208c132826d2222193c9518b3080d32ccc321803113a203e45438b71159e1954965834700d101b641380f722cd01a677a8b2a80030004139406780020352032c0012009018e00080c6809f000438340338002405a018c0330062013c12f8013265900ce009804f00622c4412f92ed064e0f6c034837501660c041288065014600cc35883510662019c06491c1127a018c03683f11d2e4604238817f128101b6365811280cf17d4998819b128101960188351009e0c0405c801300622c4434f80652382184477085d080cb004c02780311622030405984e104a202e412f83271c8a24b403280670bea3b84315406781921b2c12540658026013c0188d9904be4bb419383db00d2367c4c2891f08ea14d2018c06900620dd449380650aa2013c009825f00b5019603483750062249c54a8b71150e01940338a8d00da134430882a7151243c41f8873680cf00c40348a950d62097c009804f046a2a440e78a8f16122a4c5d783d30b5a1fc40ff87e906b6111c2ba8fc3101901960348031152a097c009804f25da08d4032874125aa0964548821d043e18cc1ce8a9315060edc1e94065806201a454a8a8700ca13a4546806700d901ae2688a9a809f01ac009832700d6013c03483750062097c009892700f2021c308806d0aa22a049af908700bd021e03c803100d22a5403583b304be004c548823715024d7c0e783d3151e453c549407980622a540358013151a13440c58a8109c2313a036c031152a2a1c5478475151901ae035807904be01a41ba801300da028c8d5815322820524019893b0162097c031905109a237dc75d406d80da05ac035801304be)))) (q (q (ReplayFast.packedGroup 6 0x3ce025806900fa0a9c0ba8e8502ca2db4009803b01e60d7c56e8ad702ce29ea0bac165002602247b3827904ee3acc6478e5105763b5a079c04b00d201f40b28b6d002600ec5ad8b531a96190c1fe84791e2e17fc88c81f316b101f6009803b006605d4797842115222b64192817b01e63d4c339910d060201f2079c01315b205ec5ad803309ce196c32980f326322d320c0c3c50192159a079c11b1802004c36a83bb06be0edc7e98f4f1d0a1ecc6dd81e717ee3d9c4068dd121fa35ec759821901e643520bdc0130182062c77e8d4b06be3a146dd83791ece0e920bace0b1b5a10cc7a98f4f031636da0b3c00300d204761fe8643023a0d2423c41658062004c4ed89c513be016c32a8e851ea60d7c77e81e52075058e0688b4a829f004c2a8806909ce053c56b8b4b02af04b42bf8cb4829f139c1fe8fcb0f5a1e9c3ca8f6100262d340968ad8809700ec043804b0c2a04c4044814f127a24fc0ab80f100d1055e044803b010e012c30a893f000600cc2108157025e3cba0abc6cb0097022401d8927029e24f4098801302160ebc487804b00d2000c0c0404b8076021c0448927029e24f4025813102160d1c965893f0fb20d241fe8d7f09463c6a085c10b0076190c49386a9104600cc001928d00d1053e01d81310112249c354808725e224fc0a7844f0c7628744a0414f807604c404386170112249c978893f0caa0d1c2ab866b1ca9052e06383fd08fd052607a92eb0006398c058881a82833a0c168413797f60a841ce4135972e2c02097c00314fa177a096c7b10afe3f4a095ca2114fd048e60789de824328dc47884391825047e35a86510b5a10840d0411d87fa49da08dc6ad0d5e2cea07ec0fd0309043e300810989421cfa081c03b010d03ee5b484d8819f096c83a869d234d009e0cd8dbd087a009a062c4d110dd0226092803b802603e401889d7011207ac06280f90062033c48a854f013600ec0bd4089806203e406280cf122a153c4ef8fb5078a022401d8df322b61aec2688f111df9033e7da83c5018a000c018808901f2057403480d5019e4d6c1048df3013630ac29c8163252214b4295810f00a5033e07c80d51f6a0f14044809b019e04740ae875d02a600c44ef905109a237c40b28c6e819f026c0ae8fb5078a02241a98539066248b2062d28506ae05ac01d40c38d72184486190f08173096c12c80bd016f00840ad40af82ea014c2598387006d0276828815a81133ed400980f90111026e1ab801301f21f2a04cc1ed0ea500a61e28028811b02344cf827c812f02f47f9407987fe01e42ba80970af6111c088409787fe1aa43fd8f9d0f3e1f7c3d5834c80f3167404e928a80e3054431b4063888e3f740a8404d8b66054409190ff05fa1dfc110804c80bb15d42bd812280ab031426c404d828a17ca024c6f701fe054a015c1510911009e6ea8f550ab23d1a001c2cd004e1aec2a58013000601345d382a3000601c404384f10a9641746bc851900261aec001804d00e2009c8a3901b026e02dc05e80b1017e047c6f7831d00ba164c00fc247001b18541404003801a046c09584f112d6009c35d854b0026000c53a9247005647640a58055174e007c86891810e8a09d200fc8cb00e21aec278809b013211f400f82c2808f02c40a4808f05b100ae2a5802700e200340018a75248e10a4498811b0256232c27886bb0026059c2a187051f263a0c5fd82d3078a25d4014c0890171000e00682b9023604ac278896b00e2009c35d854b002600a400f854d137e052c0b38169038a011c38282111d06021416b82d31ffe0bdc3d2902914b2124c441814102ea00ac41482b100c6000c0248dd11b6a36546ec859b123d000e001810923323d2a024c0490ab2384c7ae8f011d6e3a2c6d480cf05d617e2031cc27190e156462c8c53029e31ca015c6bb0a96004c2788ee51ad600ac0318c7f1d4e3cec7778e771b823ca430e81fc80c710ec6388c9b18a217746a5402b9dfa04cc6a54029804e011c26c800d0572046c09584f112d6057403880270d76152c009825f18c22e9c8c082a301f6409465080d90cd6052c0b38169058600a41cd8f67072a0b3c81484930bde01e40158e0306ba31fa015c02b191e31c464d8c51186a035c0e885dd00c500ae21d802b0356383203ccdd11b8210ec61340299b260b0a006c12b09e225ac0388027002600344b38ba707e2025c061841324e60f8c0b4827d051218c491881f700f200a406380af15ce34d2061c0970a9613c435d800d023626fc0e281691ffe09f204bc00d174e0fc42a586bb12ce13c44b580712462046c095802700260abc16e8a5905c6025c00f81c51d06414c44181f7005214d40638f02812f00344b382e3060a2e9c1f884f112d601c4918812b004e104c93983e30c6201e45208029018e02bc4024079948248c40148b56801b0c642a5870502d200c40388027025613c44b586bb0a96004c5d383f10c32277c04b85490296059c183842b056217a47db80791d060ce431983c526ae3b54261810d025a0034729857b0f4a055c09040978a96009c03884f112d618645d3811b02561aec009814b00aa4d2c0c380c3128a025c2428d3d0672040a02ac0c120ea0152061c4f10a96059c0a58575006201c44b589df174e0fc4013811b02561aec009934b030e232c4a2813508fa06641ef80ef21a2) (ReplayFast.packedGroup 6 0xab406485e7001d00a601a85150012039c00b801d004202d4012911d01b6123417c8423003e02c400190fd013600a2026c1250262249c2688340805302c4010818501ce036c36281c30d46093419a8059005100d600480e7003e02c406d809b004214842488035030a070c40f403581ca036c16c801d002e067c03b881e8013002402682ad002e00740108423006a02cc007404d802e007402682030012009409b806f016e007c071404d80de000c058802102b6013401a8619016e091413e40e380ee32bc26c90968193008400e801708463802037c009006a01bc0268619016e032413e40df8d4e01a2037d25d002e007401086df009a185c05b80091f6a00d400f80b5004a3bac0378481011617ec03b80dc80df0134775861700123ed400f801700de03760488086816f002405a8025006a10bc07680df042e02dc92c80fd24f20c6205bc01f000602c418a404d806a00940bb804d1dd6000c26c807a809b0084026801d0e21013601a802502ee002405a80b124b24474001807b01da0384240859703220b6466d8025002e00745fd80b1016600843a986ed26120ab40c44009803e02c4026800919b644fa041c0b100420552026c025001200d40bb80030941002600980b1009a185c0048003016d002605a8025006a10bc0109259042e020c00484d8810702d40128035085e085c07080b101660f3408980f9003e008400b819d027e04844b9404d807602c405a801f009a020c2cb80288107037405a8025006a10bc02682170076005c01080b1003e000c7758153012201be07b8083063203ba026c0dd007600d405980170042096c05883cd003e03b407084d901c6000c0a982d90122070c0c2804d031201bc06682c9134d038e01080b102b5037630c80359f3e0074010801711961ae401280351dbe03a407586a304a6005c012801d1dbe008446580e301ba4a02075c0e9006a094c00b8025003a045a074c03504a6005c012801d1dbe491401a8253004a02d400e8021002e232c3c080e3816a4c547028f7281bb184430a853f1f2500d601280b501ba10b429f803481bb3e7c30880b101ba4964001870081bb085c07680e105b2085c07080ed006a3e7c30a8a810226037476a85411bd24bb467d40dd8d42185400e8021002e232c05980dd241e4bb437640dd816a02cc2f88e050ce100d601080b102b6009400b801d0042232c35c8a810d462fec7ff8f9f0c2218540019259006a085c08980ed00df37a476a40358006009400b801d0042232c35c8fef003e02c401a809102a500d60128017003a008446586b90d462fec7418f9f224a4cc43088fef000649641918615003e150c01a80b5016202cc03782d6806b000c0d780b5104e0c640fb88150ede0bfc06e80ef006a03ec0be8e6681bb2a0407080830266394c265836c806b33ec2a0838f144a4a34513401f816a00d4012801f224a3e7c217409f93be13444eb401f804a02d401a842d000610bc00f80dd01d6038c074809f0bea184492c8491009603344f6409f804a02d401a842d00063eec217801f01d6038c0588021003a005c8658a5725da49ec7ff853b1502220c9989259028a06147338026806b038c0758035020a09fc04f4105806a3e7a04fc021003a005c04f800300f6232c8d3409f8942085a01ac035003e004c01d80e301d603a4059825b019a012c04ac9df09a20bfa01ac0eb01c6085c00f80dd01d202cc0128021003a005c35c861124b200d43bc8e8320ea11f40a08a811bd2012c4ef8ed509a20b244d64035820a025200fc0eb01c6009405a801f000610b410b8017020e01ec30b841301ba118424683870026038c07480b51502364c0128021002e414c44182f9032a04a401a8052803f03ac07180e9016a009407e9259042e007c2174009821203f4004925909c2414436280fb013e055c7ff80c92241042607e800924b2009427080e70fb205da07ec6170211002626c9259095e12b425484ab017e0304012801d002e48fc0048077045a03f435e824520b503f692c8017001248fc03b80f9035e059477b88210f5e02fc060822d01f9041e35c8615109503f60ad8153022203f408381c102da044c6cf812f24a9041e08381690226367c097850e80130a440044165863e18c40fb415789c209044c7414f808234d209ac9b9075e256a099cf17078a3bf4097cd9f07fa14d208fc06907fa0fe458f40f39c360a3202ec3fd09c9012e079804b00ba1544034854f0066139c08f812f0026055c56e412f8026055c1638ad8823f012c079805d0a9e00cc0a7855100d2139c01d8b7100260bfc5468b5115aa2d3430b8325023e10841c28b4e81e7012c02e855100d2153c01984e7007603cc17f86150c262d44546806916960ff4321847924ca3c6c8bd83a70b562d3c09a840e81e700cc009803100fa139c0ab407d80662b744e28ad504ca09b43278adb0b7205fc37f853080f34c645a5405d8062004c02e87d9046627144ef805b13b21ac4742864306be172c77e830b0c9e2a040c589dd03ca373c998405d80260174001812f00663cbc2108ad900f23a140ba8f5080f3000c009835f1dfa0794380405d82ca012c009803b00d201f41538b6d02ea03cc77e818b221a04cc5ad8a9115b22d345a982270d624a2c321807916b2017459041339ea604cc32a865d189a10bc5ae83e90bf5)) (q (ReplayFast.packedGroup 6 0x12c01c87d900760024003800300d21364005800300d2003c0788b4a801f1aec24785750af60514920811080172d4c32183fd251a17fc88c91f31c562e5c5ac40078002012c00387d90066065c828882f00162d3456c857f1eb63c041af8e8b04f244fa005c0090066108432a8001009641443ec8d43000e44fc07384e1095e3cea004cadd0d6200ec54a832500722d5c3ec8b5b0002012c004819716a2002c00186bb00d20ff4054928b1dce05142ba8f890a91002e5a89051032e2d6c6a18033105e10842bf8ef080132b741af89850fb22d6c000804b20a22d440048d43006620bc03f40098002012c26c87d916b600e45ab85a715ba1ac401d8a95064a000c034827107fa28e43c584e9003e285c5ae882b0fd21982000c0390fb2097c01d80130012000c007800b0002131426584d309a22c943568add16ae2a544628069130a0c941dc83bb0b4e0ff4138878b009e28e427484eb0f36112c00f8a1702322d7200fc15101b100065468b2b16a222cc5a58ad507fa09c4000400f8fb2002c007801300721f6401d806309a22d5a007c0090e0a000c25f8007003e00bc2658b25001e394c02184bb096e3c0c1258eef0bba09e4734404380121ab40178007097e000c00f84cb164a003c72985750db620c43ee87d900721c1404a824b00b209ec13c8e7d07e201441f1860d0efe21fa007c009137e00ec0268003002612fc01c87d9078a2a040c5818100be02540f283cb1b9e29640218051042e124402b800f011e0dec040405180060f7c73e827c808707940c583c50d76000c244848d093a010c1cb90d1161500be004800316a2007e268805d16550026009800700721f6401d80090016007c5468b511696034456a401f8016046c25f84d1006610842bf802d003e2b745ab835f0b4e178c3db8528805b062c03982e0803f01646d68e5280131f640048083001701ac5ad4009807612fc01c80070fb2004c1f88a7d024a097c70180d70012007c77781cd001601ec63f83ed04ee3cdc7238e77093200bc1758064803f097c3ec803900260fc40038a7d1c060024877800b80a23ce2004c0091e76002c79b859b169a2d2c5a88ad512ee08e43ed400b812e315a004cecd097e126c4d18b51118a166c0338f3700e63bba003c013003e1f6400383f1001219ac74f806e8013001c1f8801f0416062c01680390fb2002425484d9247e01dc26c84a9247e02d431891151d5a0ba42e0800a80ef052c03b812f1e050026003801f005a00e43ec804b00de29146268457001101be01680070072047a003c01f04163444016818b018200e43ec803b00de12fc03184cb09a22c9400384b1097212dc5c78e931f22496483c825d07e5001e00f820b007601bc3ec8039005a018c26584d1164a12fc0c580c103d6001c12e8093096a2e3c7c8828b04f9024e0d780930aea12cc2cf87cf171e032c0de91150475024e25e8e93081e0f7c73e815f0af626ea037c01f005a07ac01c87d90076012c4b684af095212ac03185a30f9e1ea403780331f9601a2037c111239215ec880863108fe3d72035c4d11699007e00f802d8026000c229401f8026007c01c87d900764714025802d087605b43ae8c2118820d2c38c8a8c805b4714016806f00d6024c04ac593085e0f9424440938eba35d41a58e4680d7018c26584d1170900b68e2802d07e201ac21783e50912047a035c16d042d00b68e2815d00d605b43ae8c7f1aea034c0168e470dde0d2c3b6814c80d7164c21783e507d212242fd806b0cd63c8403480c7023a19745ae4083884200ca03fc4210afe3cda037ca8d09a22b12031ca8d16a22b540b18b4c80bf00942178006803f07648c787d9041a02b4974801f00264cda01cc61715321b3200ec0310129001e0128017003a01fc5fd800700c6496407e80210dbe017c2cc818b0072089202fcfb5000e005c07e805f004a3f8403790ed01b901fe0319259000e005c07e805f00960f140188ed50271018e0038017042e36c402f80fd04f2012c0078e05078a01646cf812f123e132c1b680630911003e10b8db1009609e413d866b001244d47908f091ce217745ad40098cd610dc0a58f3a800f004c05980b1003e002406d800f000e01fc0128017003a2fec010815b0d76071c04c8e830dd901fe0108009002e026c09f8a8100df009400e801701e501667778efd086e3b9a007c00f0012039c01ac04b005300c404f400f8012039c025800701b6026c00f80b1004a008407e80591cfa4bac03f8491033a21a4007400780120394073809b0166001c0ca8029049a0164025803519b63e7c12d8cdf013d00d60128017003a00840588009000e06540148003016a165c086819d17f6026c1268059032204a428c80b3006a1b7c47682331d4100d6010801d002e18644658f928053001c0ca81270006020a003c009000e00a401a81270396185c93d40358052002406d80e7000e3a6404d824d00b2012c0358031018a0cda014c00901b6039c0038e99003e02c428d81c71b7e21a4025800f84c2132c268898a800f005c00e8021016a009400480e7006a447406d848d05f2108c00f80030166001c014851b038e024c0379053001e17c4858406f9ee602c4010821b129e056a003c0210162001c3664029806a145400b801d004202d4012800901ce447406d848d05f2108c059802917f6) (q (ReplayFast.packedGroup 6 0xbc0008039001200c42a8803b137a277c008800d097e001c005911f0aae053a005c0010072002c00b803113be0044007800d20a2056c07f84d9032e12fc0b7816b1b76001c01d80f70ea604d476a82931bea35b46dc8c750e2639aa008c00d0012000401c824f058a41440ad8197105e15448638011006202940bc40118016005c141400d8016005c01d804b05060072004c00b000200e42a880170d72030c004800d0c12182c2dc92611afa056c02590c718f50036000803902d600246dd816f0016030c2a88017005200ac01b815b017e006a004c03b0c2a0034004815a801b005c30a800d000200e42a8803b0016030c0d786b91b76008407f81010d4600d42dc84bf049e25d405380cd1392048c4ee400d8016005c336824f05ea003401a400b835a00ec00586b9002217ac30a801500124c0a00ad0750d4602f407f815a8023002c35c8001007205bc0b585511b76005c01d8015006e056c04e80b1017e012c00d8c7b003a0044057869d26a2063c4674011820e012c63d86b900460f7c00882f9217e0a1c16b85b90839008e0cd843b1e5a3cf42ac8dc480371bfc84a802703050056000803902d6002c35c8dbb02de07042a880170076008400a802301fe04040a18fd501561a8c8b385b1218e31ec025824f105e41d4029825f000200e42a880df000e1fdc3d9803300fa16142768fd28017000401c85511b76005c003803b017602e47b3800b007a4c0c0ad802100360054011825d03b6030404b824f05e6012c63d83f1218e02347e4806d0986058492a8068807b00042a88017017a414412e804b01fa496463d4017801600040b891ab007605241458747037e00040b88747051646ac01d8149024a04ac48740078002005c2a7816b02de36ec0e0800680571bfc01180ff0202431c89981611f6e009a014c0010a9e3df4011809c800f000400b854f1b7615440038029009602740cb80ff073e00ac32180690a6a01e4019402b800e01a45ab83fd16a21cdc01940298002005c2a88007005201a45ab83fd16a200042a880690a9e00ec015803d13260f0a01ec6af09ce15fc7ec402b8002153c28780330f4e139c02640298c8613445a540178076005c0018056802f46ac01d801701ea1d7455b813a802f00042a991ab000e00ec5ca80190c86007c0148048800f00ac000800700c205c402791bb1432000c01f91090b6a021420840078076001c00b8087005f4bc430b85d4802f4bc40008551001e185c0874007a5e200ac000803d143a16cc8a7855701421b2406689df002e153c003840b047a056c03a80bd017e19ca00bc0010aae1b2411485b3143a00ec02286a301fe0cf40178153002e2edc023403d807a01040168152808300f497880010a9e056c02180bd0172185c4af403da5e20004010803d0a9e010c02086170171010e13e80cd13be18ec4ee403d8076014414380868057016402a804300b6185430b8a4103ee00ac92f803d0865016e01889a70c8e277a015c0590002015402780430d9213ec52081f70056012c828824f02b64c0c0b9802101fe1a8c2dc93370c3100ae000804f097e00ac01985770492081202cc91907e2000402c855100aa013c02186170c220c6405c80cd13be191c4d689a9135604f44d8405980aa00e202bc1590053414401440558002153c01d8055024a0e2202ac0010a9e010c028c03b0c2e021a021c0010112010c2a789230aae0e22027c1710229010e48c803b00660da42ae83d70b6649441f880691f96139c3d387af00862f6c026c12d15b9010e5468b5105aa28c2020d2f1050e096201ec0b5017e028a01cc159005b414401d8029809a012a012c1250215007e09d8209078a14d448891751a8d0066000803b0a9e04c2002c03b05fe00c400286b90002277c00384d10096093c08185510a9e002c02a80190c12195c3338d8a80331ae4976825520ea033c01080250b7a06340388d8a80171b2c0004005800200ec018808705fe00e42a7803306b2277a000c00b000a00640098001007600cc01c84210062350c17f857f00b600b477780431ced001600580050032000401d823300260bfc8288197006615fc417805b1e023a2c0d18e56801700a40254005802600040058039003e0064019803113be195421984211e723cec30c803d0cd63bbc0028ed4807300c44ed401f800200c4005801f0182062c01c82bd0cd6010401880011e063a3c021c35f138900e601880011daa062c05a803b0032000401982ff003a15fc0258f991e0100be11086048017000401d800b0bb6007c15c8019000200ec092803301aa00742bf804b20a232944178c971d1609a476d401f8002007c00992ed05a60bcc808401f802600042a240198002016c00c4009a0a2002200cc01f0006000401d802f007200a400c8043046600c44d389df137a447c323834e8087000c000803b035e03344ef911f162a307c4e8928d03f10066014804b003212ac27080e105b10066014804b09b2000401d80130062021c0cb814702263b546188001248e1364001803b065e024400c808a807300046528034805f000401d802f194a0022017c001000600ec00f80cd13be26f400380290096121c24082d9223e303c4d38647089e34d432789dd02fe276a014c0010051007e000800f8076002e4ba8009803a012a003c0c509b2012a000c0130002) (ReplayFast.packedGroup 2 0x4c000803b000e153c043803b0002001c2a78131024a249c002893d000618540b3893e80070004003854f005a0004003854f000a46ac29b8003002e00ec0a9901b0092431c5ca916718f60064012801e800b005c0178004800f000436580170022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34809 : (runProg 6 (evenMask 217) (s34809,get4 s34809 0) p34809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h75 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z785,(R Z5169 u120 120),Z785,Z785⟩,⟨Z1743,(R Z6673 u44 44),Z1743,Z1743⟩,⟨Z2658,Z7469,Z2658,Z2658⟩⟩,⟨⟨Z287,(R (R Z4263 u32 32) u96 96),Z287,Z287⟩,⟨(R Z1019 u82 82),Z5323,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1951,Z6866,Z1951,Z1951⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7621 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4684 u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u71 Z1174 71),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6983,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7791 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z4986 u32 32) u96 96),Z609,Z609⟩,⟨Z1447,(R Z5740 u120 120),Z1447,Z1447⟩,⟨(R u63 Z2409 63),Z7166,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1773 36),(R Z6744 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2741 u61 61),(R Z7498 u82 82),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4412 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7659,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4778,Z476,Z476⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5603 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7027 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3455,(R Z7814 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z649,Z5047,Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5780 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7329,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5262,Z943,Z943⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z6802 u44 44) u82 82),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u62 Z2781 62),(R Z7540 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4455 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1081,(R Z5405 u120 120),Z1081,Z1081⟩,⟨Z2032,(R Z6918 u82 82),Z2032,Z2032⟩,⟨(R u121 Z3059 121),Z7705,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z492,(R (R Z4834 u32 32) u96 96),Z492,Z492⟩,⟨(R u28 Z1289 28),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2232,(R Z7068 u82 82),Z2232,Z2232⟩,⟨Z3503,(R Z7832 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5081 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1591,(R Z5817 u112 112),Z1591,Z1591⟩,⟨(R u121 Z2551 121),(R Z7379 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4155,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z971,(R Z5285 u112 112),Z971,Z971⟩,⟨Z1914,Z6834,Z1914,Z1914⟩,⟨(R u63 Z2842 63),Z7582,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4611 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5458,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6939,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4924 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1350 28),(R Z5710 u112 112),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7101,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),Z5138,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5857 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z7421 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5175 u112 112) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1756,(R Z6689 u44 44),Z1756,Z1756⟩,⟨Z2662,Z7476,Z2662,Z2662⟩⟩,⟨⟨Z291,Z4284,Z291,Z291⟩,⟨Z1023,(R (R Z5343 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),Z6871,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2937 57),Z7626,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z452,(R Z4712 u120 120),Z452,Z452⟩,⟨Z1195,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨(R (R Z2157 u44 44) u46 46),Z7003,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3412,(R Z7799 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z623,Z5008,Z623,Z623⟩,⟨Z1461,Z5753,Z1461,Z1461⟩,⟨Z2423,(R Z7293 u82 82),Z2423,Z2423⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z877,(R (R Z5236 u32 32) u96 96),Z877,Z877⟩,⟨Z1805,(R Z6777 u52 52),Z1805,Z1805⟩,⟨Z2757,(R Z7507 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4433 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,Z5382,Z1062,Z1062⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7673,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨(R u57 Z1248 57),(R (R Z5609 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2214 u11 11) u44 44),(R Z7033 u44 44),(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨Z3470,(R Z7819 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z653,Z5063,Z653,Z653⟩,⟨(R u62 Z1509 62),Z5792,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),(R Z7341 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z5268,Z948,Z948⟩,⟨Z1879,Z6810,Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R Z7549 u82 82),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4523,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R (R Z5418 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2038,Z6923,Z2038,Z2038⟩,⟨(R u124 Z3105 124),Z7712,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u75 Z525 75),(R Z4865 u120 120),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u28 Z1300 28),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z7074,Z2236,Z2236⟩,⟨Z3519,(R Z7837 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z5102 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),Z5824,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2584 u52 52),(R Z7384 u44 44),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4176,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R Z5292 u112 112),Z976,Z976⟩,⟨Z1922,Z6848,Z1922,Z1922⟩,⟨Z2864,(R Z7601 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),Z4632,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5483,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6945,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7774 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z4939 u32 32) u96 96),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u75 Z1384 75),Z5717,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2339,Z7122,Z2339,Z2339⟩,Z3581⟩,⟨⟨(R u71 Z751 71),Z5143,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6077,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7439,Z2642,Z2642⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5187 u120 120),Z811,Z811⟩,⟨(R Z1760 u100 100),Z6715,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u124 Z2694 124),Z7482,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z295,(R Z4304 u120 120),Z295,Z295⟩,⟨Z1044,(R (R Z5347 u32 32) u96 96),Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),Z6875,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7630 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,Z4745,Z461,Z461⟩,⟨(R Z1207 u32 32),(R Z5566 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2164,(R Z7012 u44 44),Z2164,Z2164⟩,⟨Z3441,(R Z7804 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z629,Z5025,Z629,Z629⟩,⟨(R Z1472 u61 61),Z5764,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2449 u112 112),Z7300,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,(R (R (R Z5240 u32 32) u96 96) u112 112),Z887,Z887⟩,⟨(R (R Z1815 u67 67) u100 100),Z6787,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7516 u82 82),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4440 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R Z5390 u112 112),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7677,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,(R (R Z4813 u32 32) u96 96),Z484,Z484⟩,⟨(R u121 Z1271 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z7054 u82 82),Z2221,Z2221⟩,⟨Z3488,Z7824,Z3488,Z3488⟩⟩,⟨⟨(R Z675 u46 46),Z5068,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),(R Z5798 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),Z7364,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4108,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z956,Z5272,Z956,Z956⟩,⟨Z1897,(R Z6814 u44 44),Z1897,Z1897⟩,⟨Z2826,(R (R Z7557 u44 44) u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4532,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5434 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u36 Z2047 36),(R Z6928 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7719 u44 44),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u75 Z538 75),Z4877,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2284 124),(R Z7078 u44 44),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3527,(R (R Z7844 u44 44) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5117 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5838 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7388 u44 44),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4203 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),Z5299,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,(R Z6852 u44 44),Z1928,Z1928⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7608 u44 44),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4656 u112 112),Z387,Z387⟩,⟨(R u71 Z1158 71),Z5495,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R Z6957 u52 52) u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z7779,Z3357,Z3357⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z4953 u32 32) u96 96),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u28 Z1396 28),(R Z5725 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7147,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨Z769,Z5149,Z769,Z769⟩,⟨Z1712,Z6345,Z1712,Z1712⟩,⟨Z2646,Z7456,Z2646,Z2646⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),Z5198,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,Z6732,Z1765,Z1765⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7490 u82 82),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4369 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R Z5366 u112 112),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z6879 u44 44) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7654,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z469,Z4764,Z469,Z469⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5599 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7022,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3447,Z7809,Z3447,Z3447⟩⟩,⟨⟨Z641,(R Z5036 u112 112),Z641,Z641⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨(R Z2453 u127 127),(R Z7308 u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R (R (R Z5244 u32 32) u96 96) u120 120),Z932,Z932⟩,⟨(R u36 Z1822 36),(R Z6795 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2771 u125 125),(R (R Z7520 u52 52) u82 82),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4445 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5397 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7699,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z488,(R (R Z4830 u32 32) u96 96),Z488,Z488⟩,⟨(R u121 Z1279 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2225 75),Z7061,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3495,(R (R Z7828 u44 44) u52 52),Z3495,Z3495⟩⟩,⟨⟨Z680,(R (R Z5075 u32 32) u96 96),Z680,Z680⟩,⟨(R u63 Z1571 63),(R Z5804 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2544 121),(R Z7368 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,⟨(R Z967 u67 67),(R Z5278 u112 112),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1902,Z6826,Z1902,Z1902⟩,⟨(R u63 Z2833 63),(R (R (R Z7562 u44 44) u52 52) u82 82),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4544 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5438 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6932 u82 82),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7726,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4898 u120 120),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1341,(R (R Z5643 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2310,(R Z7089 u82 82),Z2310,Z2310⟩,⟨Z3534,(R Z7848 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5121 u32 32) u96 96),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u1 Z1675 1),(R (R Z5844 u112 112) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7392 u44 44),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3764⟩⟩,⟨⟨⟨Z267,(R Z4228 u112 112),Z267,Z267⟩,⟨Z1006,(R Z5307 u120 120),Z1006,Z1006⟩,⟨(R Z1945 u46 46),Z6860,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2882,(R Z7616 u52 52),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z421 65),Z4679,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,(R Z7785 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z590,(R (R Z4982 u32 32) u96 96),Z590,Z590⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5734 u112 112),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2403,Z7162,Z2403,Z2403⟩,Z3606⟩,⟨⟨(R Z779 u32 32),Z5157,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1723 36),(R Z6525 u52 52),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2652,Z7462,Z2652,Z2652⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,(R Z5172 u112 112),Z795,Z795⟩,⟨Z1744,Z6677,Z1744,Z1744⟩,⟨Z2659,(R Z7470 u44 44),Z2659,Z2659⟩⟩,⟨⟨Z288,Z4272,Z288,Z288⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5327 u32 32) u96 96),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1954,(R Z6867 u52 52),Z1954,Z1954⟩,⟨(R (R Z2904 u52 52) u64 64),Z7622,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4696,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z6986,Z2131,Z2131⟩,⟨Z3386,(R Z7793 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z615,(R (R Z4987 u32 32) u96 96),Z615,Z615⟩,⟨Z1449,Z5743,Z1449,Z1449⟩,⟨(R u63 Z2411 63),(R Z7167 u44 44),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5222 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,Z6764,Z1777,Z1777⟩,⟨(R Z2743 u61 61),(R (R Z7499 u52 52) u82 82),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4427 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1056,Z5377,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z6886,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7661,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z477,Z4780,Z477,Z477⟩,⟨Z1235,(R (R Z5604 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2189,Z7028,Z2189,Z2189⟩,⟨Z3456,(R Z7815 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z650,(R Z5051 u120 120),Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5783 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7330 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z944,Z5263,Z944,Z944⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6803 u82 82),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u62 Z2783 62),(R (R Z7542 u44 44) u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4456 u32 32) u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨Z2033,Z6919,Z2033,Z2033⟩,⟨(R u121 Z3060 121),Z7706,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 Z520 75),(R (R (R Z4835 u32 32) u96 96) u120 120),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u28 Z1290 28),(R (R Z5626 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2233 75),Z7069,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3505,(R Z7833 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5084,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R Z5819 u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2560,Z7380,Z2560,Z2560⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z4164 u112 112),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u28 Z972 28),Z5287,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1919,(R Z6835 u44 44),Z1919,Z1919⟩,⟨(R u63 Z2843 63),(R Z7584 u44 44),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4612 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5459,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6940,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3321,Z7770,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z560 28),Z4927,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1367 u11 11),Z5712,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2332,(R Z7105 u52 52),Z2332,Z2332⟩,Z3566⟩,⟨⟨(R u71 Z746 71),Z5139,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5863 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z7425,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5180 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1757,(R Z6701 u52 52),Z1757,Z1757⟩,⟨Z2663,Z7478,Z2663,Z2663⟩⟩,⟨⟨Z292,(R Z4288 u112 112),Z292,Z292⟩,⟨Z1025,(R (R Z5344 u32 32) u96 96),Z1025,Z1025⟩,⟨(R Z1973 u118 118),(R Z6872 u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),(R Z7627 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,Z4734,Z453,Z453⟩,⟨(R Z1203 u32 32),Z5532,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7004,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z5009 u120 120),Z625,Z625⟩,⟨Z1464,(R Z5754 u112 112),Z1464,Z1464⟩,⟨Z2438,Z7294,Z2438,Z2438⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,(R (R Z5237 u32 32) u96 96),Z879,Z879⟩,⟨Z1808,Z6784,Z1808,Z1808⟩,⟨Z2758,(R (R Z7508 u44 44) u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4435 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1064,(R Z5383 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7674 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z481,Z4795,Z481,Z481⟩,⟨(R u121 Z1265 121),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R Z7034 u52 52),Z2217,Z2217⟩,⟨Z3471,Z7820,Z3471,Z3471⟩⟩,⟨⟨Z654,Z5064,Z654,Z654⟩,⟨(R u62 Z1510 62),(R Z5793 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2516 57),Z7344,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z5269,Z950,Z950⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z7551 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4524,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1100,Z5427,Z1100,Z1100⟩,⟨(R u36 Z2041 36),Z6924,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7713,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨(R u75 Z526 75),Z4868,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u28 Z1302 28),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u124 Z2271 124),Z7075,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3521,(R Z7839 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z5105,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5828,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2585,Z7385,Z2585,Z2585⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4180 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),(R Z5294 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1923,Z6849,Z1923,Z1923⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7603 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4635,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5484,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z6950 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩,⟨⟨(R u75 Z576 75),Z4946,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u75 Z1386 75),(R Z5718 u112 112),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7139,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3583⟩,⟨⟨Z758,Z5144,Z758,Z758⟩,⟨(R u65 Z1703 65),Z6329,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z7440 u44 44),Z2643,Z2643⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5193,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),Z6716,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2696,(R Z7483 u44 44),Z2696,Z2696⟩⟩,⟨⟨Z296,(R (R Z4317 u32 32) u96 96),Z296,Z296⟩,⟨Z1046,(R (R Z5348 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1977,(R Z6876 u52 52),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7634,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R Z4748 u120 120),Z462,Z462⟩,⟨Z1209,(R Z5574 u120 120),Z1209,Z1209⟩,⟨Z2166,Z7016,Z2166,Z2166⟩,⟨Z3443,(R Z7806 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z631,(R Z5026 u120 120),Z631,Z631⟩,⟨(R Z1473 u61 61),(R Z5768 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7301,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R (R Z5241 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1816 u67 67) u100 100),Z6788,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7517 u82 82),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z5391,Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z7678 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,(R (R Z4827 u32 32) u96 96),Z485,Z485⟩,⟨(R u121 Z1274 121),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u75 Z2222 75),Z7055,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3489,(R Z7825 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z676 u46 46),Z5069,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,(R (R Z5799 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z7365,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4112 u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z958,Z5273,Z958,Z958⟩,⟨Z1898,Z6815,Z1898,Z1898⟩,⟨(R u63 Z2827 63),(R Z7558 u82 82),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4536,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5435 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u36 Z2048 36),Z6929,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3228 63),Z7720,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4878,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5638 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7080 u52 52),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3528,(R Z7845 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5118 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5839 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7389,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4204 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R Z5300 u120 120),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1931,Z6853,Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),Z7612,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4659 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5496 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6965,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨Z583,(R (R Z4966 u32 32) u96 96),Z583,Z583⟩,⟨(R u28 Z1397 28),Z5728,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2347 u125 125),Z7152,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3594⟩,⟨⟨Z771,(R Z5150 u112 112),Z771,Z771⟩,⟨(R u36 Z1715 36),Z6457,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2647,(R Z7457 u44 44),Z2647,Z2647⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1766 36),Z6733,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2719,(R Z7495 u82 82),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4371 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R Z5370 u120 120),Z1050,Z1050⟩,⟨(R u7 Z1987 7),(R Z6880 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7656 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,Z4768,Z470,Z470⟩,⟨(R Z1231 u120 120),(R (R Z5600 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7023 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3449,(R Z7810 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z644,(R Z5038 u112 112),Z644,Z644⟩,⟨Z1490,Z5775,Z1490,Z1490⟩,⟨Z2463,(R Z7309 u82 82),Z2463,Z2463⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z5258,Z938,Z938⟩,⟨(R u36 Z1825 36),(R Z6798 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 Z2774 62),(R Z7533 u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4447 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5398 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6899 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7700,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z489,(R (R (R Z4831 u32 32) u96 96) u112 112),Z489,Z489⟩,⟨(R u121 Z1280 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z7062,Z2226,Z2226⟩,⟨Z3498,(R Z7829 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z683,Z5077,Z683,Z683⟩,⟨(R u63 Z1572 63),Z5807,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2547 121),Z7371,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4137 u32 32) u96 96),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z968 u67 67),Z5279,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1903,Z6831,Z1903,Z1903⟩,⟨(R u63 Z2834 63),(R (R Z7563 u44 44) u82 82),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4556,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5439 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u112 112),Z6933,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7727 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4908 u32 32) u96 96),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1342 28),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7090 u82 82),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7849 u44 44) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5122 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1680,(R (R Z5847 u112 112) u120 120),Z1680,Z1680⟩,⟨Z2613,Z7396,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨Z268,Z4240,Z268,Z268⟩,⟨Z1015,(R (R Z5314 u32 32) u96 96),Z1015,Z1015⟩,⟨(R Z1948 u46 46),(R Z6861 u52 52),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2888,Z7618,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4680,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z6978 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z7786,Z3378,Z3378⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4983 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R Z5735 u112 112) u120 120),(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨(R u63 Z2404 63),(R Z7163 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3608⟩,⟨⟨Z780,(R Z5158 u112 112),Z780,Z780⟩,⟨(R u36 Z1724 36),Z6577,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2655,Z7463,Z2655,Z2655⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),(R Z5173 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1746,(R Z6681 u52 52),Z1746,Z1746⟩,⟨Z2660,Z7474,Z2660,Z2660⟩⟩,⟨⟨Z289,Z4276,Z289,Z289⟩,⟨(R Z1021 u92 92),(R (R Z5341 u32 32) u96 96),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1957,Z6869,Z1957,Z1957⟩,⟨(R u57 Z2935 57),(R Z7623 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4700 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5516 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2136,(R Z6988 u44 44),Z2136,Z2136⟩,⟨Z3388,Z7795,Z3388,Z3388⟩⟩,⟨⟨Z620,(R (R (R Z4988 u32 32) u96 96) u120 120),Z620,Z620⟩,⟨Z1450,(R Z5744 u120 120),Z1450,Z1450⟩,⟨(R u63 Z2413 63),(R Z7170 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z859 u82 82),Z5225,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1791,Z6773,Z1791,Z1791⟩,⟨(R Z2744 u61 61),(R Z7503 u82 82),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4431 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,Z5378,Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R Z6887 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7667,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z478,(R Z4781 u120 120),Z478,Z478⟩,⟨(R u57 Z1239 57),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),Z7030,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3458,(R Z7817 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z651,Z5058,Z651,Z651⟩,⟨(R Z1499 u125 125),Z5790,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7337,Z2507,Z2507⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,Z5264,Z945,Z945⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z6804 u52 52) u82 82),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u62 Z2786 62),(R Z7546 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z334,(R (R (R Z4457 u32 32) u96 96) u120 120),Z334,Z334⟩,⟨Z1083,(R Z5409 u120 120),Z1083,Z1083⟩,⟨(R u36 Z2035 36),Z6920,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7707,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨(R u75 Z522 75),Z4855,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u28 Z1291 28),(R (R Z5627 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2234 75),Z7071,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3506,Z7834,Z3506,Z3506⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5089 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5820 u112 112) u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2581 u52 52),(R Z7381 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨Z194,Z4168,Z194,Z194⟩,⟨Z973,Z5288,Z973,Z973⟩,⟨Z1920,Z6836,Z1920,Z1920⟩,⟨Z2848,(R Z7586 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R Z4623 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5461 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6942 u44 44),Z2083,Z2083⟩,⟨Z3326,Z7771,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z563 28),Z4932,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u75 Z1379 75),Z5713,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2334,Z7109,Z2334,Z2334⟩,Z3570⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5141 u112 112),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1698 65),Z6005,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z7428,Z2639,Z2639⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z5183,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1758,Z6705,Z1758,Z1758⟩,⟨Z2664,(R Z7479 u44 44),Z2664,Z2664⟩⟩,⟨⟨Z293,Z4292,Z293,Z293⟩,⟨Z1027,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1027,Z1027⟩,⟨(R (R Z1974 u110 110) u118 118),Z6873,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z7628 u44 44) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4735,Z456,Z456⟩,⟨(R Z1204 u32 32),(R Z5539 u120 120),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2161 u46 46),(R Z7005 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3415,(R Z7801 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z626,Z5015,Z626,Z626⟩,⟨(R Z1469 u61 61),Z5756,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2440,Z7298,Z2440,Z2440⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5238 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1813 u67 67) u100 100),Z6785,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2761,(R Z7513 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4437 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,Z5386,Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z6892,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7675,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z482,(R Z4796 u120 120),Z482,Z482⟩,⟨(R u121 Z1268 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u75 Z2219 75),Z7035,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3472,(R Z7821 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z5066 u112 112),Z657,Z657⟩,⟨(R u62 Z1518 62),(R Z5796 u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2518 57),Z7347,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,(R Z5270 u112 112),Z952,Z952⟩,⟨Z1894,Z6812,Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z7552 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4527 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1101,(R (R Z5432 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u36 Z2042 36),Z6925,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z7714 u44 44),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u75 Z529 75),(R Z4869 u112 112),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1305,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨Z2272,Z7076,Z2272,Z2272⟩,⟨Z3522,Z7841,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),Z5111,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),(R Z5829 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2586 u52 52),(R Z7386 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4192,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5295 u112 112) u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨(R (R Z2873 u120 120) u127 127),Z7605,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z5488 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6953 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7777,Z3353,Z3353⟩⟩,⟨⟨(R u75 Z577 75),Z4947,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u75 Z1387 75),Z5721,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7143 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3585⟩,⟨⟨Z762,(R Z5145 u120 120),Z762,Z762⟩,⟨(R u65 Z1704 65),(R Z6333 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z7442 u52 52),Z2644,Z2644⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z5195 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),Z6725,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 Z2701 124),(R Z7485 u44 44),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z297,(R (R Z4319 u32 32) u96 96),Z297,Z297⟩,⟨Z1047,(R (R (R Z5349 u32 32) u96 96) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6877,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7637,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z464,(R (R Z4755 u32 32) u96 96),Z464,Z464⟩,⟨Z1220,(R Z5581 u120 120),Z1220,Z1220⟩,⟨Z2171,(R Z7018 u44 44),Z2171,Z2171⟩,⟨Z3445,Z7807,Z3445,Z3445⟩⟩,⟨⟨Z632,Z5031,Z632,Z632⟩,⟨Z1484,(R Z5770 u112 112),Z1484,Z1484⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7303 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5242 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1817 u67 67),(R Z6789 u44 44),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7518 u44 44) u82 82),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,Z5393,Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6896,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7681,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,(R (R Z4828 u32 32) u96 96),Z486,Z486⟩,⟨(R u121 Z1276 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z7059,Z2223,Z2223⟩,⟨Z3491,Z7826,Z3491,Z3491⟩⟩,⟨⟨(R Z677 u46 46),(R Z5070 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1565,Z5802,Z1565,Z1565⟩,⟨(R u121 Z2541 121),(R Z7366 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3719⟩⟩,⟨⟨⟨Z162,Z4124,Z162,Z162⟩,⟨(R Z964 u67 67),(R Z5274 u120 120),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1899,(R Z6816 u52 52),Z1899,Z1899⟩,⟨(R u63 Z2830 63),(R Z7560 u82 82),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4539,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5436 u32 32) u96 96) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2049 36),(R Z6930 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3231 63),Z7722,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4879,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5639 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2295,Z7081,Z2295,Z2295⟩,⟨Z3531,(R Z7846 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5119 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5840 u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7390 u52 52),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1002,Z5303,Z1002,Z1002⟩,⟨Z1937,(R Z6854 u52 52),Z1937,Z1937⟩,⟨(R Z2877 u127 127),Z7613,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4663 u112 112) u120 120),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u71 Z1163 71),Z5499,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7783 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z585,(R (R Z4980 u32 32) u96 96),Z585,Z585⟩,⟨(R u28 Z1402 28),(R Z5729 u120 120),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2401,(R Z7154 u44 44),Z2401,Z2401⟩,Z3595⟩,⟨⟨Z773,Z5152,Z773,Z773⟩,⟨Z1717,Z6469,Z1717,Z1717⟩,⟨Z2649,(R Z7459 u52 52),Z2649,Z2649⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z5201 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1768 36),Z6739,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2735,(R Z7496 u82 82),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4372 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,Z5374,Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z6881 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7657,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R (R Z4771 u32 32) u96 96),Z472,Z472⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2186 u122 122),Z7024,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3451,(R Z7812 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z646,(R (R Z5039 u112 112) u120 120),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5776 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7314 u82 82),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z5259,Z940,Z940⟩,⟨(R u36 Z1831 36),(R Z6800 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2777 62),(R (R Z7535 u44 44) u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4448 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1078,(R Z5399 u112 112),Z1078,Z1078⟩,⟨Z2024,Z6900,Z2024,Z2024⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7701 u44 44),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z490,(R (R Z4832 u32 32) u96 96),Z490,Z490⟩,⟨Z1282,(R (R Z5621 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u75 Z2228 75),(R Z7064 u44 44),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3500,(R Z7830 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z689,Z5078,Z689,Z689⟩,⟨(R Z1574 u32 32),(R Z5808 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2548 121),(R Z7375 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4139 u32 32) u96 96),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z969 u67 67),Z5281,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1905,Z6832,Z1905,Z1905⟩,⟨(R u63 Z2836 63),(R (R Z7566 u52 52) u82 82),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4580 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6937,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7728 u44 44) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,Z4911,Z546,Z546⟩,⟨(R u28 Z1343 28),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7093 u52 52) u82 82),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R Z7850 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5123 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5853,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7405 u82 82),Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨Z269,(R Z4244 u120 120),Z269,Z269⟩,⟨(R (R Z1017 u82 82) u92 92),Z5318,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R Z1949 u46 46),Z6863,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2894,(R Z7619 u44 44),Z2894,Z2894⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4681 u120 120),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1171 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6979,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7787 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4984 u32 32) u96 96) u112 112),Z599,Z599⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),Z5738,(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨Z2405,Z7164,Z2405,Z2405⟩,Z3609⟩,⟨⟨(R Z782 u32 32),(R Z5162 u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u36 Z1726 36),Z6633,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2656,(R Z7464 u44 44),Z2656,Z2656⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u112 112),(R Z5174 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1755,Z6685,Z1755,Z1755⟩,⟨Z2661,(R Z7475 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z290,Z4280,Z290,Z290⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5342 u32 32) u96 96),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1963,(R Z6870 u44 44),Z1963,Z1963⟩,⟨(R u57 Z2936 57),(R Z7625 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,(R Z4711 u120 120),Z440,Z440⟩,⟨Z1186,(R (R Z5517 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2145,(R Z6990 u52 52),Z2145,Z2145⟩,⟨Z3390,(R Z7796 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z5005 u112 112),Z621,Z621⟩,⟨Z1455,(R Z5747 u120 120),Z1455,Z1455⟩,⟨(R u63 Z2415 63),(R Z7172 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3627⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3877,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z875,Z5229,Z875,Z875⟩,⟨Z1802,(R Z6775 u44 44),Z1802,Z1802⟩,⟨(R Z2745 u61 61),(R Z7506 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4432 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1060,(R Z5379 u120 120),Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7669 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z479,(R (R Z4786 u32 32) u96 96),Z479,Z479⟩,⟨(R u57 Z1242 57),(R (R Z5608 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2212 u11 11) u44 44),(R Z7031 u44 44),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨Z3469,Z7818,Z3469,Z3469⟩⟩,⟨⟨Z652,(R (R Z5060 u32 32) u96 96),Z652,Z652⟩,⟨(R u62 Z1507 62),Z5791,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2509 57),(R Z7339 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4071 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z947,(R Z5265 u120 120),Z947,Z947⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,⟨(R u62 Z2787 62),(R (R Z7548 u44 44) u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1087,(R Z5412 u120 120),Z1087,Z1087⟩,⟨(R u36 Z2036 36),Z6921,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u128 (R u124 Z3103 124) 128),(R Z7708 u44 44),(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨(R u75 Z523 75),Z4862,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u28 Z1299 28),(R (R Z5628 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u75 Z2235 75),Z7073,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3517,(R Z7835 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5096,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5823,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2582 u52 52),Z7383,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4172,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),(R Z5289 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1921,(R Z6837 u52 52),Z1921,Z1921⟩,⟨Z2863,Z7599,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),(R Z4624 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z5470 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6944 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,(R Z7772 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u75 Z573 75),Z4933,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u75 Z1381 75),(R Z5714 u120 120),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2336,Z7112,Z2336,Z2336⟩,Z3575⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5142,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1700 65),Z6029,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z7438,Z2640,Z2640⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5184 u120 120),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1759 u100 100),Z6713,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,(R Z7481 u52 52),Z2665,Z2665⟩⟩,⟨⟨Z294,Z4300,Z294,Z294⟩,⟨Z1032,(R (R Z5346 u32 32) u96 96),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6874 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7629 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R (R Z4738 u32 32) u96 96),Z459,Z459⟩,⟨Z1205,Z5545,Z1205,Z1205⟩,⟨(R (R Z2162 u44 44) u46 46),Z7010,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3418,Z7803,Z3418,Z3418⟩⟩,⟨⟨Z628,(R Z5018 u120 120),Z628,Z628⟩,⟨(R Z1470 u61 61),(R Z5761 u112 112),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7299,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z885,(R (R Z5239 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1814 u67 67) u100 100),Z6786,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2764,(R Z7514 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4439 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,(R Z5387 u120 120),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6893,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7676 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z483,(R (R Z4800 u32 32) u96 96),Z483,Z483⟩,⟨(R u121 Z1270 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z7036 u52 52),Z2220,Z2220⟩,⟨Z3473,(R Z7823 u44 44),Z3473,Z3473⟩⟩,⟨⟨Z663,Z5067,Z663,Z663⟩,⟨(R u62 Z1519 62),(R Z5797 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2521 57),Z7350,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R Z4096 u112 112),Z141,Z141⟩,⟨Z954,Z5271,Z954,Z954⟩,⟨Z1895,Z6813,Z1895,Z1895⟩,⟨Z2825,(R (R Z7553 u44 44) u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4528 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5433 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2044,Z6926,Z2044,Z2044⟩,⟨(R u62 Z3192 62),Z7718,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4876 u112 112),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1313,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨(R u124 Z2278 124),Z7077,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3524,(R Z7843 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5116 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5832 u120 120),Z1659,Z1659⟩,⟨Z2589,Z7387,Z2589,Z2589⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4200,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,Z5298,Z982,Z982⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R Z2874 u120 120),Z7607,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z386,(R Z4640 u120 120),Z386,Z386⟩,⟨(R u7 Z1149 7),(R Z5489 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R (R Z6955 u44 44) u82 82),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,(R Z7778 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u75 Z579 75),(R Z4949 u120 120),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R Z1389 u92 92),(R Z5722 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7146,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨Z765,Z5148,Z765,Z765⟩,⟨Z1706,Z6337,Z1706,Z1706⟩,⟨Z2645,Z7455,Z2645,Z2645⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5197,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R Z6727 u44 44),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u124 Z2707 124),(R Z7488 u52 52),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z298,(R (R Z4320 u32 32) u96 96),Z298,Z298⟩,⟨Z1048,Z5363,Z1048,Z1048⟩,⟨(R u7 Z1984 7),(R Z6878 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7639 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z467,Z4759,Z467,Z467⟩,⟨(R Z1229 u96 96),(R (R Z5598 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,Z7019,Z2177,Z2177⟩,⟨Z3446,(R Z7808 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z635,Z5032,Z635,Z635⟩,⟨Z1485,(R (R Z5771 u112 112) u120 120),Z1485,Z1485⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7305 u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5243 u32 32) u96 96),Z926,Z926⟩,⟨(R u36 Z1819 36),(R Z6793 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7519 u82 82),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R Z5394 u120 120),Z1075,Z1075⟩,⟨(R u71 Z2021 71),(R Z6897 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R Z7682 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z487,(R (R Z4829 u32 32) u96 96),Z487,Z487⟩,⟨(R u121 Z1277 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2224 75),Z7060,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3493,(R Z7827 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z679,Z5073,Z679,Z679⟩,⟨(R u63 Z1566 63),Z5803,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),Z7367,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3721⟩⟩,⟨⟨⟨Z181,Z4128,Z181,Z181⟩,⟨(R Z966 u67 67),Z5277,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1900,Z6823,Z1900,Z1900⟩,⟨Z2831,(R (R Z7561 u44 44) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z343 7),Z4540,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5437 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2054,Z6931,Z2054,Z2054⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7723 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4891 u120 120),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R Z5640 u32 32) u96 96) u120 120),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2308,(R Z7087 u82 82),Z2308,Z2308⟩,⟨Z3533,Z7847,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R Z5843 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7391,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4220,Z247,Z247⟩,⟨Z1003,(R Z5304 u120 120),Z1003,Z1003⟩,⟨Z1940,(R Z6859 u44 44),Z1940,Z1940⟩,⟨Z2881,(R Z7614 u44 44),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4664 u112 112) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5503 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7784,Z3375,Z3375⟩⟩,⟨⟨Z587,(R (R Z4981 u32 32) u96 96),Z587,Z587⟩,⟨(R u28 Z1408 28),(R Z5732 u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2402,Z7158,Z2402,Z2402⟩,Z3596⟩,⟨⟨Z776,(R Z5154 u120 120),Z776,Z776⟩,⟨Z1720,Z6509,Z1720,Z1720⟩,⟨Z2651,Z7461,Z2651,Z2651⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z5209 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1771 36),Z6742,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2740 u61 61),(R (R Z7497 u44 44) u82 82),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4407,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,(R Z5375 u112 112),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z6883 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7658 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,Z4774,Z473,Z473⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5602 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7026,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3454,(R (R Z7813 u44 44) u52 52),Z3454,Z3454⟩⟩,⟨⟨Z647,Z5042,Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),Z5779,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7326,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3999 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,(R Z5261 u112 112),Z942,Z942⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6801 u82 82),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u62 Z2780 62),(R (R Z7537 u52 52) u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4451 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R Z5400 u112 112) u120 120),Z1079,Z1079⟩,⟨Z2030,Z6917,Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z7702,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z491,(R (R Z4833 u32 32) u96 96),Z491,Z491⟩,⟨Z1288,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1288,Z1288⟩,⟨(R u75 Z2230 75),(R Z7066 u52 52),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3501,Z7831,Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),Z5080,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,(R Z5811 u120 120),Z1590,Z1590⟩,⟨(R u121 Z2550 121),Z7377,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z4140 u32 32) u96 96),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z970,(R Z5282 u120 120),Z970,Z970⟩,⟨Z1908,Z6833,Z1908,Z1908⟩,⟨(R u63 Z2839 63),Z7572,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4607,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6938,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3317,(R Z7729 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z557,Z4921,Z557,Z557⟩,⟨(R u28 Z1346 28),Z5708,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7094 u82 82),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R Z7852 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5124 u32 32) u96 96) u120 120),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1692 65),(R Z5854 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z7417,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨Z285,Z4260,Z285,Z285⟩,⟨(R (R Z1018 u82 82) u92 92),Z5321,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R Z1950 u46 46),(R Z6865 u44 44),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7620,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4683 u120 120),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u71 Z1172 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6981,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7789 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z602,(R (R Z4985 u32 32) u96 96),Z602,Z602⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),Z5739,(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,⟨(R u63 Z2407 63),(R Z7165 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3610⟩,⟨⟨(R Z783 u32 32),Z5168,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,Z6653,Z1729,Z1729⟩,⟨Z2657,Z7468,Z2657,Z2657⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34809 ok34809)
