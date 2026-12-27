import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25912 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412417942723020161048) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 9150566961834990714964) (lf 12148056197) (lf 12148056197)) (node (lf 123159329751244) (lf 8781623037976501747732) (lf 123159329751244) (lf 123159329751244)) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 954848888547016732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094074917) (lf 137999045009434) (lf 4094074917) (lf 4094074917)) (lf 53332287332377) (lf 3293455)) (node (node (lf 7822230220957885309074) (lf 1026937269984591916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 13356277955) (lf 1130494776672829472) (lf 13356277955) (lf 13356277955)) (lf 53332690018385) (lf 3244363)) (node (node (lf 18143888236565) (lf 9150593965840568942644) (lf 18143888236565) (lf 18143888236565)) (node (lf 120410416455883) (lf 6051198663690790535176) (lf 120410416455883) (lf 120410416455883)) (lf 9076870067985174806694) (lf 702645113813434392))) (node (node (node (lf 1597575) (lf 7527082313574408159256) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 8486484176279750525014) (lf 1351817) (lf 1351817)) (node (lf 48933972369477) (lf 972865487422292000) (lf 48933972369477) (lf 48933972369477)) (lf 8121147481)) (node (node (lf 2214731789) (lf 9150395794262824747036) (lf 2214731789) (lf 2214731789)) (node (lf 104465551376534) (lf 1130534357481406472) (lf 104465551376534) (lf 104465551376534)) (lf 136903762026649) (lf 3490077)) (node (node (lf 13745439023113) (lf 1026943867054456876) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295802051) (lf 1130507971215212582) (lf 14295802051) (lf 14295802051)) (lf 6913040483) (lf 3359067)) (node (node (lf 990879889489084556) (lf 8265105217603160948794) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535388921869) (lf 7969714090555602108424) (lf 44535388921869) (lf 44535388921869)) (lf 129207851638955) (lf 963856091224653852))) (node (node (node (lf 13221568645) (lf 8412634115505134338072) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099490) (lf 136353804124246) (lf 128655344099490) (lf 128655344099490)) (node (lf 9003002018649834291348) (lf 8781560015069509140550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153058959936815324)) (node (node (lf 10403111059) (lf 9150548916650155622428) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 1130494775867523092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9224371956933029675210) (lf 3375405)) (node (node (lf 88520954929301) (lf 8264979113515059462196) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736546106338197510) (lf 1130534359763107882) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 57731139264581) (lf 3309929)) (node (node (lf 53328528777241) (lf 9150611983537613340730) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 131407411994831) (lf 1053944576446644282))) (node (node (node (lf 1122313) (lf 8412697165899917639704) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 8634103170363527299168) (lf 3557187603) (lf 3557187603)) (lf 118211661586583) (lf 3260675)) (node (node (lf 117108257235091) (lf 1026919677798285356) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 1130522263792844822) (lf 1564735) (lf 1564735)) (lf 53332690034775) (lf 3473723)) (node (node (lf 50029859659795) (lf 9150539922645040398388) (lf 50029859659795) (lf 50029859659795)) (node (lf 14564253833) (lf 1130525565817438282) (lf 14564253833) (lf 14564253833)) (lf 61029942616163) (lf 3449251)) (node (node (lf 6644129827) (lf 9150593979034708475980) (lf 6644129827) (lf 6644129827)) (node (lf 14966972619) (lf 5903633724897170210836) (lf 14966972619) (lf 14966972619)) (lf 2023651) (lf 15033491552)))) (node (node (node (node (lf 286731) (lf 837753097467297816) (lf 286731) (lf 286731)) (node (lf 1324083581831888902) (lf 123159530176596) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 6107619411) (lf 7969714098252183502870) (lf 6107619411) (lf 6107619411)) (lf 8121147495)) (node (node (lf 13691363460) (lf 1026906483658686492) (lf 13691363460) (lf 13691363460)) (node (lf 93091568025196665124454420) (lf 138002668888144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14564384981) (lf 3162391)) (node (node (lf 1237015) (lf 981902372551442476) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1130514567882424352) (lf 13624729795) (lf 13624729795)) (lf 1585320401457315872) (lf 3211601)) (node (node (lf 33537319477269) (lf 9150611980239078457396) (lf 33537319477269) (lf 33537319477269)) (node (lf 129207314784459) (lf 7969660047360073564168) (lf 129207314784459) (lf 129207314784459)) (lf 1925227) (lf 954846692946640920))) (node (node (node (lf 873787397950718084) (lf 8264952076524132401176) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827026571307) (lf 8412724221582542372950) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308436063486623764) (lf 7453376409769309945894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 140754200477940)) (node (node (lf 5436088337) (lf 9150422815860589019164) (lf 5436088337) (lf 5436088337)) (node (lf 135252682260630) (lf 1130488178260787212) (lf 135252682260630) (lf 135252682260630)) (lf 1794139) (lf 3277089)) (node (node (lf 48930482233367) (lf 1117015860944044076) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867589) (lf 1130522264866586662) (lf 14295867589) (lf 14295867589)) (lf 7181492323) (lf 3490139)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (node (lf 121509793849541) (lf 8191246156226359771144) (lf 121509793849541) (lf 121509793849541)) (lf 9224435015574619766954) (lf 837768495797583924))) (node (node (node (lf 11074183301) (lf 8265096191712208519192) (lf 11074183301) (lf 11074183301)) (node (lf 1351112876580225060) (lf 9150593986731289870426) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 48934106488855) (lf 999917871512141912) (lf 48934106488855) (lf 48934106488855)) (lf 7449862207)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1130514567077117972) (lf 105015911276699) (lf 105015911276699)) (lf 9224371956382669815962) (lf 3375413)) (node (node (lf 119307817394327) (lf 7822338320538517733428) (lf 119307817394327) (lf 119307817394327)) (node (lf 14430036163) (lf 1130522266477199422) (lf 14430036163) (lf 14430036163)) (lf 13134604255219359170596) (lf 3441003)) (node (node (lf 10805813401) (lf 136351925076026) (lf 10805813401) (lf 10805813401)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (lf 131407344877774) (lf 1035944469373550599))) (node (node (node (lf 1188963496369373188) (lf 8412724187497681911832) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550840499) (lf 9150621011627589025888) (lf 12550840499) (lf 12550840499)) (lf 9076798002144061571222) (lf 3211529)) (node (node (lf 86321931657349) (lf 963872580610506796) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564859) (lf 1130491477735243802) (lf 1564859) (lf 1564859)) (lf 6376087639) (lf 3309887)) (node (node (lf 85232590957989897477251082) (lf 8486466143189543338036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 118761216065732) (lf 1130525566220091472) (lf 118761216065732) (lf 118761216065732)) (lf 65427989127239) (lf 3375485)) (node (node (lf 11476983971) (lf 9150639015030982262860) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 7674521155976508391444) (lf 16040845519) (lf 16040845519)) (lf 2056403) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 981868287690637336) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 9150611997831264501844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 8191246163922941165590) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 385041) (lf 7822230220953321111580) (lf 385041) (lf 385041)) (node (lf 1098977826827436180) (lf 1130488177992351752) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136904298930391) (lf 3293463)) (node (node (lf 10256777031044682629126) (lf 14362001452) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 137999447556128) (lf 15235375299) (lf 15235375299)) (lf 123709890961569) (lf 3375445)) (node (node (lf 10478020867438799912972) (lf 128654940913716) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129207314768067) (lf 6051207670890045292552) (lf 129207314768067) (lf 129207314768067)) (lf 1630363545429098538) (lf 1008889888475185176))) (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9150593984532266614870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 8191327237512327004198) (lf 119311307530389) (lf 119311307530389)) (lf 25502318652)) (node (node (lf 3422724115) (lf 8265096193911231774748) (lf 3422724115) (lf 3422724115)) (node (lf 20938948632) (lf 1130514566540247052) (lf 20938948632) (lf 20938948632)) (lf 1558297154224275482) (lf 3227943)) (node (node (lf 18143619751945) (lf 15435874348) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 1130507971483648042) (lf 14295801989) (lf 14295801989)) (lf 15369789603) (lf 3440993)) (node (node (lf 4228112411) (lf 8486484160886587736122) (lf 4228112411) (lf 4228112411)) (node (lf 130306155323589) (lf 8781650052977196253192) (lf 130306155323589) (lf 130306155323589)) (lf 15906676941) (lf 981883683873701940))) (node (node (node (lf 73735) (lf 9150539907251877609496) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 9150612001129799385178) (lf 3154468903) (lf 3154468903)) (lf 103367511432038939215151174) (lf 210014103650366)) (node (node (lf 46732801122323) (lf 9150620974244193681436) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126004372998013082) (lf 1130491477466808342) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 14832853149) (lf 3522869)) (node (node (lf 7969714099905612644488) (lf 9150503893848021368884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503909063) (lf 1130525565414785092) (lf 15503909063) (lf 15503909063)) (lf 125909316706469) (lf 3359091)) (node (node (lf 123156108116120) (lf 8265105227498765598796) (lf 123156108116120) (lf 123156108116120)) (node (lf 6375989319) (lf 675616916899020812) (lf 6375989319) (lf 6375989319)) (lf 811059) (lf 1008923973335646294))) (node (node (node (lf 1253513) (lf 8634103130781108699160) (lf 1253513) (lf 1253513)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (lf 1777753) (lf 3326217)) (node (node (lf 117108257235077) (lf 12482723884) (lf 117108257235077) (lf 117108257235077)) (node (lf 2105505) (lf 1130507970409906202) (lf 2105505) (lf 2105505)) (lf 123710025195727) (lf 3162439)) (node (node (lf 120409073885339) (lf 8265123228703135580212) (lf 120409073885339) (lf 120409073885339)) (node (lf 118761216065672) (lf 138003608305758) (lf 118761216065672) (lf 118761216065672)) (lf 65427854647335) (lf 3473789)) (node (node (lf 15235113123) (lf 8412679184486756958292) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395921) (lf 7969714097152671875092) (lf 53331750395921) (lf 53331750395921)) (lf 1728691) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 1053925882802307096) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 9150639019429028773972) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 8191327230915257237530) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 81605370723245044590002182) (lf 8412526031313100505116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819161239) (lf 1130514566271811592) (lf 12819161239) (lf 12819161239)) (lf 15101272277) (lf 3277083)) (node (node (lf 14429642899) (lf 1035947767908483116) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 1130517866685792292) (lf 55531042086981) (lf 55531042086981)) (lf 9445746397716005126304) (lf 3539285)) (node (node (lf 121506572230805) (lf 7896161328929044070458) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173263995074) (lf 7969669054559328321544) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 130307900137643) (lf 10201653272))) (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (node (lf 12483649698) (lf 126458199326806) (lf 12483649698) (lf 12483649698)) (node (lf 9003002018649834406084) (lf 972870984980430890) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105589)) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 1130534357749841932) (lf 34638576115755) (lf 34638576115755)) (lf 122610379350219) (lf 3195179)) (node (node (lf 2214797321) (lf 16643981356) (lf 2214797321) (lf 2214797321)) (node (lf 125908377182341) (lf 1130517867088445482) (lf 125908377182341) (lf 125908377182341)) (lf 15772442819) (lf 3391845)) (node (node (lf 6375858207) (lf 8486511182484352008250) (lf 6375858207) (lf 6375858207)) (node (lf 8707800064226900869260) (lf 6051198665889813790732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449960527) (lf 12080021515))) (node (node (node (lf 1122439) (lf 8486466127796380549144) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 122610110881943) (lf 3162371)) (node (node (lf 46732801187861) (lf 954862082686615596) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 1130507970141470742) (lf 4094124061) (lf 4094124061)) (lf 14832804045) (lf 3277113)) (node (node (lf 972865490711117960) (lf 8412670159695316156468) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14027382981) (lf 1130525565549002822) (lf 14027382981) (lf 14027382981)) (lf 1099004218327990436) (lf 3252619)) (node (node (lf 2886000675) (lf 9150566957436944203852) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 8191327223218675843084) (lf 14027448519) (lf 14027448519)) (lf 2056437) (lf 1035947770123173978))) (node (node (node (lf 614411) (lf 128653061865496) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 66526963769431) (lf 3162383)) (node (node (lf 117110136348821) (lf 1117004865827602476) (lf 117110136348821) (lf 117110136348821)) (node (lf 5033730115) (lf 1130525562596212762) (lf 5033730115) (lf 5033730115)) (lf 123160269373646) (lf 3293511)) (node (node (lf 119859250954395) (lf 9150566944242804670516) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829979607107) (lf 5460866824533992112136) (lf 58829979607107) (lf 58829979607107)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 10773132750418740527108) (lf 9150548947436481200212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027448525) (lf 8191246162823429537812) (lf 14027448525) (lf 14027448525)) (lf 958549) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 8412724220483030745172) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 1071938082557460500) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 112710479093893) (lf 963856087935975452) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074901) (lf 137999716098084) (lf 4094074901) (lf 4094074901)) (lf 66526426865689) (lf 3326223)) (node (node (lf 7822230218758660702340) (lf 1053958868151468076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13624713411) (lf 1130496975696117792) (lf 13624713411) (lf 13624713411)) (lf 53332689952801) (lf 3342667)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206509478091) (lf 6272559592575707807752) (lf 129206509478091) (lf 129206509478091)) (lf 66527500755045) (lf 810731504870522904))) (node (node (node (lf 1335443) (lf 7822230218754297856024) (lf 1335443) (lf 1335443)) (node (lf 11141415048) (lf 8634058128869695373398) (lf 11141415048) (lf 11141415048)) (node (lf 46734814781461) (lf 999887085186564128) (lf 46734814781461) (lf 46734814781461)) (lf 8121032793)) (node (node (lf 5435957261) (lf 8412553052910864777244) (lf 5435957261) (lf 5435957261)) (node (lf 135252682358950) (lf 666609718516678668) (lf 135252682358950) (lf 135252682358950)) (lf 15101272217) (lf 3522845)) (node (node (lf 1677910037) (lf 1035951066443415596) (lf 1677910037) (lf 1677910037)) (node (lf 15369543875) (lf 1130512369261789222) (lf 15369543875) (lf 15369543875)) (lf 7181475939) (lf 3391835)) (node (node (lf 990878240020267148) (lf 8412679170193105797178) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1495239061920055308) (lf 8191075019440519381000) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 9224444023324234498250) (lf 1035913685262712860))) (node (node (node (lf 10000375941) (lf 8486421091800106762264) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 8486511200076538052698) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 8191327255104513048646) (lf 1761367) (lf 1761367)) (lf 7986864223)) (node (node (lf 12013723795) (lf 8486484144393913319452) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 1130496974890811412) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9224371956933029675162) (lf 3457325)) (node (node (lf 84122774184073) (lf 8412553066105004310580) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504854511622) (lf 1130512370872401982) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 55531981545509) (lf 3342697)) (node (node (lf 53328528777233) (lf 8634112156672061128762) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (lf 16040935654) (lf 1116994971229945914))) (node (node (node (lf 9739988966106397196292) (lf 8634058094784834912280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959840787) (lf 125359358771296) (lf 3959840787) (lf 3959840787)) (lf 122609976533143) (lf 3318163)) (node (node (lf 99516339626131) (lf 12080021548) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341807) (lf 1130525562327777302) (lf 4228341807) (lf 4228341807)) (lf 6510338139) (lf 3522875)) (node (node (lf 50031738740763) (lf 8043744285419708792884) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564335813) (lf 138002266128458) (lf 14564335813) (lf 14564335813)) (lf 57731273482311) (lf 3506553)) (node (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 6051207677487115059220) (lf 16040714443) (lf 16040714443)) (lf 2023635) (lf 1117015861950873696)))) (node (node (node (node (lf 548875) (lf 918817891967926296) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 9150593983432754987092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839151123) (lf 8191075027137100775446) (lf 5839151123) (lf 5839151123)) (lf 8121147479)) (node (node (lf 13691486349) (lf 1053928081825562652) (lf 13691486349) (lf 13691486349)) (node (lf 99517816152213) (lf 138003608412254) (lf 99517816152213) (lf 99517816152213)) (lf 136903762043093) (lf 3211543)) (node (node (lf 10256524826167014998022) (lf 1008923970718318636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161600707) (lf 1130517866417356832) (lf 14161600707) (lf 14161600707)) (lf 123710025179345) (lf 3244369)) (node (node (lf 10478020867438799962132) (lf 8634112153373526245428) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 120410416439491) (lf 8781316786604770230280) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459) (lf 954846689523597323))) (node (node (node (lf 1089541) (lf 8412526029114077249560) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 8486511197877514797142) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308434414017740820) (lf 8191246172719034187814) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056427)) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 1130491476795719692) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 52232909840411) (lf 3227941)) (node (node (lf 1677910025) (lf 1053967664244621356) (lf 1677910025) (lf 1677910025)) (node (lf 15369609413) (lf 1130525563401519142) (lf 15369609413) (lf 15369609413)) (lf 15504023779) (lf 3318163)) (node (node (lf 4228128799) (lf 9150548933142830039098) (lf 4228128799) (lf 4228128799)) (node (lf 130305886871749) (lf 8191327221019652587528) (lf 130305886871749) (lf 130305886871749)) (lf 9224444022773874507946) (lf 954862086109429812))) (node (node (node (lf 13221666949) (lf 8412670144302153367576) (lf 13221666949) (lf 13221666949)) (node (lf 1351112876580225036) (lf 8486529214475047567450) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 52232641470535) (lf 8781650096957661364312) (lf 52232641470535) (lf 52232641470535)) (lf 210014640652382)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1130517865612050452) (lf 105015911211163) (lf 105015911211163)) (lf 15101305051) (lf 3391797)) (node (node (lf 119307280507017) (lf 7896125296833490157620) (lf 119307280507017) (lf 119307280507017)) (node (lf 15503777987) (lf 1130525565012131902) (lf 15503777987) (lf 15503777987)) (lf 13134604253569890156580) (lf 3457387)) (node (node (lf 123705863938201) (lf 7896161338824648720460) (lf 123705863938201) (lf 123705863938201)) (node (lf 5302214727) (lf 8191020978444014092300) (lf 5302214727) (lf 5302214727)) (lf 974947) (lf 14228185172))) (node (node (node (lf 1188963496839159814) (lf 8486511163792654336024) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 9076770979996205891734) (lf 3227913)) (node (node (lf 99516339658901) (lf 1008908577555300396) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564833) (lf 1130493676758532122) (lf 1564833) (lf 1564833)) (lf 6376087631) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8634040095779488186420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972891882010476680) (lf 138002668781648) (lf 972891882010476680) (lf 972891882010476680)) (lf 57731273252903) (lf 3391869)) (node (node (lf 12013854883) (lf 136353133035596) (lf 12013854883) (lf 12013854883)) (node (lf 8781650092566125297862) (lf 7969669061156398088212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056371) (lf 1117018059967332359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857513496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 126458065109076) (lf 1368227) (lf 1368227)) (node (lf 14295916691) (lf 8191327228716233981974) (lf 14295916691) (lf 14295916691)) (lf 16712130775)) (node (node (lf 647185) (lf 7896017197248293535772) (lf 647185) (lf 647185)) (node (lf 134152566636692) (lf 1130491476527284232) (lf 134152566636692) (lf 134152566636692)) (lf 16711885015) (lf 3162395)) (node (node (lf 10268893331) (lf 1117010363385823276) (lf 10268893331) (lf 10268893331)) (node (lf 8338874188302428700867) (lf 1130534359092019232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397716005191888) (lf 3391829)) (node (node (lf 88521223397525) (lf 9150639001836842729524) (lf 88521223397525) (lf 88521223397525)) (node (lf 981897982156300482) (lf 6272568599774962565128) (lf 981897982156300482) (lf 981897982156300482)) (lf 1630363545428901930) (lf 1026904284635267079))) (node (node (node (lf 4630585349) (lf 9150395792063801491480) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 8634103164865969160278) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112149942421) (lf 972868785957175334) (lf 117112149942421) (lf 117112149942421)) (lf 2105595)) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1130517865075179532) (lf 1531963) (lf 1531963)) (lf 1558297154224209946) (lf 3260711)) (node (node (lf 2214797333) (lf 1117019159478976556) (lf 2214797333) (lf 2214797333)) (node (lf 15369543813) (lf 1130511270018580522) (lf 15369543813) (lf 15369543813)) (lf 15772475619) (lf 3490145)) (node (node (lf 6375596059) (lf 8634058113476532584506) (lf 6375596059) (lf 6375596059)) (node (lf 130305886822541) (lf 5534689831825006821388) (lf 130305886822541) (lf 130305886822541)) (lf 130307833233612) (lf 1035926879402246196))) (node (node (node (lf 188423) (lf 8043744270026546003992) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 8634112174264247173210) (lf 4228243499) (lf 4228243499)) (lf 103367511432038939215151126) (lf 17249018081)) (node (node (lf 29139004497941) (lf 9150638988642703196188) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 1130493676490096662) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305045) (lf 3178809)) (node (node (lf 972865490711134356) (lf 7896161325630509187124) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 127008023044291) (lf 1130534361507938372) (lf 127008023044291) (lf 127008023044291)) (lf 130307497435301) (lf 3391859)) (node (node (lf 1335331) (lf 8486466156383682871372) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 8191048000041778364428) (lf 7449731143) (lf 7449731143)) (lf 679987) (lf 1035945571099918422))) (node (node (node (lf 106507) (lf 125354526933016) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 128658162139236) (lf 1466515) (lf 1466515)) (lf 53332287348821) (lf 3195149)) (node (node (lf 117110136316053) (lf 1116994970222805036) (lf 117110136316053) (lf 117110136316053)) (node (lf 17181425824) (lf 1130512368456482842) (lf 17181425824) (lf 17181425824)) (lf 123710025162959) (lf 3211591)) (node (node (lf 120409073868947) (lf 8412697181293080428596) (lf 120409073868947) (lf 120409073868947)) (node (lf 118761216049288) (lf 1071978764957499486) (lf 118761216049288) (lf 118761216049288)) (lf 127008828350631) (lf 3506557)) (node (node (lf 1351717) (lf 8486466160781729382484) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292496) (lf 738671709728833556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9224480056518695862450) (lf 15435874315)))) (node (node (node (node (lf 1597573) (lf 10200907800) (lf 1597573) (lf 1597573)) (node (lf 1368229) (lf 136353669906516) (lf 1368229) (lf 1368229)) (node (lf 14698569923) (lf 972862188887408666) (lf 14698569923) (lf 14698569923)) (lf 2023639)) (node (node (lf 1695879) (lf 8486313007608072929308) (lf 1695879) (lf 1695879)) (node (lf 16577454247) (lf 1130522262853320712) (lf 16577454247) (lf 16577454247)) (lf 123709622493337) (lf 3293467)) (node (node (lf 963853893275631750) (lf 1053962166686400556) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042021381) (lf 1130525563267301412) (lf 55531042021381) (lf 55531042021381)) (lf 9445746397715736690848) (lf 3359063)) (node (node (lf 88521223348365) (lf 8265096210403906191418) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 8191029983444245594120) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411962059) (lf 1116976279532273688))) (node (node (node (lf 4630683653) (lf 9150422813661565763608) (lf 4630683653) (lf 4630683653)) (node (lf 15704875170) (lf 9150621006130030886998) (lf 15704875170) (lf 15704875170)) (node (lf 9003002018649834406036) (lf 972881980096708670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105581)) (node (node (lf 10403094675) (lf 8265105201110486532124) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 1130485979774369812) (lf 34638576115739) (lf 34638576115739)) (lf 122610379350171) (lf 3244331)) (node (node (lf 48930482233353) (lf 7822257255745224917044) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412670172895966150788) (lf 1130522265135022122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772442787) (lf 3424613)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132620) (lf 6124985642184786214924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960495) (lf 1116991672695062580))) (node (node (node (lf 1237127) (lf 117657945423896) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 9150639022727563657306) (lf 7449600047) (lf 7449600047)) (lf 119311441649815) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 963869282075574316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094074925) (lf 1130512368188047382) (lf 4094074925) (lf 4094074925)) (lf 14832803997) (lf 3309881)) (node (node (lf 1269787) (lf 8486457135990288580660) (lf 1269787) (lf 1269787)) (node (lf 14564253893) (lf 1130534361642156102) (lf 14564253893) (lf 14564253893)) (lf 9003074083391570215076) (lf 3375481)) (node (node (lf 3422871587) (lf 8412724216084984234060) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 972854492306014220) (lf 14966989007) (lf 14966989007)) (lf 2007267) (lf 14630469639))) (node (node (node (lf 1155085) (lf 9150638986443679940632) (lf 1155085) (lf 1155085)) (node (lf 4094074931) (lf 136354877866086) (lf 4094074931) (lf 4094074931)) (lf 53332287348761) (lf 3211535)) (node (node (lf 117110136283269) (lf 963886874261880876) (lf 117110136283269) (lf 117110136283269)) (node (lf 5033746499) (lf 137999044902938) (lf 5033746499) (lf 5033746499)) (lf 123160269340878) (lf 3342663)) (node (node (lf 981886983818403986) (lf 8412724202890844700724) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99739700883462732043010058) (lf 5534653800828964536328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071983720075411622) (lf 3408255)) (node (node (lf 10773348923200854310916) (lf 8265123246295321624660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085573325) (lf 8191264177221939052564) (lf 123709085573325) (lf 123709085573325)) (lf 958517) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 548869) (lf 9150287705672744402968) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 8486511196778003169364) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 5903651740395191353366) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 10470137988) (lf 981870486713892892) (lf 10470137988) (lf 10470137988)) (node (lf 3557072917) (lf 138001460928574) (lf 3557072917) (lf 3557072917)) (lf 66526963769369) (lf 3178773)) (node (node (lf 7822230220957683957892) (lf 14227767340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (lf 53332287299617) (lf 3457357)) (node (node (lf 15944730714125) (lf 8634103146174271488052) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221763) (lf 7010429355525432049672) (lf 120410282221763) (lf 120410282221763)) (lf 197919140266084) (lf 837753102634795032))) (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 972867686445547556) (lf 48933972254741) (lf 48933972254741)) (lf 13872496543863466164312)) (node (node (lf 2214731785) (lf 8633913981795782049820) (lf 2214731785) (lf 2214731785)) (node (lf 135252682358934) (lf 1103463281961631756) (lf 135252682358934) (lf 135252682358934)) (lf 16711884953) (lf 3178785)) (node (node (lf 18143619768329) (lf 1053965465221333036) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 1130514568285077542) (lf 117111747289283) (lf 117111747289283)) (lf 6778806339) (lf 3440987)) (node (node (lf 990879889489035404) (lf 8486466146488078221370) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912724082885) (lf 720650714149552136) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023324234498218) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 112160387203096) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 8634085152666482901082) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775721031) (lf 8781623067663315697738) (lf 52232775721031) (lf 52232775721031)) (lf 7986864191)) (node (node (lf 14161207443) (lf 8634058096983858167836) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 1130507970007253012) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 9224371956933029609626) (lf 3522861)) (node (node (lf 119307280507029) (lf 102266661453876) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217821735768159698950) (lf 1130514569895690302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731139018789) (lf 3359083)) (node (node (lf 10625473221738958618640) (lf 126456320278586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (lf 16040935630) (lf 963886877550231636))) (node (node (node (lf 9739988966106397196292) (lf 119856968712216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289668610479358230546) (lf 9150612004428334268512) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 117108525670547) (lf 1116991671687872556) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341791) (lf 137998776467478) (lf 4228341791) (lf 4228341791)) (lf 6510338135) (lf 3162431)) (node (node (lf 50031738707987) (lf 8265105214304626065460) (lf 50031738707987) (lf 50031738707987)) (node (lf 14027366537) (lf 1130534361910591562) (lf 14027366537) (lf 14027366537)) (lf 61029942616135) (lf 3187075)) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 6272568606372032331796) (lf 14966972615) (lf 14966972615)) (lf 2023603) (lf 15301640199)))) (node (node (node (node (lf 286739) (lf 954846689523761176) (lf 286739) (lf 286739)) (node (lf 1324114368157466630) (lf 8634103163766457532500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14430150867) (lf 720658410730946582) (lf 14430150867) (lf 14430150867)) (lf 974951)) (node (node (lf 112160656171140) (lf 10469343260) (lf 112160656171140) (lf 112160656171140)) (node (lf 134152566751396) (lf 138004682154094) (lf 134152566751396) (lf 134152566751396)) (lf 119311441764505) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 1035945568885194796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235342531) (lf 1130522264463933472) (lf 15235342531) (lf 15235342531)) (lf 123710025179297) (lf 3293521)) (node (node (lf 10478020867438799962124) (lf 126455917625396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 129206509461699) (lf 5682272789415183171592) (lf 129206509461699) (lf 129206509461699)) (lf 58830516477995) (lf 963853892201398296))) (node (node (node (lf 872488965) (lf 8486313005409049673752) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 8634085150467459645526) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308436063486509076) (lf 909818391173873702) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056411)) (node (node (lf 1543675923) (lf 9150503880653881835548) (lf 1543675923) (lf 1543675923)) (node (lf 8120606745) (lf 1130496974353940492) (lf 8120606745) (lf 8120606745)) (lf 50033349713947) (lf 3162407)) (node (node (lf 48929945346057) (lf 15301640236) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758931077) (lf 137999850209318) (lf 13758931077) (lf 13758931077)) (lf 15772459235) (lf 3375457)) (node (node (lf 6375612447) (lf 8265123232001670463546) (lf 6375612447) (lf 6375612447)) (node (lf 112713566560397) (lf 972852293282758664) (lf 112713566560397) (lf 112713566560397)) (lf 15906726117) (lf 963869282075574279))) (node (node (node (lf 13221798021) (lf 8486457120597125791768) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 8634103167064992415834) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 47834326425623) (lf 210014640652350)) (node (node (lf 1220629) (lf 9150611967044938924060) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 1130534358286712852) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832853205) (lf 3424565)) (node (node (lf 119307817394325) (lf 8265060178308352278580) (lf 119307817394325) (lf 119307817394325)) (node (lf 14430101703) (lf 138001460822078) (lf 14430101703) (lf 14430101703)) (lf 13134604255219358924836) (lf 3285391)) (node (node (lf 15100813469) (lf 116561923440716) (lf 15100813469) (lf 15100813469)) (node (lf 6375989323) (lf 666609717644263436) (lf 6375989323) (lf 6375989323)) (lf 974931) (lf 1117009264881107028))) (node (node (node (lf 10268778629) (lf 123155503644696) (lf 10268778629) (lf 10268778629)) (node (lf 12148170899) (lf 9150639026026098540640) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061472918) (lf 3260681)) (node (node (lf 117108525703317) (lf 1026922976333217836) (lf 117108525703317) (lf 117108525703317)) (node (lf 2105535) (lf 1130494776270176282) (lf 2105535) (lf 2105535)) (lf 6376087583) (lf 3547567)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (node (lf 114362498449544) (lf 1130534362313244752) (lf 114362498449544) (lf 114362498449544)) (lf 56631493189671) (lf 3416479)) (node (node (lf 15235080355) (lf 8043744303011894837332) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 8191029990041315360788) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 1117018059967332363)))) (node (node (node (node (lf 1106053) (lf 1026904284635430936) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 9150621005030519259220) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 972859989864153110) (lf 14698602707) (lf 14698602707)) (lf 2040055)) (node (node (lf 385055) (lf 8043591149838238384156) (lf 385055) (lf 385055)) (node (lf 12819259543) (lf 1130493675550572552) (lf 12819259543) (lf 12819259543)) (lf 14564384921) (lf 3195163)) (node (node (lf 118207768879251) (lf 1008926169741606956) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 1130507971080994852) (lf 1613893) (lf 1613893)) (lf 8302034753247350751392) (lf 3424597)) (node (node (lf 88521223397517) (lf 136351522422836) (lf 88521223397517) (lf 88521223397517)) (node (lf 1053955576194228418) (lf 7010438362724686807048) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1630361895557480490) (lf 1026904284635267083))) (node (node (node (lf 1409392645) (lf 8043618169236979400728) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 125358687682646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237781) (lf 8191246174918057443370) (lf 121510599237781) (lf 121510599237781)) (lf 2056429)) (node (node (lf 3422773267) (lf 8486457122796149047324) (lf 3422773267) (lf 3422773267)) (node (lf 34638710399003) (lf 999876090942701580) (lf 34638710399003) (lf 34638710399003)) (lf 1558295504352788506) (lf 3309863)) (node (node (lf 1677893641) (lf 15704342572) (lf 1677893641) (lf 1677893641)) (node (lf 125908377247941) (lf 1130512369530224682) (lf 125908377247941) (lf 125908377247941)) (lf 15504007363) (lf 3514795)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (node (lf 8707854109071898132676) (lf 5682263784414951669772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999) (lf 12080021511))) (node (node (node (lf 319495) (lf 8265105198911463276568) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (lf 119311441748119) (lf 2105593)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 1130494776001740822) (lf 4094124085) (lf 4094124085)) (lf 15101305037) (lf 3211577)) (node (node (lf 972861642219094152) (lf 8043735278220454035508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127008023109831) (lf 1130514570432561222) (lf 127008023109831) (lf 127008023109831)) (lf 1099008066820260036) (lf 3424627)) (node (node (lf 2617548835) (lf 9150548943038434689100) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 738667311682322444) (lf 7449862223) (lf 7449862223)) (lf 13651122103079349665842) (lf 14362402902))) (node (node (node (lf 221195) (lf 126454038577176) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 9150639028225121796196) (lf 12550824099) (lf 12550824099)) (lf 66526426882133) (lf 3244301)) (node (node (lf 99516339626117) (lf 963882476215304236) (lf 99516339626117) (lf 99516339626117)) (node (lf 1597507) (lf 1130514567479771162) (lf 1597507) (lf 1597507)) (lf 122610245099727) (lf 3227975)) (node (node (lf 102265051635858) (lf 8634058110177997701172) (lf 102265051635858) (lf 102265051635858)) (node (lf 1663051) (lf 1130534363252768862) (lf 1663051) (lf 1663051)) (lf 131407143297191) (lf 3539325)) (node (node (lf 55528357404707) (lf 8634040113371674230868) (lf 55528357404707) (lf 55528357404707)) (node (lf 1513254010252525584) (lf 7969759133148945661972) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 991349) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 1116976278525018136) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 8265123247394833252438) (lf 11208532105) (lf 11208532105)) (node (lf 14698569875) (lf 999883786651680794) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 1687686) (lf 8633886960198017777692) (lf 1687686) (lf 1687686)) (node (lf 16577454231) (lf 1130525561388253192) (lf 16577454231) (lf 16577454231)) (lf 16711885013) (lf 3391773)) (node (node (lf 1253401) (lf 14630469676) (lf 1253401) (lf 1253401)) (node (lf 11953868503918561476612) (lf 1130534359360454692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9445746396616225063072) (lf 3424599)) (node (node (lf 720662262378037388) (lf 9150539925943575281722) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1679437) (lf 675614717875765256) (lf 1679437) (lf 1679437)) (lf 131407411962027) (lf 810733703893778460))) (node (node (node (lf 9463472261) (lf 7822338305145354944536) (lf 9463472261) (lf 9463472261)) (node (lf 15704998059) (lf 128657222615126) (lf 15704998059) (lf 15704998059)) (node (lf 9002984002601856041108) (lf 8781650085962545086532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105565)) (node (node (lf 12013707411) (lf 8486466129995403804700) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1130488178797658132) (lf 34638576050203) (lf 34638576050203)) (lf 122610245066955) (lf 3260715)) (node (node (lf 5972959257) (lf 7896044232040197341236) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 1130525563669954602) (lf 1630279) (lf 1630279)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 53328528793629) (lf 9150593969139103825978) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854107422429315212) (lf 6272559594774731063308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759) (lf 954865384644313146))) (node (node (node (lf 1368199) (lf 9150548914451132366872) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (lf 135804250415255) (lf 3195139)) (node (node (lf 86321931657363) (lf 981883680853491756) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074909) (lf 1130514567211335702) (lf 4094074909) (lf 4094074909)) (lf 14832738461) (lf 3359035)) (node (node (lf 32437673631771) (lf 8634031088580233429044) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277897) (lf 1130517869235929162) (lf 13356277897) (lf 13356277897)) (lf 1099008066820014244) (lf 3408249)) (node (node (lf 6644097059) (lf 8486511192379956658252) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 999876090070286348) (lf 16040730831) (lf 16040730831)) (lf 2007219) (lf 14630469643))) (node (node (node (lf 42334217805837) (lf 136349643374616) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187621) (lf 136355146301546) (lf 3557187621) (lf 3557187621)) (lf 66526426882073) (lf 3244303)) (node (node (lf 6641530511650192507012) (lf 981901273039798316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5570650179) (lf 1130534358689366042) (lf 5570650179) (lf 5570650179)) (lf 122610177982670) (lf 3162443)) (node (node (lf 119859250946194) (lf 8486511179185817124916) (lf 119859250946194) (lf 119859250946194)) (node (lf 99740291179273090748661770) (lf 5534689829625983565832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108012517094375590) (lf 3441023)) (node (node (lf 12148056227) (lf 8486484175180238897236) (lf 12148056227) (lf 12148056227)) (node (lf 15101206735) (lf 8191327227616722354196) (lf 15101206735) (lf 15101206735)) (lf 2040053) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 155659) (lf 810731499300421656) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 8634085149367948017748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107603027) (lf 8191048005539336503318) (lf 6107603027) (lf 6107603027)) (lf 991351)) (node (node (lf 112160656171140) (lf 1008892084880769052) (lf 112160656171140) (lf 112160656171140)) (node (lf 33538661720085) (lf 138001997799494) (lf 33538661720085) (lf 33538661720085)) (lf 123709622509781) (lf 3195157)) (node (node (lf 7822230220957885309060) (lf 1117009263874179116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15235326147) (lf 1130512368859136032) (lf 15235326147) (lf 15235326147)) (lf 1585320401457315920) (lf 3178833)) (node (node (lf 18143888187405) (lf 125356405981236) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206375243971) (lf 7674512142180183867400) (lf 129206375243971) (lf 129206375243971)) (lf 197920146923622) (lf 954846689523597319))) (node (node (node (lf 1597603) (lf 8043591147639215128600) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 9150566962934502342742) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308436063486623812) (lf 999889284209819684) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1153058410315284696)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (node (lf 135251876954262) (lf 1130484879725854732) (lf 135251876954262) (lf 135251876954262)) (lf 9150593986187843240088) (lf 3244321)) (node (node (lf 2214797335) (lf 15033172012) (lf 2214797335) (lf 2214797335)) (node (lf 125908377182403) (lf 1130517866820010022) (lf 125908377182403) (lf 125908377182403)) (lf 6778806307) (lf 3473755)) (node (node (lf 2214846491) (lf 8634040099078023069754) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082829) (lf 8191102041038283653128) (lf 114912724082829) (lf 114912724082829)) (lf 9224444023324234301610) (lf 1116978478555529244))) (node (node (node (lf 13221601413) (lf 7896161310237346398232) (lf 13221601413) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 123159932829786) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232775720983) (lf 1071967769371410506) (lf 52232775720983) (lf 52232775720983)) (lf 7986733119)) (node (node (lf 12013756563) (lf 8412724189696705167388) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 1130512368053829652) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9224362949183415074970) (lf 3277107)) (node (node (lf 88520954929289) (lf 9150422829054728552500) (lf 88520954929289) (lf 88520954929289)) (node (lf 13893165251) (lf 1130517868430622782) (lf 13893165251) (lf 13893165251)) (lf 13134604255219359170628) (lf 3391851)) (node (node (lf 10625756950164884619280) (lf 128655343566906) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (lf 16040902862) (lf 1008922873824018516))) (node (node (node (lf 1188959098322862084) (lf 9150566928849641881624) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482931) (lf 126458870415456) (lf 1482931) (lf 1482931)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 117110136283283) (lf 954865381221548076) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432179320012783646) (lf 1130534358420930582) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 6510338079) (lf 3244351)) (node (node (lf 85231410240267290920763402) (lf 8412679166894570913844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14564237449) (lf 1130522267685158992) (lf 14564237449) (lf 14564237449)) (lf 61029942616103) (lf 3219847)) (node (node (lf 15235063971) (lf 9150621000632472748108) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 7010438369321756573716) (lf 16040714439) (lf 16040714439)) (lf 2056419) (lf 15301927012)))) (node (node (node (node (lf 548883) (lf 963853888912719896) (lf 548883) (lf 548883)) (node (lf 1324114368627269638) (lf 125358553464916) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14698586323) (lf 8191102048734865047574) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 253969) (lf 1116978477548273692) (lf 253969) (lf 253969)) (node (lf 134152566751380) (lf 1130485978969063432) (lf 134152566751380) (lf 134152566751380)) (lf 15101272279) (lf 3277079)) (node (node (lf 10256777031044749778950) (lf 1053959967663112236) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14161633475) (lf 1130525562998865952) (lf 14161633475) (lf 14161633475)) (lf 123710025113761) (lf 3342673)) (node (node (lf 10478020865789331144716) (lf 9150620987438333214772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 129207314800843) (lf 5903633718300100444168) (lf 129207314800843) (lf 129207314800843)) (lf 1630363545429098570) (lf 981868290710913048))) (node (node (node (lf 1409359877) (lf 8633886957998994522136) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 123159664394326) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 8781559997477323096102) (lf 119311307530437) (lf 119311307530437)) (lf 2056379)) (node (node (lf 1812111379) (lf 7896161312436369653788) (lf 1812111379) (lf 1812111379)) (node (lf 20938391576) (lf 1130507969470382092) (lf 20938391576) (lf 20938391576)) (lf 1558297154224275530) (lf 3211559)) (node (node (lf 5972893719) (lf 1117018059967332396) (lf 5972893719) (lf 5972893719)) (node (lf 15369674949) (lf 1130534359494672422) (lf 15369674949) (lf 15369674949)) (lf 15369789635) (lf 3408225)) (node (node (lf 2080595991) (lf 8412697184591615311930) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301381) (lf 999873891047030792) (lf 121510062301381) (lf 121510062301381)) (lf 15906726093) (lf 963869285364187188))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351112876580175884) (lf 125358956118106) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 52232641372183) (lf 210014640521278)) (node (node (lf 29139004465171) (lf 126454307012636) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004372998078618) (lf 1130488178931875862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14832853197) (lf 3473717)) (node (node (lf 720660063086346376) (lf 112162266251316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503843527) (lf 1130534361105285182) (lf 15503843527) (lf 15503843527)) (lf 130307497681061) (lf 3482023)) (node (node (lf 15100813465) (lf 9150539935839179931724) (lf 15100813465) (lf 15100813465)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 811091) (lf 981902375571374166))) (node (node (node (lf 1122437) (lf 9150593950447406153752) (lf 1122437) (lf 1122437)) (node (lf 1532083) (lf 136354475212896) (lf 1532083) (lf 1532083)) (lf 9076798001593970114710) (lf 3293449)) (node (node (lf 99516071190661) (lf 1053944574500093996) (lf 99516071190661) (lf 99516071190661)) (node (lf 17248542881) (lf 1130496975293464602) (lf 17248542881) (lf 17248542881)) (lf 123710025195735) (lf 3178821)) (node (node (lf 120407060603027) (lf 9150548929844295155764) (lf 120407060603027) (lf 120407060603027)) (node (lf 118760544960648) (lf 1130534362850115672) (lf 118760544960648) (lf 118760544960648)) (lf 61029808136231) (lf 3441021)) (node (node (lf 12013887651) (lf 8265105231896812109908) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412365) (lf 8781325800401094754324) (lf 53331750412365) (lf 53331750412365)) (lf 1859763) (lf 15435874311)))) (node (node (node (node (lf 1204357) (lf 1035911484024389656) (lf 1204357) (lf 1204357)) (node (lf 1892519) (lf 128657088397396) (lf 1892519) (lf 1892519)) (node (lf 14430134467) (lf 8191075029336124031002) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 647215) (lf 8264952078723155656732) (lf 647215) (lf 647215)) (node (lf 12013854871) (lf 1130507969201946632) (lf 12013854871) (lf 12013854871)) (lf 136903762043033) (lf 3244315)) (node (node (lf 14429659287) (lf 1026940568519524396) (lf 14429659287) (lf 14429659287)) (node (lf 46734412128323) (lf 1130514568150859812) (lf 46734412128323) (lf 46734412128323)) (lf 9445746397716005191840) (lf 3490133)) (node (node (lf 86322065875085) (lf 9150503897146556252218) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398221003) (lf 7674521149379438624776) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 130307900334283) (lf 1035911486239457304))) (node (node (node (lf 2483134469) (lf 8412553050711841521688) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 8634112172065223917654) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311307415701) (lf 8191327239711350259754) (lf 119311307415701) (lf 119311307415701)) (lf 2056413)) (node (node (lf 5570256915) (lf 116558702215196) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 1130525561656688652) (lf 33539064422427) (lf 33539064422427)) (lf 12765570287405265141786) (lf 3326247)) (node (node (lf 5972893717) (lf 1117021358502264876) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289221) (lf 1130514568553513002) (lf 117111747289221) (lf 117111747289221)) (lf 15504007331) (lf 3375461)) (node (node (lf 6375596055) (lf 9150566947541339553850) (lf 6375596055) (lf 6375596055)) (node (lf 8117504253868195217548) (lf 5903624713299868942348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960551) (lf 12080701492))) (node (node (node (lf 581639) (lf 8412679151501408124952) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 9150621008329054142554) (lf 4228243495) (lf 4228243495)) (lf 122610110881991) (lf 2105569)) (node (node (lf 46732801155093) (lf 918833285130780716) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 1130496975025029142) (lf 4094124077) (lf 4094124077)) (lf 15101304989) (lf 3227961)) (node (node (lf 972865490711134344) (lf 8265096207105371308084) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8486466157489704943750) (lf 1130517868967493702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1099008066820260004) (lf 3506547)) (node (node (lf 2885984291) (lf 119860458373196) (lf 2885984291) (lf 2885984291)) (node (lf 14027448523) (lf 747674510937079820) (lf 14027448523) (lf 14027448523)) (lf 2023669) (lf 1117010364392734806))) (node (node (node (lf 352267) (lf 9150620972045170425880) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 48934106603545) (lf 3293453)) (node (node (lf 117108525670533) (lf 13690830892) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 1130517866014703642) (lf 4765294659) (lf 4765294659)) (lf 123160269373654) (lf 3260743)) (node (node (lf 119857237680274) (lf 119858847760436) (lf 119857237680274) (lf 119857237680274)) (node (lf 58829979623499) (lf 138004682096744) (lf 58829979623499) (lf 58829979623499)) (lf 1108016365720846534) (lf 3359103)) (node (node (lf 55528894341157) (lf 117661971955796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1513262256791076880) (lf 765693307493105684) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 958565) (lf 702645107706527768)))) (node (node (node (node (lf 1335431) (lf 6862999526919656341528) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 8412697199984778100822) (lf 1368201) (lf 1368201)) (node (lf 1744981) (lf 8191327234213792120864) (lf 1744981) (lf 1744981)) (lf 8121147497)) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (node (lf 16577257623) (lf 137997836943368) (lf 16577257623) (lf 16577257623)) (lf 14564368537) (lf 3440925)) (node (node (lf 18143619768341) (lf 1117012562409111596) (lf 18143619768341) (lf 18143619768341)) (node (lf 13758931139) (lf 1130496976098770982) (lf 13758931139) (lf 13758931139)) (lf 1859683) (lf 3490135)) (node (node (lf 990879889489084564) (lf 8043744288718243676218) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388921925) (lf 8191047997842755108872) (lf 44535388921925) (lf 44535388921925)) (lf 131407411765419) (lf 954848891969896476))) (node (node (node (lf 10000343173) (lf 7896125281440327368728) (lf 10000343173) (lf 10000343173)) (node (lf 128655344099490) (lf 9150639020528540401750) (lf 128655344099490) (lf 128655344099490)) (node (lf 9003002017000365523092) (lf 909835983359918150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1941725)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1130491477332590612) (lf 32439015923739) (lf 32439015923739)) (lf 122610245001371) (lf 3309867)) (node (node (lf 5972893705) (lf 8043618184630142189620) (lf 5972893705) (lf 5972893705)) (node (lf 12027664488512300269574) (lf 138000118644778) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1876069) (lf 3506533)) (node (node (lf 53328528793625) (lf 125356808634426) (lf 53328528793625) (lf 53328528793625)) (node (lf 8707854109071898083468) (lf 7010429357724455305228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449927727) (lf 963872583899070522))) (node (node (node (lf 1630343) (lf 8265123213309972791320) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (lf 122609976631495) (lf 3252619)) (node (node (lf 99516071190675) (lf 1008905279020367916) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 1130517865746268182) (lf 4094009373) (lf 4094009373)) (lf 1826911) (lf 3391803)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027382921) (lf 1130522267282505802) (lf 14027382921) (lf 14027382921)) (lf 1892455) (lf 3424633)) (node (node (lf 3422904355) (lf 123158993305676) (lf 3422904355) (lf 3422904355)) (node (lf 13893198023) (lf 8781650055176219508748) (lf 13893198023) (lf 13893198023)) (lf 2056439) (lf 1117012563415990362))) (node (node (node (lf 80999653353768227677749252) (lf 810733698323677212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187605) (lf 137998105485324) (lf 3557187605) (lf 3557187605)) (lf 66526963769429) (lf 3260687)) (node (node (lf 7822122132367603810436) (lf 1008922871206674476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6644392003) (lf 1130493677161185312) (lf 6644392003) (lf 6644392003)) (lf 1843297) (lf 3195211)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 5903624711100845686792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1108016365720617126) (lf 3506559)) (node (node (lf 15369281699) (lf 8634058127770183745620) (lf 15369281699) (lf 15369281699)) (node (lf 15101206733) (lf 972858890352525332) (lf 15101206733) (lf 15101206733)) (lf 2007269) (lf 8264843990133075312664))))))
set_option maxRecDepth 524288 in
private def p25912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2baa08fc2eb0c6e17642f5862b023e067c1478d01030a227208fc5d90bd6177c315821f04420a9c1468143105d00f601e8089073a016403b811f159e027414c83c107f22bb457b8055199a1ad439586810e1a06fc342c2eb15d106fe0548099037e0fca08fc123157a330c0938ae880732bc454b8cd115b21a1c5578d011ac606545628b05023e334456c8d01032a2c140d48d63158a014c08586890d1e1d943a686850d66359c66680391642087458a46878486088458a46698c5a18bc36d8af119a22b643438b0502fa33dc05d8aaf158a027c09086688d0f334456c80a5024a19a66b2805100c6199c33487650ece1ab43438ccd1642359c557824304362c526b3c62d0c5e358c56280db02fe05e26b1c62d0c5e358a6b2c62d0c5e00b40178aaf158a358e05d819702f51b6e6b0805105d62ba40528139055e1b6c36c872b0e9a19bc3598063199a00c4576821b15d535860c385d90bd618ac14789909abf04940908abf19ee2a9a3bbc7790eee32aa6aecaef0b162bd26adc5e70bbe18ac6acc57d0b91355e1ee809c9aab000c0334d5387d213e20c3c0bb196d06160c28187154e06045544187830e060c55e4185957e2ba40c28aaa9aa32c240d48adc9a7b34f456781a715a1353e58181a703522bbc6688ad6997b026465e86b89a9b18b43158b3719122cd26a5c1d90ade08426a4c055199a083c2b78b349a8f02646838ccc9a8b1d643584d438d4e35063ac866a9a13014c04c8d09022134fe3bc86dc9a7b06a40d78ae89a772c942b78b549a7318b43158aed15ea15bc6448af2965b15945964c638baa18c463187509a6f34cc3274d358bea32ac699c63118c61dda698cb571a322da2697c045010934b63b386b89a0f341c3584d1987ca3462695c0470111340601e8084874f0f5c1d34a99879e0f4c5aa46639a02348435a865b0cc62a6437c8d1e9a0318bc316862b15da2c942c582fb1386294c1a081630ccb1bec04c86650d05196e35686b50cb6198c33386f91a01197e32f8d298cfa0262693c0990cf219f432d865f0cce1bd4680cd0100cd34963ac86f49a47074c1204d2183b2082a2c3c6230b0d347e17d8340874f18b431583a69a3b0bec22783449a3318b468c4d1b8046090268cc46309f9345e2db89309a2b32245ac4d138d1a042a688c0b31a09343e33c867d0cb6197c333868d1a1b018c000810a9a0b341404c4d0b8eb21a32684c68d1a0f1d6433e4d058cfe31fc0854d039a062be40db8ace9a0706bc0d98ae29a0300141a04cff80ea01dc5774cc38336330a67ec7650d1133ee0318099198f331c33346998e9a1a6266fccdf0d5933e60d7810a99ef06546744cf5805e04d40314cf38eca1ab2678c7670d292a861758aa09997196c38383f4998b1d943784cbd8ece19ea550cb13154233146784aa1999e2d0465e8299165e09440ec80551626332c6738077023a04cc09e8acd16de02e408d845916ea33045508cd9813233643404cf1999e2d0465e8299165e09440ec8b1319962a8402a8209038a1ab43b286a499df02741e08ced838a33ae04c8cdb998e1a92550cb1319ce028405280a915722a845b6803d19b532f65898ccb0bd6177c5738053024e0a9c65e810b0d12196c3528cc5038a029410f8aa0998b05fc6748cc515f933a6317862d02f1339e2f585df00b601741534ce58d1e1d343594ce38216018c670c68919bf1d943334cdd8ece1a1a66dc09d07f202221d3c3a7072d32f605580b3197933661048cd78cc61ad266ac77b0e8f1db43a34cd38d6a0264331868099a318bc3168cc8999f18bc315823c999718bc31681a70352332a666c1d90411332e5738afd199303040be4cc78eca19e2662c17f0302060c5668ab91987010c0424cc18c5a18ac1e883cd197f2d6c6448b6498af315c3124cbd996e2bf265cc6370bd2176465c4cbb8406321a65cc32f087132de317862d02f907b6300832909b210e20f5c1eb03da17ca65ac5fd093a189a659c1c10a1132c61f2809c995f045c1534cad82be062a655c6070c9d1b2e3b686ca995303ac653c60304ce0a3a652c615193d328e0f28028994314242fc84050e621c542144c758c02103424684db01da10ea366c63118ea1b3264fc65519391d563aa85d48d3f1a7c38ac7610e291c863bc8720993b17f4313471b8ef21c6a64dc7610d99326601180250a7931ae2f385db18d51bbe26c85b1066a0ed218ec31d00261bbc3b28658992f16bc2678389076932562838c938ebe1d843984c918bfe155431f8438991f0b4c646c1e30475322e231845f019511b6184846c99130f7c184839a990f180c1464c8593c6320e4f5858313c90b4e31782d28dcb1d943724c818dee31fe3a6868e98fb09a41464c7b813600a263cc5f70a9a31de318873b18eb1d843b741e583ca079c2f94bf987d202725f6cbfd17da11245fc4c73828231c605c80fe98df13541df446d87be0e4a233c46d0bc6119a1d2c3030749143e28783db09f10e961d28c6d87ae0e4a635c4dd0c8131a61bb8c67895e3196318872118c71de43b44c6183d208e262fc75d0e731db439c4c5d84921b0e31886c30e9e1dc262dc4eb096e0f3c32544b586ee12d262cc3fd0139315e3ad8c558ef21dda629c0c902ed31466288a0908ea28ba628c47908fe27da627c411082600a2626c4e1081212ba312c5f50c49) (q (ReplayFast.packedGroup 6 0x2c6e0d38db683a72ac45b082fb0786014431581d3068219662af85c283a72d841e180a700ea014437a86f70eb21d3433e868f0132094459582eb05322c3c6b78d9282c318bc5b480a700ea01443158a9704822cac0e981e3163600c403386670eca196400981611b512ade55883c3014e01d402881b119a62cf412980990cf21d9438383f5073a0e7c1d08b511a562ada669c0510c5618bc54b82411656078c12b8cd31635332e04c8ccb0cf12ac63158d9b0c5617146bb8ab11aaa12ac0d980750c6e177c319862f0bd20f9c1f18b55168a36ac2378d93089e138c4d082eb0a313556255862b0b8a18ac31783e31b452ac66da862b1b5a36741298daf095606cc6bb807500a2364c5ae80b3014e0f1c04c86790cf61d943b386670e0e1a5435c816716ba029c6aa8ab1045d367625581b300ea18b43158da71b3a0f8c010839a9b5f18ac6cd805b1aee36741298d99095606cc03a80510c562d7405383c7013219e433e87650eb21c1c37a86b11b5e17242af8db916aa341c6908b249b730f1c053805107ee13841a14daf80ea12ac5ae80a7036601441e380990cfa1d6437a867b0ece1ae434a86790eca1c1c333805b07ce2d546aa822f1562059c055800f00020cfc0328443023a046a6aac0511aa92ac60bf86370c6a2ac4042808b008e0ed2558cb5d078e2ac403e84e307e5367625581b300ea369c6d08d9d1a99369e5ae83c7162d35de0af81651b4e35dc5718daf16962a4c6dbc2eb161d36d61ee8d5e9b67008404e4d778c5636b46bb84ab1b4e05940af8d93168a2a4c6cfc2eb161135de255862d0c5618bc15e8d9f003e008404d82411aed369e0b1862b00b6369c6d78b4b05322cac6cd8db180a22da40538da91b322d826d4cb6900ea0f0c6678da9167936be315862f057a08f459e4da78c56366c02d8d9f0956058c03a8da71b3236ae5ae83c71b55369e2558da69b5b0f8c2e24dab80a22d145ae80a705322c946d4c2511a8d369e02d8d991b4b18ac3178da3847a2cda6cfc62b0c5e0af46cf823d1b1d3686317862b0482009c31683e30735367e15e81631aae36761e884ab00ea366458bc0510c5618bc59b8b5d152e029c58b4d9b87ba17126acc3dd0bce177c3158a971ab136661f1809c962f090459281e304ae2c5c669c0990062334a6bcca971af1365e55b83a716d1365655c83a716d935ae5a58b47155e12ac6b54d81967a2ab459c84ab074e2cda671c64919c535e66bc8b308d071a0c04c4a8b857a162c25584ad046608d4545864505be36026c9cae309562b726c8cb5b0c922d626c6ccdb1b1932fe316862b197d363e6a684ab167936365988255169d35e66bc8b409b170e741cb4d89808e02120c0cb0303022b0a6c3c12100c93616090810c84c701441314d8380a200ac0334d8183c2077c6314d7f8072357457e4d7d8b160dfa6bdc64916c935e63248b3c99b7094c66d4263813219e43b2866700a2098a6bbc39b166d35d616f8c629a0f18ac6834d7384a60af4007801102d60de411a4d2780a2349a6b8c44f1a11344e09280b30eb2344a549c125152535be0928aba95332a645ad83cb16c935b633c80989ad70e9c5a24d6980a201aa6b3cd6704b2096c5904d67965e095c5a74d159a2a2d82669c6790eca199c03346438896318a17ec2b7057e190c17e42ff8b1626ca105ccd304150bf617e82ff18c5358e39586b504151d4e3b687530ba935860958aba9abf18ac2e24d23888613fc27b4b1d96822b4c58e4d0d80a20192685c503089e2682683c5750b91338e2c58b6099b7096c5a04cc78a060fda337c0510cde1cac35a8209001a000c671466f80a219bc3488d0c99830f546604b159a0e083a57fcb0315a62bfa586c09919b6071a569c1e315a51a6e0d880750d351bee37586fa8d370b9c0b386e90e561a6a570c67b01312b4e315862f047d1d7e6a181c4825304a43af4abd8bce177c3158246957702cc0854aa9881213842584a978c5618bc5474a9599a2061c0a746df8eda1b7a549c051014a06a40e2810b1523342c35341318c5a18bc0bc8637196e02ec0d2807b19a2357c55d813115a11afe22184f715f119de35f872b0ced2a3e0f48240950306ec179498b8c621d743b6876a913b331c032412982522b4409d8a8e825304b40948a928ebf2b84586812515351c8e3bd87138eda1c8a386c7610ebd1a0634080988dbb2bc46688ad88db71c7c39a877e8d931db4389466980aa18ac3178ccd0412348c5774039807219a2360c217054519a63158934848f15e42be811f87ce171201cc62b0c5e271c2f585df00721b743bc86c10d92047c673866919a20a9c316862f02f205fc0c38cd10c6e17642f386350c560bac10d821f034a155c03d8d61048e07dc539424784be17ec16b8ad3048e0a2457f8a9500a606a403b822702460294677466980721b743bc876905ae19a2343c60f09ca193a334ca810c61047e08f803d15e100e601c811f85c2047c01e8184858b02ec0be41858c5618bc11e8aee823f0b8408f818484c700cc0334185830a17ac2ef81bf84360a8a0c2c5d90bd6179c2ef86330c6a18ac575824315520a3415182170c522bec2ab8185130a262c2c18992830b18cc179828519862af208fc2e1007b33442f585df054900e616b82c3058a098c12f82270cd200e46b08a91023e00f455482430442) (ReplayFast.packedGroup 6 0x191409d83a7072e2c2c1d6850d06d5191602e809c83c305841f081e0895b18b4559850f155504ee19e862d0bce177c315862f1ab6160409d850f16122c4c580858b16a104ee5ae8b6d0b1604ea22bc62d0466143c6678b028467333c59c41e18252029c049816100a20f6c55b8b5d05f6333c59c81e10ece1bcc6ca834083c31a5435c86ff03c104ee19e85e70bbe18ac3178d03164d04a60b0812907c204b6316862b1aa904a63e081b102c201443168233078213f427c844309fe04ec0948b551a32115c56e8b5f016604b408686890eca1a942568d0716ca0f245ae850f038e2c22256cadd04a619bc592412982c208cc09d862d078213e427f84fd036201841e783c31abe2a642568b6d1a32115c344850f0eca2c4c09486a5038d0df62f385df0c561724658857c827718b41e084f909fe06c402883cb078a2d74287850b16122d7c09d806b1a86071a119c7c104a606c40b0807500a218b404c867b0cfa1d9c3ac86950d721bfc346823306fa07845aa8d1907ca2b7427e80b30886115c086812d16bd0df611987c104a601d40d88051013219f43ac868d02c20df46af84ad8c5a0df427e844300a22d6c2568457016604340968b6e895b2d6c68c8ae686fb0f941f48b5a84671f0412980750362014404c867b0ece1a5435c86ff162e078403a81b100a2026433e87590dea19e43b286670466074c2b28b6284670144002806683c30af412981b100ea12b46b9858b06fa08d4119839d001a075c0f081df0c8a059c0bf82df00fa318c53f8a83165f01140464b178f82094c03a81b100a2026433c87650e0e05843168b1716ca0fa46da84f916ba2c6e27f83f6962f1f0412980750362014404c867d0eb21bd433d87670d721a5433c87650e0e199c0b0862d1ae62c5c1f9833f073a0e842218d8309fa0fa40448ab8962f01443168b2f156f0f6c1f48b6c87e70144316833f1a460fca3e0c1b102c201d4316862b0c5e1f041f0839b004e2adc120862d0c560f8427c839706ea35341e283ff16712ade31683e10c560e6c013862f048218b41f0862b07360bd41ba80511a9a2d0437a87590cfa026455b8cda8f8305843e08b171532017c6584b179636096c0d8816100ea014431680990cfa1d6437a868d162e2a5c59b8b3f166a34641f28ad709fa02cc2218457021a04b459d4b3f85f62cfc5a0c0510c5a2cba59fca9707b62ce45588565167d2c5e58d8161199e2c5a597c4fd08860cfa58bc25b00ea06c402880990cfa1d6437a862d166e2c7c58e8b351a320f9458b8ad6963b014431682fb0ade0d14558844316720f6c27e4b1b82c21f0468f4b1789fa02cc2218d08951719f43ac86b116822a5c59782e11ace014458e81d50411269e19e8b371ab22c5a3e0c3e91abd0586316862b02c2269c3e08c8916b22a2c6a48d4716962c6c6b5cb7504aa0f4c03a8051013219f43ac868d1ad62cac17582991b032c3c6b78ae29ad709541e9807500a207642b7820a9a8f352403a81b11a8d352604f80a71b2d351e315862d19122dd45ac83d304aa014404c86790eca19f43ac86f50e0e35dc5b48d4703a615945b84d478c5a18ac17a8399073a0fd2545c9a7199e2cf23e0c161134e2dd42f385df0c5618bc5b08a8b014a029c5878b6905d62d2c6678b3d0b160af43e0809d07b22d642bb8b710aca270a681c58116a315bc4e14a8b82c2269c5ba8b61079e01d40ad805115162d2c6678b3d04aa2d4459582eb05322c3c09c8d031a22364a5a8c161134e2dd46678b3d04aa01d402882eb161e069c6a34a8b82c2269c5ba83cf00ea01440d8825b013219ec3b386950d722d4454b8b3d0b160af45458235001a059a5a8c161134e2dd41e780750362014412d80990cf61d9c35c8b2b199e2cf42c582bd03b208d24d3c16116a2269c6c08d6b02c2330403a81b3134e2d446c78d81169e095402880990cfa1d6434686f50cf21d9438386a51aee35245a38d9f0532368e09c8abb15bd36562b28b6a9b1f2d446c78d951ad7029404f80a71ad6367e6bb82eb161536560b08cc100ea06cc4d38d8f169e095402880990cfa1d6435886f50cf21d9438386a50c5618b45a88c891aee36546a4c62b0c5a32242718d4916860bac5838d9d8272071a6cacd9516ad2c8659082eb160204e40e24d778c5a18ac6bb4d9584aa01446a58b269b1f05845a889a71b0306cc03a86491b02027c0538d949b03094c6608051013219e433e87650eb21c1c37a862b0c5a32245ad8cc11a922db46bbc3d71aab36cc1cd4d4980a218b431584e909c60cfc1f982f5073a0e624d3c62b0c5a2d446448161198206cc03a85df0c5e17a46aa8b4f1a922a5c6c78b311aee0a641758ad708de2c0c059844f152634240af85bb134d35266678d48969f2a845a74d498c5618b45a88c8902c233040d9807500a22d0458f82591aee197e32f86b104b235226bbc09f014e333c6c04d5582c2192468fc62b0c5e08f45a04cd3814a367a5a8c16109562d946678b3704aa33040d9807500a22d4404c80a516120bac68f4b5182c212ac5b28ccf166e09540d980510cfa1d6434686b11af62d145a88cd31649347e3248b4499a70a641758d931ade2c225a8c051199905860b08ab787c6357a0b0cdb502c2357a558c3c300a2347a0e9c051068105865588b6116d20f9c5ac82fb156e2d2c0b08b3d03a6))) (q (q (ReplayFast.packedGroup 6 0x2d4c0bf80ab000202bc1818065159a0e6408e804b065203fa32fc649151500ae0b28a97025201d4028862d0c5618bc1f483e307ce04ec0158b43150e2cd45ac8b5503a70af412989b301321634323867b0ece1a5435c816902d6003405b80b51aea08ba09dc1b103662d2a015c3e902ca2a5c03a80510276026432f807500a204ec04c83e307d2059454b805d0252074c4d3802b04a62d1417d89c30eca1bc434986fd067e0dfc221844f088a08b456c8b4902d60524055811a93870144333870700d6019c1fb811d026a00b427f8ac5155e066c0e8402b82ca2a5c03a8051027602641f183ed0c562cc46d3802b0b85074e1f686370c6606ec281851903a500ae54b80510abe2ac437887650cce01ac0338139025604fc09a802b005a00cc4d38ad716762b0c5568b33033610dc639413b8c560f8c32c813a934f2c141298b028cbf2d2c1298b3c83a718b4315862f135a291411682e3166104ee33e87590dea19ec3b386951562074c09d8b4482cb17ac2ef8161054e0594256c4ad134e2a8466083d3079e34c46bb8a991a322d82256c3c107da0f14256868e82cb05940b082eb15aa197c0d38ab907b62c2a32fcad502c2270c55080750cbe2bfc59383d9164519ce0288ae68cbf2b540b089c3154218bc3158ac1164e35dc59282fb0ce6095432f4ac1938605845608aa095ab058467382eb15aa2c440d38ab919622c1a588cad507da05844e18aa10bbe17ac15382eb025201d402886370c5a18cc3158b1116462c0468c81390a322cac2818a45038e16ec6754b1180ea2bfe0288259013219e433e87650eb2199c3588ae515cf04e4031800304112b961758051041233340ea8afe95ab05844e18aa105d6014456a8095034e2c042b7865b041d2b562ef89c30bce0cf42c0816115420bac0948ac115aa0f8459282fb0ce60954287467382c2270c550812900ea014404c867b0ece1bfc3394ad596020fb431b862d0c6618ac28c8b2b0a0629142db8a42958301d402882590ade2b024e1c1610c5e0bac03a80510c560fa41ee83e71572270c5938b570f822b04128823d16712b0658a80989387058417583e915720f7431986370a320f9c31781290c5a18ac4e18b59160e140c4d68a45047a24541158b34957306cc0d38b0e93870f740b082eb0c6618dc1f485190bbe17ac153812900a218b44e18b2b1602140c09c885f038e045c3538a1d0eb211143358b2900ca05140178ac093870f741f48ce7138636c2555c2511999270e0b083e300ea270c1288ab91b4a2aac5584ab98c561962555c2eb0de21d943528ccf15072c0c53fc5031b39270e02880990cf219f43b287590e0e1bd435889c303a6004410849c385d615ac6638b1085fb0bf44d947d98c5a179c2ef833d0ade16043ec809c934f0f046af47c18ad62daa384c7670dfd1bce02f809c8d1f18b431583c70786345233ac2bd02d6000403343a180a2026433c87650cce019c001820a86f735f433140478cf61d9c35c8695036201d465f8a8b1ae619ec3b386ff0d2a06c41e0812900ea32fc545837b057a0e741cf83a102d22d4c55c817f008e021a339cd7d0a1d198e6678b308cbf08f458f450f999e2c7a1f9c3f30ad62cac2278ad487e72dc42278ae482c317ac2ef82a2827706c40948075001e0bec0b582bd134d04a60b081290276029405383f305d62c2c1ed81648a17123c23544ad8c5a13e427e86370bd6177c31982eb0a3a116415343f38c5a2d1c2878b04874f056c0d38d3d05322c12155ca970c5a13e427e85df0bd22ce4598850b053211aa0b1c3c50c5617242af8162830318b428782eb168d04ee09d816599ce02720b1c3430de21d9438383f6827704a40b083e502762d0c1f48b4f078201d402882eb160e069c09c8163152e0a6459a816515b5058e0b083e5027604a45a182eb160e069c1f48b4f078201d40288b2304b2333c32f413b825205841ed813b168e0fa45a783c100ea01441758b0b034e04e40b18a9705322ce456f816584aa34420b1c13b02c20f6c0948b4705d62c2c0d383e9169e0f0403a8051164e09642b78ccf0416076459c413b825205841f48b4f027609541f083c100ea056c028818102c62d1417582991a7a2b740958d1082c7058c094816107d22d3c09d862b0c5e162c4e34163830205841f0812902be05940b18b4505d60a645848a9315b9058e1e08075025205841f48b4f027609540288163013219f43ac86f50cf21d94383862d05f60cfc2218b1b09ed0606094816107d22d3c09d825507c20f941e0807502b6014403085e70bbe16040c082ab1a76198a155c16107d2177c1f285e70b0204a45a7862b0c5e162c4e1856f16590606094816107d22d3c09d8255078201d4028816302be026433c867d0eca1d6435286b11a962c8209dc16107c20f04094805102762a5c59b8b3105f60bac14c8b031a9e2b5c09580b31526042c0bf818303021a243478aad00861d943a680870e0e1bdc1ce83f2827704a40b083e9169e0f841e0807500a236946678b31163e0bac12c8b1d1a9e1992040c02d05f60e8404086750ce61d643b386f50e120fca094c1610c5a17ac2ef82e102520294053813b03c219141d3850f160e346415543a785c2137c2f585df1a620aaa0f0c3db07ca2d5a09dc1610252029404f80a7095a115c15e80610c5a18ac19e81e109f2) (ReplayFast.packedGroup 6 0x1962278065067e0606662866682bb00ac316862b0c5e2bc40ae8b3082cb18ac2e281d300560f8c1f483e702ca05a40b0814d04ae06020e9c0a70465060603c83c10056014404c867d0eb21bd40948af7016e1f046688d1d15bd05a6015862d0c5618bc579815d16690596015862d0c5618bc576815d163d0586015862d0c5618bc57a8b3702bb346c0be4129805600e41bb8128829b06d40dc8ae319a22be2094c07900a2332a05ac05100f21994558402b816a00ac05380a50126023c048812900ea01441758d9f16162c246678ce7013a2c0c1ec83dd160e2a8434487010eb21a343588ae516020a646b08ad0816b0574094802b014e053405a862d0bce177c315816100ba35dc0b28b4f013a2d141ec81d30b162d342bb856514a50596094802b014e053405a81611aee0574316862b0c5e0af44d9864507b6338c094802b014e053405a81610c5e18b432283d90bb2179c2ef86330c6a086c2ab8b770aee18a44d789b10b0626da0b1c3d90139057601580a7029a029422b86631af200ac28780a5014e115c0a68d1f025205743ec86f31b210576094802b014e053405a85e70bbe0f642c0815c816b18b4315862f168e2db411982bd0c9226cc5b4858b16ba0f8405a414d9b6a00ac05380a50252176431685eb0bbe18cc3178b47161608cc15e816104362c64146862916d624fc4db8285055a188c5658835029a2d9a0aec62d0c5629642db8a548057059402e802b02770f0404e412d815e0f0419e83cb016a35dc6af8a98816b04b45ae40af87820f141e483c3197e341c0968b548057059401580af03620e9c1758181027502be0158165152e017405780b505d60a6404e807500a205740b48255013219f43ac868d02c60f64353416380a2368c58540b5815e00ac0b28a9700ba04a404e81e1016a05a40e9864902c5074e5a383d9168505a605a8b6d07b22d6a0aecb3907b22cd205ac3dd07ce2d5a057c02b02ca2a5c09480750c5a0cf405782e1053202d46af8aa103a602cc0ae837b09fa0aac22182551a1102d6057816505320bac0158a97025201d402880b51542074c0ae837b07b60f8459c8b5d04aa05a20aec33d0bbe17a426f846f02b9074e0578165053200ac54b812900ea014456f8ad71aee095456e816981321a24384867a82bb01d4316862b0166113c51185bb1a1102d619e80750c6e18b42ef86330c5617a41f483dd016e14642378b3915be0574059844f144608b468440af82ca19140158165152e01d402880b5016e363404c80af168e0f6c5a540af8cf61d9c37f802b016e059454b812900ea1bf405783db07c22adc3448b5c816f0fa41ee8b68816b00ac0b28a97025201d402881d31b1a026433d87670dfe02d45988b47169e35dc3448b44816b01d402880990cf61d9c35c8695005604a4316862b0c5e197c15e89b304c605ac0b486490c8e2d4c00680b7016a2a345b683a5045e35ec16f858d18c5074e03a862d0c5618bc1f183dd16ba2d1c54481d31671058e316862b0c5e2d6459e8b7519120af417f8b60815f04a403a8b75167a351c3448b60808f014431684fd09f2110c27f8162805705943228165152e01d4028802b05c20bac1d38299008e0bf4550866b015e095404c867d0eb21a3433a83e50d4f2b6c6b78b068ceb01446c0466b80ea014433a8255013219e433e87650eb21a943468d610cd519d60288a8316062b5c68986a685fb01441f483e716b22b6c583812b0a062aec040ca91038d011e015816505320b8417583a7152e04a403a80510c5a0204550804706f60f8417e8255013219e433d867d0eca1d9c3ac86a50dfe1bd43468675088613dc27f868916122b7409281c68d130bec6be4675867e003c17d811115b90bf60b2829905c20bac1d38a9700a22c0c17e8ad686f735ac59e4047867a04a403a80510bbe17a426f804708de095404c86790cfa1d943ac86a50dea0dec227866b94fe2b421bdc62d0c561bc2040c02b02ca0a6417082eb074e01441f48081161e2b8c17ec12515761a243b2866700d502062f4802b02ca0a642ef833d07d211bc1f682eb0c6618dc28c82e1074e2a5c094807500a218b43158047010202640ae822d148a1394511415d8c5a18bc4d684e5133d02061f1802b02ca0a6417082eb074e014433e87590d1a02045848add024a02cc227810c810319f43ac86f50c56196455840478bd2177c19e846f07da18cc31b85190c5a2c0c56b8503089e2872015c081005606c409d83e5168500ae0408165152e00ac6c6812900ea0144316862b0c5e026433d87670dfe011c5428b3116862d3c64483e5168a2d2c2c582fd06f5011e0b28a970056363403a805101320204094862d0c5e011c32480af057a26d2057cb3d07ca2cd2040c02b02ca2a5c094807500a218b4315862f015e06c41d3813b16622d3c1f08b4505f6162c1bd89b30e0205743ac8081118a19ac557819b19ea2b12057c165152e00ac6c6812900ea014404c80af0cf61d9c37f867516962d3c1f08b4505f60dea33ac165152e00ac6c6807500a2026433d87670d2a19e43b28667015e04a433a86fd952e2cf41f0867d0eb21bd454b8a8b167e2cda057c02b00ea02bc5a78d270aca2d32378ca230b6e0d0a057c07500a2026433d87670d2a19e43b2866707da0cf426f83eb025218b4315865f057a098c0b4816b0c92)) (q (ReplayFast.packedGroup 6 0x1692167c62f059d10e6300843a87e718b426143a78c5616a21bec62d09890dee31684c686f318b4260411b80b6046a1abc5ff0aa90bfe2ff855c85fb17fc2ac42f58bfe156a168c60108810b36300843c8557180421c42938c0210fa147c62b0b4d0a3631585aa84c718ac2d142338c060a3a117c603052508b62fe8628845318bc16842118c5e0b320f0c62d0991074e3018c7c805700ac54e418780562a6a0c2c02b153d018e3af806282d314e401441658926184c313416180be0d5a0aec72b0dd10536272890882631bac381412d8eca1a4a094c0250675043e011817c807318ac01c40b7997a08d205ac0550421026633f809880d7128c28e406587b60272030c05f008f0f9c04e403d80b6027201ccabd0b8500ae01e804700c20a6401582eb1a7a01941f08128805700e401e806105322a5c1758129005601941f48aa0807300f40308299008e0bac69e402b808e00ac01c8d4f0b163542032c62d0c5e05f40558ce902fe33440238065152606dc587406595a206b45714061808e023c01e802b0bd6177c175806b054e334457481ad15f2346403283e91ab5011e01e8061021e02d43178299152e18b4175812d19d205f4023812902fe02ac1f180b704aa2a82096c061007a043c05a8d7705d60a6454b862b0c5a3224015803900a22bcc67f8aef159e04b4095813101320954116816115f904c60288d0e821f00f405280a71b3d02d6030806b807a00ac02885eb0bbe0bac1538cd115da2ba409c806b0cce1d94356866904a209645778da115f9018601e802b007218b431780b5152e0a64030823319a60574674817d02fe02ac1758db5016e162c5504061807a02d414c8a97021e18b4317814d02fa02ac674817f007a00ac01c806105d604c454a80b7045a08a4404414d807a00ac01c862b029a2bbc11682eb1b6a05862e28af715d22b3c31b85df0c6618bc2f483e907ce2be423785191a162bca087c0b5021e011e316862f02fa02ac674817f007a061c14c8a9700ba01441758129026202dc1e0807719de026455f802f008d043e01e80b505322a5c0158af5029a33fc567812b007a00ac028862d05d636d45748af70786026433c867d0eca1d64352868d038e043c27f85030d7d02d62f585df016a05840aec0a5007a00ac34240b58bd6177c05a815d02c33344153415d80562bb41288184816b00f401580510bd6177c17582a719a22bd45768ae900f202d42568098816b19e433e87650eb2199c3588672808f014444e403d805600e4028862d0c5618bc023803d15e21b745a7817d1aca009405d8ac5024202d403b82550b162d141cd83c107ae0f841198b4b036e33ea05ac15d007b00f4322803d005618b4315862f016a0584644839b15e600940be4161808e00f40948064816b011c6b3803d00560144316862b0c5e02d427e844302c20dd41cd8027004a0bd465b8afd15da34e41e983450df21cac35a8241005601446908aee82c300f431680b509fa110c27c833d008e359c2ef85e902c233442854161867a2a64015805115fa2bb457a814d0ade0bec569834515d61be40ea8d62816b011c01e80b5025318b43178128829b00ac6bf40b795ae2a4c5814065805600e457e8ccf1ab900f6023803d00562bf401c8ccf1aba0f8403240b580562bf4032c64915f1011e015862d0c5e36d4119804715e205f400e809d00561b74578862d0c5e05f405d8ac50242359402883c107c60fa41f38b4516962d0c17d8064808f18ac2e280471b6a08cc015862d0bbe18bc2f483c107c60fa41f3814d02c202d457b80b716ba33440be807915be11bc055844f133e0b8c684416180560fa40a683e7078236d4119805102d201dc12980990cf21d94333822e816b00ac1f4814d07c60f046da82330c5a18bc05a816115ea2d8403b825302c902d601e81d3152e00ac1f4814d078236d4119862b15de094c32c80b483a700ac1f4814d07c60f046da82330c5a18bc0e98b2502c22bd45b0825700ee05920e9c02b07d205341e0862d0c5618bc0e98cd102fa008c12081e104a6095c58f41e185f601e46da823300a202d404c867d0eb21bd41f9833e83a700ac1f4814d078236d41198aed04ae02d42b58afa808f36d4119802b0c5a18bc0238af102fa007404e802b0dba2bc4316862f02fa02ec56281211aca00e402883c107c60fa41f38b45169607845a140479b6a08cc015862d0c5e074c0238af7025305f4057c01d0139011e6da823303a61914315862d1b6a08cc0e98d5b1912017c02385c90abe02bc1298077005601441be814d0d1e026433c87650e0e04a41d08b24825336d4119802b00720ddc1fa40478c5636d411981d30b92157c057825300ee00ac028862d078a011c0a68099025219e433e87650eb21c1c37a8db907ea362c5b042338056029404f80a716162acc67b8af683a700ac1f4814d07ce0f8c1e080af04a601dc6da80510c5a18bc04c86790cfa1d943ac86670d1a08bc0e98af7016e33440be8adf015602ec2278d85159508be01580510c5a18bc5798cd102fa2b6c05d8ac7005e361a0e9c02b00a218b4317812915ea2d84668817d15ba02ac05d844f1b0a2b220b2ccd102fa2b740558d70815f36d40e98165152e2ce4057864500562bbc6688ad70c5a18bc0be80bb15860484017803900a20f8c1f483e702c22cf40b481e186f2) (ReplayFast.packedGroup 6 0x1e043c480d90f051e7e591879d01ae1e7a591c0d501a61eaa320c62f0c812c863048624963f103458ec61b0be51a761b7869d06e52c6e29185469633135c28c4aa18c56170c5504b178a92173c2144b158c0e1892211c5cf0846152a1d1c2df07452c4e31f8b118342067c02180888b5314ac1ab43a380fa13242d483a2961f186c2324b0b89c612ba584c323066600a2094c01702512c1e3088ab8960b0b7c2874b038e36114a580c1cf05e52bfe29085f718c52bf6602813917192ae632a822c935b2ae42844491892226b257dc3190a8d2be62ea842695ef10a4262c5d509892bd626e83ba95e716d41464af1893e10e2367c5a70d9d2bbe26984870edd2bb62ab8631031d2bae291854895d31204573c40708511b86202847708510b1e11582c70b2216ac3704ae58992169c2a34ae38b56164237ec3cb0df92b7e11587298e52164256ecd330c990b0616b82c095b7138c2584ad9882a0dea56bc1c905e52b56203873d8e7a131a569c9af084d1c1e2fa8706892f184c24b8c9e95a3172c2e78450959f16dc287877b15890b0611582c083df07bc0f885f2959b17cc0f882d29597313423c84e115931c4c3978508958f143427d4a87872a0e6c2678a86958b18343264ac383c608e2560c7770eb52afe1a480288e9b10543a64abd8a46152a391c72309611bc61e286f106852aee0248102957318a42aa4ab7809a00a2559c535155f18642f94aad87a615941a04aab8b220b841128210953f0ba41378210953b13945468a9915030b8454049b1839e134c4d84a9b80ca147254cc47319412a5e2908548952b10142398428951b10145464a918a1218a43bf4a8d88e61a1c21487150ef903ae0758232951703cc1194a8989a60aaa543c41507e5041e05d81748203041c00b8100950b0cac1ab4a838cca1cba53fc357062a109a50ec40f03d9270e20782aa9367195432049b18a3a019428b47498a8e19a43a449af8baa15524d6c6131939269e2718508933f133420784389317073c32b851c918b13641948292913b1b2439c85470b9e109a41ac40f05251f6613482328f8316d432547798c3611ba3bac61b05491dce1978771881a0b323b7c40d08711db624c82aa8ed70cd417a47698c36045c15247678cae180c32047658a5a098a3b0c657039a0bca3afc6e901391d66267838906f11d5e268874c8eab086c15347518c36045c24a84688e9f1cbc283474d82e20fca3a5c0bb02ed1d1627184b28e8701c41b947418e4a1cf638a84288e7718c42ab4735862a151a399c0f705251cae298852f00511ca62d2850a8e3f103c1bc471d8bae190238bc0ed087112de20484b68e1f126428947098a16097c69f82c68e0f262c312470584be0b1a381c6570c811c0602a86f91a4a335c69480090169197e03c83cf0cbd1bfe267837a8dfb0bec37ac3410de3060403343cd80a6113c1e68c8102211bb6340815d05cd1bae26b81a48dd313d420a83788dc703040ba451b8946145628d863d0a291b7620a84cb09de0de236cc0bb032605d236bc17502f203241bc430d80ea015412b81b119b105a629d816886170c3418585f28da30ec435f40b780ee094c15e80b68d53069c35446cd84ce321a363c3e502c11b1636682888d7f0bc432046618b5e0e9a176c52d06ad018e04f802d00c508c604f802d1a1907ee176864083af075c118866103f507e6244840d03d900d601a81f88d77016c6ab41f9848607e2354c02d030612b2160c6a905811ae600883408d6b0fa42e346b3853a0a542f946b18a6615f2356c44119ca083a355c3db09f51a5634a845680ff090c03f46a99a7e142a353c44f02211a8e07181fd00511a86180816083cb0794103469d87b2058234ac6b30ab60aba349c5af0c811a3e01180c30466081a346c32b0b6231ac1ab46778bb2131203fc03703ae01fc33b82308d1304d4686468599c23432183c307060a17ca33fcd0d19c21102177c2ef0c8107e60eb8285046207e4330c6610d7519f62aa86290a0d19ee08d82a98c360a8a150c2a10bca0aa233ccd4100cd082e02a820a8cb7015c32d43cd879a347233ac05f02c5019e028806680d30144034454b8bee152a0b3c07502cd082602a8208846301dc118416b80ea05aa1a0c057068101fe039807e867f015c19f434580ae0d121a1c0570685083602a820c841f0154107411180a60442086c0530219042e029810a851317ec144442d8bf210b2215c5f9085510a62fc8428846b01dc11a437f80f20dfa213c5f9084d15362fb854c8a8f17dc2a345498bee15220b2c5fd02c919ce3b087548cd71d8438e46698ec21cea287c76d0a1d19963b6869c8cc71d6436b46618eb21aaa32fc7651ad9197637686e28cb31bb436846478dda1b12318c6ed0d4518a639a87328c4f1cd439445d98e6a1c7a2eac7350e2d172639a86a08b571d3c3a545a98e9e1c122d3c74f0e79130e3bc84c28b4b1de43a245a38dd61d0a2c6c6eb0e1d1576395874084cb1d34132455b8e9a1b622acc74d0d5113063b384c08aaf1dd431845558ee618c2287c76b0c61142e3b4863089931dc431844c78ede18c2262c7570ba9130e3a885d484cb1b1c13240138cc2004a260c65d002512b6052806380a2018a249c2bd0362094c173445780aa2aaa220c0b300a633e221fc611196910f62ff85568523180c148443b8c56)))) (q (q (ReplayFast.packedGroup 6 0x2faa70ac1f718f1384e30c8da09c2313946594e0f85d20bca706c1c11359382e33587249c130c0c19483989c0f056c6ca4e0583fe313a6dbc5e30be22a7c1748db69c07009c11d8a9e9c03064c0bb4dff89c634da6fec2db111537a63178de8943f138c50f4dfb993617441444df985b6223a6fbcd8f042137d630c85370be537ce27484e314611d26291858f0b061d226f8c197052537be11d82d29bdb0b7416d88889bd7317c3124de18ba637826f4c26f163d08a617082289bcf131c6f0cc9b0cd20a246f0854a9bcb0c541494de38a6207fc21e4de1862a03341494ddf8b1e29a26eec61917d5376e266840f009a376602482929a47348c6554dd78b6e163c66a8ac499ff33fc11d4c95992a2c5257cc58f19aa372239fcaf90e7d37562038dd3880a289a6e8c1f711f133fe2988cfe8a8315046314dcf819a0a2228ac1bb0a2937363bf8dc89b97155463185d504fe10a26e4c5b70c1a192a6e3c40715a537161748d91842e36426ddc2db1b75370e13f8c628847131c334827f0846318a6e0c07106e136fe013823a9b7b01f40c84dbb83ee35b26c0cd810e7d36e61378a9f05d218546dbcb8d054536d6272864a9b672e3454f4db18702334411d8daf803e02726d5c5ef191d36a61378da78c320a9a6d2c4050e79368e20a8b0e95a717e45694da1953e0ba46c74d399a720a226cfc615045936762db898e9b2f185c1a884649b1f2e3465e4cd189a2334266fc4c90b56163a514c47508fe28a22c7c5290b6e163a66dcd8f19b6337c0b881a1034607240814d9584de0ba41674d9385d2364630c8cbc849b01f41264d8f804608ea6c1cd83051136362c18b209b170f5c2894d87842e15f26c2c3d70a31360e2e9842a9b0317542164d7f8b0633ba6bec3110a7935ee58483569af30f5c1ca49af935e10b26bbc62f04de2aca6bac4e5135935ce18483df072935c623a88ba9adf11d45164d6d8a4635ae63b85489647148c5914d6781ca00a26b2c4e9095d358e30784e91a6d35861cd83d7077d21c61568870992714246498624943f139450f4d5f89b20cdc3994d5d817603f26adc5f50bee26226acc5f50bf61eea3a7c7130e9d35560be81a29aa3105c0144d4f885a109c14284229a9b045c2334d4b8efe192a698cd310e4935262f685e108c9351e19585a89a870c541ab4d3d854a34ee06081769a73174c2144d318e2a0a0c21447419a26101c23f87409a470b84690c15b059d347e27284529a3b16dc5094d1b89c613944f64d1989c6295268ac5b71319344e2038b0a9a2310642f94d0f89d228aa685c0b9054d341e20c81190ef1340e53684e314b526ce390872c8e0b0b5438245fd8bfa26ca67fc1e305e933ee2ea8763162933e62fa85f912c133de2b58ba899eb0b5416e88a699df143c3ae8b1499db227c16c894499d71d74312484788f2211a384c2d50e112bb62fc82dd01b22bb2671c47f08e625ba670c47f090220ca162c4d705891a8e10086a2816f06c405b468f81721a3a3a8c4150ea10b1e16b82c68de3029c37843cd836e0f32656c2d919592cb60d98b2c963f180458f4cd389a61db2663c4d119a532fe2668cbe96e32bbc5b8474d89a21d323b2c2d5198d194e2d687648923194c2484cdf99b60222022c045040d336e00c823a99b315bc32d4cd382e20df2668c17107e633362f882d2998f01d403b87049983073458c4cbf82e23012126c6c3049932f613782a28dc3035c3704cb789120aaa233c49508cd1bd637a820c996b17bc2be46898a5a16b421e402f825602b4017868902160254047820f19be3432344c02f0d2231fc66b866d041e02443444cb18be20a9a650c269059d196e37a865a964f07645934c9d8092041263ec319157931ce16e82df11c931ae269843896fb04dc5be4c5781b22a32282c50507ed08260ea82570411301620783f297d717cc1838be18a6e00a25d4c60718ae192a5c7c47f0e0d2e360f4823a97130f8425f84f88fa32e240958bea8f8f11dc23d847d14151f163e887c708f21f123e8c47f08ea1f423c8c79108fe2dfe3cf879a966f15bc59b4b7789b20a4a5bac407084d2dc602d805f08ce026c4cf84f896df06dc227810c96db166411d4b6b86ae17b41494b6983b2082a59ec01d002a180c300810283bb05c459e41db83ba076c2614b678a5610f22bfc5210a8d15ee2bf85e10af52d960168cfa96c7181c3254b618712098a5afc1f70a991bd600880030de92d3e02d8059169d2d7602f805b00b22ea40958c1096b710142134b558136017c02d84fb16aa13e25acc05f00b610342354b5780be016c02c8bab173611245d44b55882a11aa5a9c12f171d2d3e5a58b4f02662d460938b7c969f016c5a58059169b2e3c0918b7e969704e409a812b17c12ae605a8ce502211e7e30a8ab88f031e7c3c04b4980ba016c13382a6968f017c02e8b458a5615f25a1c1d516831be466b820c8cdf04ac337465b8cb602d259fc241167b09bc1674b3b89a2069259cc1d5166f096405a470b820603f426d82aa8cf319e43854b35803600840138c4f05992cce1818392966306ac6764b2d895605aa595c417062217ca594c14102352c9e12880b4858b068416286ea8b370f8c2cd831107292c960ad837506f92c8e26485ab0b1d22ce5918b251002035c4594b2581a603644254b239056226406a89588f03) (q (ReplayFast.packedGroup 6 0x2b6a0d1c3950036040c0d1474f8e4a1c545ba47418c4e37322ddc31515a512d619982fc88bf16c454243f186560ed21f7c01905eb05c46ca427f87c20e52068c17109a233441be4019803225dc00c80d1132908461f684df0a0d034670b801912fe05fc4c880d1129e1ee41bb847f080e138c68987410e9e189c38987b507de0fc43bf872f19562d8c28485bb02662cc2068c33512bd006670b80d114ba006416d892911f21dac49b40198422006417a8471080e17ec25a84730aaa189c56d815b04fe09bc1698b8d1c62142c2d285ff0c5e27544e7861b13ce17cc22f8924896b0cd428585a50aaa189c4f08e2f06ee31a40ad8ddf09be24946f942f58bf615543138a6d090211cc43d8a3f15b6056c137861b05a62e346574019842217ec2aa85d5080e10a40668dc7062a189c5378adb02b609bc00c427f86ee344a108c3350bf60bd450540d181a2084413f833505b623f41748a9f171a12d42028e19121112d630382db05d211fc1418cbd054210a430d81090e22242438d8d1e84ff084425a826f08fe17ec317850b0b4a218c13f84030b9e101455782e9153e08945c68591197a16dc30d8a2084ff11fc2fd85550baa2b4c21483150bf6142c303827f0986147c17e8c8d153d218e2fd85550baa0ab443182e9153e07246d88b8d05e6288c6d5863b080a178453f44b5866a17ec28585a513fe17ec13789cf1b8a27f2108c5fb122a0b6c28585a5148a0b6c2fd826f139e371452140d19c2e084425a80d11b2a056c69840d181a212d234dc52b05f903460bf82b308fe101c2fd85550a1617543138c5508522b6c30384e301a234dc325825b0d3512d671084b4924b38c41a886170afa11945c68ccc896b17ec28585a50aaa189c492840704de365454f815b171a12c425a89cf09d227744e8852b0553186415449cf959e16dc2948aaa924b17ec49282db0aaa189c203826f1b2a0ba454f815b171a12c415184e90c3628b2154c3510af9084658589cf066a08441bb85fb04520b6c482421184de17ec48182db0c0e138c2aa8d370c4e0b84167821102b62e3455482a913e92c2e19a89cc939f0cd4504474f89c61d3c58542f5943236fc4e740199c62323c6f782f5003218fc0d14e35880e12c2717c9e11c5e292425a8a6c834702240d14d31880e11fc6988ada955f17fc2958aae95b7101c56d4e33840a0bfa542ce311509117e30b84f908be0fa42c04e318bde14c46f74e2f9492101c5054e2d87b60e041da4e2b87c213ea70bc32b1c2d38a62028ad284eb09d41084e2780b601640aa4e2585d2046c1504335865e0cd270dc4db01da381669581a29acb2aa4270874e997f136c23882d101da35844c0896f08f620ca4d9c507136612ca19ac4db066a103c65f817105560dec1f0848909f533fe13480f904651f6e27284e312c50cd626d861104de1f6c19a82e901ee039416781931aca33fa6dfc377045136b602c805f013632da6b3cdad06253596298852f0a56359c63d816100b232da6b0cb6b105211f44b24cff9c360d5a5b5c48508f2209219ac4db052617c4119833509b60a4c2f68b6b05f932de200836c96d708143db8e048fb7136c2d88b6b06ae0bfc2f7852f191e065c3ed4b6b8b62136c5b54beb8112069252cc275059d279640e847b1225275e0b68dee8fbb247c554891284eb09d413b80288fb735841de443f840a0bf219ac4db087e103c65f817106f60f8427d8cb7066a0c0c1ca476b8bf60ddc11486a585b624e230ac40d09b632da308c40d196d10fe197843e8b73185c5f541c585ce071437286a4891714a42db8aab158910fe21f87db087e16e42458d648bfb139430785959a66192a245c5fb09b6296452e848b0a16289462a84e51b92184452a443f8b7235946df861505b61dac2fe88f712720ddc32a843f0b2917f626d862f0b6217f449c476b85b624dc377c49d1949185627185fb0a16155462a86290dde18541148dc906ee27ac30889e48c2b17ec2858c5509b629f42458a3d0d0e0b8430a46ef89b616c437783bd07da141c23882ab05a217b42f88197191e1daa2dccd651c2e33fc2dc87db85b624722dcce250bf605fc4eb87db0fba142c2aa8c550c52389c51284e508f21a1c5b185090a0e096c2dc82ad07e22cc2713cc75055a2192712ce23055a218a67fce2519fe0b6c47b83771c261652712ccff05b624d2711c4db01da127c1684cff89c617ec2858d3518aa0b8467f82291b920ddc6c889e499ff138c69a82e1055a33fc31d82f3039221e251bcd95153e056c5c68aa9197a186c30c8a369c3b186410b852b0af1184630885a90c7608b2360c6190d8135966b28a469b570ba465e4d6789b617b4298852f1ace0a4a6b2c32f14d638746df8dab1aca388616d89269acb17ec26d89df14de0ddc245850b145e1c846b24dab8b62136c1de8dab032e38826d5c3571b560bfa710c5b116d5387e6998dc89c3b0cbc156886d19fe0ba40e48e1b8c760bca245c40d09160aaa6dfcdbf07c213e26a3c5b11a8d386630d8cbc8b2b138c57c89308453142c39084c90b56138c3a28b0b02b6173c2e685951a6e08941144dbf997e2a7c70c8dbf0731386619a8e178b6233fe67f8a9e9acb10246b246158c2a37de1378df69b630ba46c7ca9f0c36363a680c3df0139336e680836c99a313446688db119b52fae317802904ea) (ReplayFast.packedGroup 6 0x243c23a8483101d243e47d847d1019240e483891308ee207247ac583131921c63068a3a90d324cc0fb898e90a7101c2028a24905f006432b81cd1c1d1dae30c85788e6f1d346434723927207dc4ca4591924a142a291c93905b6265222fc60f0492192a132c60f09d21024391864a80270994009406b87fe01aa13dc407081227e2114c3fb013903ae1568868803309bc114801904f629844908db914ca17d4075897b05b6143c264877b0b560ba42458df70c32297a13dc26f003208a413d8737130a117c6dc8a750a4628cc63a88708a470064114827b12561cdc4c282db08be16445268db914ea17d427085228e6f33fc22f459184de164222fcdb1003236e4114827b14ea28342fa892b1466139413782f5149a27f439b898484f709bc1748d8f153e2e3422f89d71b56178c26d827b1c49117e6d8845f0452006417a80eb153e2e3450f8d951b5618640ad85f5105e1dac42985231469214e16d8d3112011dae4ac876b130520be48b8e1f14951cde16d85228b7311e44f8445f845236e400c8a76845309bc114427b81da2bc2114cdb104f6136c39b85b904522a7c5c689d71b56178c22f8e2501da07243abc2931a56069222fc2ad08bd1cde1148db914dd117e22f886c8b0314d45f04523881215546b1862705c23484258427b845229ac13d85811b62314213dc2f50b0216e411486070a4617dc504827b148e101c6e5427b84f209ec1418b1b080e2bda10ac537042a15f22c8c5910ead16e6075822912fd05c60b882ce8967120c43642d389d2246a124c6db08a508a616987370b7208a423c848508fe092427184b3121e206463a89028967181c2fb81f705b634dc263855505c219a431382cf02b612c42e786230a91092616982290b721cdc1248db109c6121423c84a90bee1d0427b880f1c4603b422f83151c360c8447a839902b60ddc6df84b3050e2fea3a4c5d3096109262fb8852845316e439b82d3045224d427185f705b633bc69a85550b060b843138a36845316e439b82d31b62138c11489110812246c6c682e91bee1864498422989c6181c2fb81f705b6143c2ab82290ef6191c325858b049116e616980eb123211e4242847f0b7225ac4178c7512b916e639b82d301d62464242847f08e2275c6dc89370b7231d44af45b990461e0c30084db081a1dbc0fc82ab01ee208418a832106ee1d242dc882c926f24dc5b58cbf09b60724076845f06622faa48cc0eb123226424bac40712371d743ad871318aa348c25849198e6e0b4c07584e305d237dc30c898d1a2a264a429c6231b751cde6d882d301d6214c26d875712ee2464238873701da36dc21c4919953e2e346d586191232246c52981f70a42160c6c68c5f0a91214e16980eb0bee0bd44298977153e2e346d5861913da25d46bf8a5293db214c48cc607148a05344f68918948b07dc575858314a927b62db89938b062ea249bc47919c6254a429c47908fe27b23a0c47908fe23ea169c0eb1b72160442987410c02103426d85f709c62654169815b127207dc16d84c70aaa189c55e84b085a717dc16782d3148a0b8411286050c2e193c69b877b05b61d1c49b89330b6e29fa3eec4df13591d0642984a90b02136c6dc80eb0bee2a7c6ca8b8d02b636ac2f1861909c61d044c986270fba12c40fb82db0b9e174c6f349938efe155416d89371b9224ca3a0c4e3132625bc4c7874115512af62e78de090a736c4429459182e216446f748538b0236e43ab8a5b144e148c2728a9f044a2e346d5861914ae16dc6348dc88eaf103c3ab473788f2121442944b3957a0ddc39b87210965218e244876e8e9b07f410080288e4f186410b8535069615f22c0c0191b7229dc1378db90b0224a4431898105b629b42fb850f0a161dec2d2848b1c2629a22c0cdb90b0224e22c8c74d09ea36ba2c0cc8d10c636e42fb82f50b02264c52d82db0a161c847038ada8b0336e42918a9f044a2e342c08d9502b62a7c112897915b61c9c2d585911b2636722c0c1f70bee0b6c62e435586aa16024e8c61b195d218e6dc886314dd03ae13480eb13ae31da431cdb9191a09a407589d103a6323c0ad8adb0e4a1c54431887c93a336e44e88a5c98fb0c646c08c7c991b36e450d4c77953e0ba45c68df70c363892634ccd50b2131960fb891295d7189462f8aea96eb120c23a885487df10241f784b0963725c416d89149617183c20484e90e46193a4ebc02313ad2b8e0ad819e922f25cc16d891695232a44327497592ea0b6c48d4acd829a0b6c3ed4aaf88f62b246264aab89c61394512414d89c60532542c4e309ca214a53fc5230b2129163178acd1bdd1d5e26881710eae1d3e715837a8cab31dc58d46138992148c57144f9865a0db224bc3470625117e1948e2287df382c229433587f2027213bc74f1c6908b62fb8dba834717dc6b640d188d211ac1f284f8803300640b8845f148a006419a80d107de05c471884d10bfe18bc1168613092e105427a85f306f609dc0d1422d89a219540b884fb07c20dec2f1822c948b00644e8c17113a1105e20b8349062528b613480ea9447129c34e40199b7200641348cba90c7218c574439787c20e5a4ffc4170be527f6271840704d211fc4f087250efa2b6c655815b05c232824f0c71510c610a24e8c269191e074a4e7cc651c69249639084b090c70334119476b8e82))) (q (q (ReplayFast.packedGroup 6 0x1efc3d081bb195632b4332877a8007018c682879f013613ec01687e100ba016c00e8b57015a000c3ef80b30f3603b43d38177182204842248c1902be36ac3e1412180b6301c0af8d950f8502ce23d812b1825000e5ab87e100be017402d801d002a11e46218c3118261dfc059817f01fa05dc08e8c1908821a4466b86ad041a0244001867e81671f8423c805d1862016c609805f18861dfc056879f1ab2007400a801f024203f40bb811d183206bc05984410d161a446788cd702ce2c9c1598239186d04863f0847900b6304c5ab80ed024204940d48a93000212b2090c7e108f20174618805b1826017c621844d16ae307c0c9819b18322f6404f8121055a1e3a090c4790c1e2b2c28483cb0e5a31540ed830d0c9d02b65ab879f0fc2016c3dd8479182602b43ce80ed198102b63d8801d02fe05dc60c815f1b2a1ea2031c7e1013613ec00e8015081e13341f9840b0f3e04845ab80630f7611e4213805b18261c5c0c987770f05018e5ab879f081e13341f987e100b6018c37787a7015a1c5c0c98c130f361dde0928c1e80c72d5c20784cd07e6056c066805b00b2007400a847900c605fc16e80fd02ae06ec0c58a830a11018e02e8c3100be310c3bf840f099a0fcc02d801d00c61c5c0ba8da90f45018e02d8c13003a005407e8193032e307c5ec81250352018a090c79f081e1ebc3eb87770f421c5c0904777881e13341f986ef803a0054377440b881e026c27d84cd07e61f84016801d002a13943d7840b0ddf05fc213c15101f9102e20784e50f421c5c67f82ad193e33f2056c4710fc21f8c23d87170f35021e056840b08a500b601687ab010e1bba090c2ad0f19021e1568798805b1ddc090861b0f6600b43f087cb084e021c20387ce810f1014213402d823a026c27d85e300b6016400e8015093e07b46098bab0e2e021c0bb8bd9183200b404f867e8eef1ecc3d587e10dde17d430d86050bc6017402d847108f212143e2878d0e2e1e8416e82a105c234da38bc4db0e2d04863f086ef0c361ddc0908479090a1f140a8878c824304843bb815b0f661eac377860500ba016c0a882a105c20ba432782ad0ef61e1436f8b5c82a3016c02c801d174e0ba40a841218eee056c04d861b09f61ecc3d587e10dde181402d8059003a18640908ba705c20ba432781750ef6072436f814f16ba03343df8a8d0f79048630e805f00ba016c02c801d002a040c2538c3118262eac6218bfd02421dfc3cb47778c361bbc30e87b3013613ec2f183f3099a13443e28781003a005408287e100b601645d382e1029e06ec28487770e59303e02f805d0af52e9e02e805b05411e0600e8015020a1e042538bfc82a305d40e480ed093e05425aec25f05aa0b0a3d9c7b309ca1f823d9c61b0fa91eae3f0861b0f5e026c27d84e50f561ecc5ae87828f67047402e805f1856016c00f8695054230d417482388f571f8430d87af09ca026c27d86ef08f2017402d80590f6630c45d38c0f0f5e113423c87ab198304ac3c147ab8f5e139424f84270f551ece3bf86190f651dfe2b78cf68ddf1bbc3cf87ba8ddf1f84377879f0c3633f43eb87cd080a1f8c213c05f00b2346c3bd877f0d9218a42138cc10a0d346e302805d00b6193c688c2e1054134163f084e509c61f3a67fc4e50f191bbe30d85fb0fc2017402d86ef0f3e0a8417082e90f860b543028d368ddf1bbc67ec4e50fad30462728b5d09ca017c02e805b182230ac15082b105c20ba436986870f8633f4679877b0882115c36f870499a3007400a8cd099f307240ab4cd182ae33440aa4b498c362d22671c203044533562f785e1054d130e12f84c299a307240824ccd8c322d22660c31507da0db22d4c32f0b511f8e22187c50f9a11cc3f14b3f83de2cfa65fc65719812576268895c938713344e14cbd8bf6356a594c0b9165126c60298d048773195c4d843b7877218fc1db4cbb86a212541b84caf8bee143a650c0d50e79323e305847d0c4932361ab8de3161131de16c850e8d3f101c06a84290d3e32b25a3c071022e12540aa443f84e609c430c8b470a561c9c584843f08b92b065608b1498d3117451b4c5f82260a9a193c52f064e0d5a3afc4d10ebd3176150821b087a2fee2f785e1054921c630388708dd707343754beb8c3215f25f0c40f082605f25b5c27302f9287e6f98a1f14912c76014816d14b127fe30d89fe85830b0451f49e593ca24a2087c10f04712c6e316845d15ed25760b7895c95ef105458e47d18fa204d40918b9895e308ac62e4abd860600a2554c2db05aa23aa542c5f1046529d608d82a694d317ec67c48718c1e21c2532cacf1475298665482670cf719ec1504a5389a210740b78a5314bf09fc1bd4a5389a225ac1f9839502de31ea13dc27b1ba62802526c61908ba17ca525c2a7148b03142f94a378c363442513c0e3005109b6135826d005111761388a2688ab117422a85f2946710544b54a2784e600a250fc4e5144d217e68d885e941b1a1c51349fb8c36106413985f293db136c627802901ca10e24ebc651158a295c2718a68932717c415149858bf61c2242fc9ef09d227ea42aca8510be13a442a40bd817a02fc2f9498384e60a8a33ec5f90cf925ae268837892bb10741f9493789ae1c0a495c0150042016402f833b06dd249616d8e14923311f44274917943621f423b8a40921f) (ReplayFast.packedGroup 6 0x19c42c68667198a029c0968bcf0aca0fdc3788ab1178a0f842728bca825b00c417b8667198a0f8c1f48bc517962ac40b38445089e112c2b4856308862f245d9803105ee19b42ac8667025a0ad40a481c7176d0ad6551811b0f4602ac14c8bb5165a2efc15a82bb18c5071e0538139038d33062b28bcc86cb2f141b0c2fb0681051e10f8146841319245e74147828e2f241048361178508261b28bcd00b2355c1048bc68b0b355c5e3414786ca051c5e380591aad051e1b28bcd00b2051c0238bc286cb16141b38bc9179a0d941ae8bc7028e2f0a2c2cbcd17762f3c1108bb919821612604c3e70f352ae62b58567178600260238bce800f001c0048ab8948b030c5224ba186b62f2255bc05d008e2fe4683410d8b120902007c00f0022043467280b4801b1bdc37c8c7f19ae043400680b48f37016404e4181868206046b44587860e2ada0a5c1a9034e2ecc5da814b08b21e8a2aec3410ad62f3225cc0310df90bde05380668413051c5e4836717820bdc1e2822117721e6c10f8bba828f051c19e847107da0da20a3c05904120bec5e28d9904120bec5e28471078a0cf45e785650c4615741a18443089211145d98bcb028e046c25c8ca5043e031421c857b0f8915762b2855c841308245e78565155a157637c855d0b0d08261e28209067e11242228bb317960fa401e42098df2335c1108bb9043e2eec10482eb177d12f61f084bc96d301dc5b44b5380222cda273c4e707ed0e8603c83c307411c5e21c8717020d275e6438ca7009203fa326c64d0c0e275a332c665174204ac6044665827e2d4a309c6130cc933de22e8774806b094c01a4b4d8c3611a25a5cb4b169a220406b887e969b034c06a88d8969720343fb80d9100d19e60538679073d141617b8aac87eb0f142824105809604121cfc39f07e91ebe06381748f4f2d2c3d38b4c89730ea425c87ae8f9f0cac3e74ceb85b601f406c8190998f101423a8428995b0cbc308473b8e7632b2591c5f716452c16582877a996b179465a4cc1977215145e04cbb8c32085c2be85ef0545327e20a81e098d316c41ab411581c204542468154988f009420d81750dfd310e0fc8a2e94b300a40b98a5898830e042788378838f140c0d681c6987f0e0c1da4c2b9856258261bc99516fe286a61ac5db0bae0d446c34c318b0621d2617c2eb054530b62ff860311ea261a615c31912a130661418c189853073428b4c198a420a146b54ae58a422b92608c3e708c9301e50284851099301623f848310d52fb645c80d7114112ce23f84b297b317fc3008a0f0b06284a5d5c1c902b12e66241885696ff035c43e487790ee035c4c744bd861e12f41cd4b57817a00a25a8c601054e292c58f811a9687041c37f4b27913a33aa565cc6900512a4e1c48cc6950711746ee41a18c7e0682235c40d0c36045c2354a3b89c62d8a124c60f0492193a4c9c4050c1e1a1c27284730491110626d844092072bbc26984870fc7012c15547df822e05523ebc3e90b891f3e2d882fe8f9b136c14947c5947621dc23b8a148f87095c10747bf8bc6264a3dec3d319b11eee26c82d08f6f1edc6168c3f0ade311a3dbc7b71852159461747b78ad6159c62046b18b8a1ac42e347b3824e04e409e8b988f63008c11c46d785961b5a3d7c3e116651eae0f782388f53126463547a7826606ec5a58b508aa315443bb40818352049c040810a8f47030408d47a1807e040a3cec3df061205822d1c267009208ca2c2c56716721adc2d185848f3715ac5a183408f1f1c041a0800b80160044105478d87aa0f2428341218b5a04823c2c3890dfd1e0e2788d8b06f11e0608b81568eff00f415343f587860fd23bbc04d040d1cb6136802901be08ca377c07119751b2e29a83530af91ab6202847519f610a2353c5f70e0e172c6b5469181e6127c166431181f2329a13fc5ed07e60dec188827e8c27184c409847f10191996483892909022072309c485090623fa256c90f1205129616b8cae889b085c1504441989e0aaa213c2030d99102e1c88378861b013455e42878bee184a0f8c05b14b2030401441db8e721b24287854d050e10aa0cdc05900c9059e1e582fb067d054611e823903e2098a092c1b70d4d0486296843a81671334602402f8d1a36b2001c02f00061edc156805d00b60a843cc805b00b202b6175814e80071f5401780030f6e1f8415680cd00ba016c15082e1151a1f2c24f8798805f000c01787d7015a007400a849d094a040a056c02f0fae000c05684a50f1902b602e805b00c72d3c17582a0805f00bc04d84fb005a1f8402d80590f3e33f40318123026a2e6a031c7bb00ba016c02c82a1054e0b8412e826f0d0e1f0c3bd82d50d960a240f98222805f000c04d84fb005a1f8402e805b16fe00bc066879f0f760a8415382e10be209bc3438a8d0f861dec3e681510dbe03b421a83f316ba1e9c0af87de805f2dfc00184710fc2017402d8059029e06ec0178cfd0a121cb462a8d110d0d00be2528003813613ec01687e100b601640018155005e018c5bf847b0fa1018e64f87d6805f016c02c8155005e1e3424287d0805f016c02c815500be017423c87d119fe2d5c6218c3118262fb43bf802e8007007400a80030206041402d805919f1000e01680631a0a1e7c00187af0fae1f3c066805d00b60164156878d054236ac076815705c2)) (q (ReplayFast.packedGroup 6 0x6bc03a80951786014c00483c107c60fa43418bc517961bec17d844f067d02be04a8bc301022eec2b78099012a2f0c1e98011176606bc004807500a61a0c37d868119ae02040b58bba813302545e18011176602ac00e80a7013a2f1c1ed83d717960f345e24081812a2f0c0088bb30156007404080a7178e19146ab806507ae2f3c5e58bc5179a15941e6408181022f3c03a8011176606bc0048095021a2f0a040c07500222ecc0d7800900a602bc04c8c7f012a2f0c055812517960fa404040c387b22f1a057c3c1015d025e5e3801d00c902560088bb300a6002405586f307820f941ef83d917962f145e381b700f2029c3418d090b1a111c5e4835b073e2f02008c01d0022027202bc1470f7a2de2008c0571776004404a8bbd078201540608bb500ea00240618bc307ca0f7c1f38bcb178a2f3c0d984ab0cbe162c34186670262025a061c0571776004404a8bbd03b20f0402a80c1176a01d400480ab1546030c5e783e907c62f2c5e281b3013234a410586991a4a15b42b88b2d02ce0adc15f8642818707641e080c1176a002459b856f0d6e2da437d81b302222f2c17d83e1178900460088bbf00ae030406280a7016a2f1c1ed83d703c2030c5bc80a505d62eda061cbb5014e2f1c1eb8bc507b62f2c25583d9179e051c0ce857b028e2edc5dd80a7178e0f645e1856f1186070c1fe8a42812b0f0402b8bbb01822ed400480950366069c5e58bb707d20f940a38bcf178633645bc40958782015c5dd805501822ed403a800901321a0469486830d32335c6928131012a2f3c06183df178615bc5a9811187820d02061c0c1176a01d400483c100ae2eec02a80990d321a0c0988095179e34a469280ab00462f14088824105662cb40614111978a2f3c1e080750012015434181311a5235046928589012e12ac061cbcb07ca2f0c2b78360812f0f041bf82fb05f22f0c5e0835d06b62de46728d68812b0f04055802307ce0fa41f18bc317962f142558b2d05f60252008c057177601540608bb500ea030c00480ab00460b840d88011016a044434c80af07820f9c1f483e30d062f0c5e58bc5026212ac59682fb057a025c1bf4111802202d40608bb50362015c5dd805500ea002400e813b013102d600e80a70b09004600e8bcf0022029c08840978b12025c5de4011979e03045da81b100ae2eec02a8075001205740b086811a52335c69281810886071c5e1856f068a004405a41c788c60bda0c0c2f700ae2eec02a80c1176a01d400481b102c234a4692868119ae00943638bc302d715bc0b1c6b90169058606180c107aa0f4c1e78bcb17862f14645879c82bb18642af8bcf01822ed40d882e100ae2eec02a80c5018600240118aa7154a17cc2998097177a076415e815d046a162c5e28b69004a00741e083c9072a0cd45e3415d80ea002405586bd1a5a1a64570816b07a60f3c2548bc319122f1204bc2cf0481015e14c8bbf003a015c053809d178e0f741ed84e680af025c5e1805701822ed414c8bbf0362030c0628aa7154a0a7c2f98075001205845e78163178e0f14340815d03620024011849305ce2ef4159859d0481058e0608bb505322efc04b8bc302c22f3c00e8d5682c306c403a80090219044604e8bc707b60bda086c3d3043e2de46608d26812f0a645df80c3018a2a9c552829f0be604640128573056a05845e783e505ed02561bf82b302190206092810b02222f2c221844909f62f2428684b8801300245e780810436087c5dc8b79179a1bd40e38bc6801300245e18081012e024412d8bbf012a2f1417d82991766087c5bc8bcd025615940c0409584a209545de85a104b62efc0408091154e2a941398299053617cc5d980c9176a086c10f8bb916f200c4095867e801300740048d01178900260408095012202ac0b18bbf053200245d98253179e09545de8ac31772087c5bc812b00621a140854253804a15d455b82b482c709cc1288081004a2a9c552825b04a62f3c5de85750b3a28dc15a40098566020404a80ab05322ecc0048b79028e2edc093810b0d1633c405783e707ca2f3c5e58255165a2ef41658bb4801300740048163178d002604a808105322ecc055812b021631fc33687d906ea00740048251002e008c2da86530de2081c2254251810209445e78255171a2ef2128c0ab015e0f9c1f483e317862f2c5e282511766113c0928c8102cd09460408aa7154a0304062829f05322efc59f8cc4810302bc00e8bbb19e62f1c1288bbd04ae2efc12c8bcf012202ac0118aa7154a0fa45e5855d05d609041398bb70b3a140c525829d01022eca2aec259179e0f8c5e283e717860bec1f48bcb04a22ef412b8bbf012e02ac15982cb176a2cb434b8d250ab933ce12c8d57179d339609f8bc88577159c12c80b50d6e163415d46f5979a1bd43224cc584a62ef237ac3e7025a2f0a378c0a71a191926018821b177115a61e4825b1a510fd60538bbb1786075459b86b70b1a051c1fa8bb6800b1adc67986fb0cce0d0400280688ab32f340968bb8814f029c0548bb7028e2de2273c209179512e60938bb6889700c45dc444582562eca1a1c44f06850bde3248bca857709641e083e507b20f7c5e58bc7178a029c27383a0856b0f9c0b041c78122191433a83dd07ae2f0c5e78bc50aca087c5bc821b09722ee20a4c56b0de904b61e2803105ee) (ReplayFast.packedGroup 6 0x5b40878599043604440918007006a04d45c84035826a2e4c5bd80351729001e5f3800717c62f945f7825b014601fa091c123000e028c092812b170104960958b8b170a2e0c12d807e822304445f48135172d0446091812b170d043e3d381bb087608940878cbd022204944dd870912fd049655789ad13520b544b64111997a26d43848976821f032450f84e909c60ab44b240c78176031c3ba826f02f9031e3a58193001e02bc3b08b89014e024c150879f094e10dc10b879d06da0f5c063410d9442139452140c78802031c064caab148d031e27484e31885003e00780bb018e003c05d8177001e02bc3cf80c901ee012c00d8b890542085c08680b50f3904361508217012e1de451140c9801e2e2415080af0176056c1ba805d012e084c10d8029157a1b3443283090e161de4238885506da0fb44d9886c818f1d840bb400f801e02be10f82a0801f02bc04c80ad0eea21541ba879f015e11c404c80ad054a186404b8775094e03240868293065e003c0ad80c710b5043626d809481871e7c04c80ad0eea129c0bb84db01850326057809908e21e7c0ad83750542017404b8bfb0c6618e431e80c3002e00941398a37149a129c42a8293065e216c00780c7896e2192007c7250e1a003a061c0990f3e0a8402e809702fa09bc54f877503d2129c1498331157902663b08ce90cae0a840bb8179013209cc54f82a505e6175c2888b6d0d7d02be05780c7018502ae055886f10a211cc42e40c787ae0f7c1b440c38c8a0a82057c0af016b02b43ba40af874a02bc2368370815f0e941d483ab075a02bc15286190f3a0dc2057c5eb0bba09bc13986bf034a05ea056c26f16d502ae0558b75109102ae23f8846814f029c605812b1745029e09c81271735026601181e9153e05d204bc5e30be20a9204ac1d105e5024e3d9866481230b7c126408f86521eea040c40905a501e62d6823716120bb203bc4db08720d8c3e6407585ae2502033c3890cc1018608787d900af02ec70040558bf2273a029ca1f0c9500c62f785e1054500463e8812f027e2df2007c87510fa3634439400d8b86171c1f183a68017020c58e4009967605f2002c4bb02ed00065e6800d16f200040048bbb00ba191410d8bb9000a2f0c2b28bcf1aae003a002c00d16f2001406140098002159c2b58bcf00c22f0a000c001001a2de4004805d00b62ecc150812b015a1e5a004c00100be017402d8cb51b4d00060068b7900162eec322821b177200040088bc30cea00145e34001801a2de4000829900122efa008c00d16f200c437e8bc507ae003e0968bc68017003c5e7809d04b200345bc83c10016196c5e1867507ca0f7c5e38bcb178a0e8415d81b3037207645da8bbf177a0b2c56181d51771002e00586f919ae083a007c00d16f2355c5e3809d07c62f141f38bc315621bec33886f919ae0f04053800f1776019c006864916f1003e006814916f1003600680a7178e0d7c3cd8bc304422ee410f8bbb179a016400680a7178e355c5e7856716721adc37d809307ae0d92006c2211772087c5dd81d5179a01643cd83c1001e09645e78c09001a2ae45e18bc505f62d041a0400f979a1e6c1e0821f1776051c5db800f179e30241f48bc3179615ac0d6878e801f2f343cd83c1043e2eec02a82211772051c5db8567167235140078d29035a2f2c1ed814b07ca2f1c1fa8bc8801f2f345dd85670b6a01e43f98bc507be15ea006c3e30f3500160028bcb078e029c10d8bb9006219141ef8bc500ce19e43388bc10b1a0fdc2808ba0800b0f943224001814e2f1c33a8bc3012602445d984450002113c5e5806500ba2eec2b58005041d00062228bb3014e2f1c33a8bc30126023c04880011796019402e8bbb0ad6003c0068340800311145d980a7178e19d45e180930002002c1a1805d0ad62eea000c6f70df631fc3388b6f000201a2004c0091776029c5e3805b1aae2f3c2b387c30d6e1bec005c0a7178e355c5e78675013a2f0c1eb8aad05f62f12004c0a7178e01746ab806509cd001e0128095178601d45da800707820f441e583c517962f145e384bf07260ffc5c44007803a00245e7800717f22f2a004c007179602545e18097177615bc03b805300222ecc004800b0352015c5db4053800e2f2c03b8095178600445d984491792110c04b8bbb000e2f2c004805303522edc0a3809916f21ef45e74053812a2f0c0088bb308922f242218007179600240558053179e020404c84b91361014e04b8bbb012a2f0c0088bb300a600242b780af1a5234946a28162815f001c5e5801d00f22f141f0809c812f025c10f8b79012a2f0c00e821b0ab2027204cc3e9158d025e0038097179501de00e80a7013a0f6c5e34007800e2eec0578011176606dc04a8bc3089e01d45da80c9018e00240558aa7154a0264684807700f22ef45e282cb151e168414d85f2813302545e180b5013102be04a8bc3003a02bc0538bc71aae02665e78cc1013102be5df8095178602ac0088bb3036e113c0048d0901020822003c095178602bc5e7856f00222ecc0db844f001202ac04c80071a1102be0088bb3036e02545e1844f001202ac05a8d09010301d45da8025004601dc03c8bbd178a0f8c2cf824102e60e6a005c70100160d1203ac0af179e02045dd8011176606bc00480b500ea1e6c3378b7880eb02bc5e780111766))))) (q (q (q (ReplayFast.packedGroup 6 0x15d419d802d003a1644081806307fe17943eb8cbe8b2f2d242534575802a00b4001801d0b2215d408145918b32060e02d82eb00ba0a8200fc3af0306007c02e805b00b20a843668ccd05d61fd423382f1973a04e46064183803e0ebc02e80590446016c1508ccd05d61fd423384e0805f017402c8222803f00540168003003a040c031805d00b2007c1118207075e2d3c17881cd005d000e031809b09b6060c30885910b2e000c4e184fd03d1060e197805d00b2005400f8183040e088a0c1c31100c7016c02e8015003a00b40c180fd00c60eba2ccc02d169e1e620c1c7f5003a017402d82a105d205d436682eb199a119c00a8085005a016c02c87990f4a166457e8c0d03062f422ccc05909c304ac0938ba4875f00b43cc40f3880a094a016c7f500b60164016859901e6180c270815719ce017c02c837106de24ac1d786d081e700b40794599805a03cc2bac05d00b2338a016c02d0b3e1f8424a859908e2017402c8223194e033466684670c661d742ba46338d921f2c54a87d488cf119c2c187f08bf3195c580446784061f9a079c46700b6016466880f30005179667385dd8b5e13543b345d79bd61532016c59f005903ce24680f316e1168e16c820e8b43138c105459f8946119e02d8059039e055a1d6c4cd106900b6016805f00b6000c24a8b5508cd03ce07983ac8b3b10142a0c54115a5166624f80f31c4d165e2448499000505c613481708b2303e454287cc8b1b134c387458b881e23122c4cded11c20b7c44c4585881e314a2bbc88d05ba238a2bacb210c4a182c3e9457385ae0b64447456f893e13860798e27151617c42b784e08ae31eac1d344e184b21cb419084e08adf09ac545456d89b60b422b5c0d5198d159e30080bd08660a7a2afc2730ed115763a0890b08ea23fa2acc025003a329c35186cc89031f6c24089708aa3236416a88e68a23057c585450d8bee17e450845038932134c1684501989e0a4a055c9ff1595003e00780aa89cf0e8416641a385b2068a20ec62d083913866278690883b17cc20dc41d083600a225fc0bf193912ee4c08193137912e616c82d5114111ce6288a6f148211cc50d44b794c6139451a44b5855a261a258c2ad11e912ae4398c3110f912a62f68d491ae60de224dc4751231032e20e80ca85930b243d7448189d225920f7c46b0c2218fc20686010c560e9c0f78417074111ae29c853b0741084664b82110eb100fe02c803f16ad119631f828e88c71054234444f8a720e44146444b8c7e0e9a224c0771006036441844478bda165c1bd419d899613c41be400980120672222c3191b022bea1fec5e50bde15e21ddc3bb1b120ed21fbc41301f90fd6109822287e3127c04743d9893e28721ebc1c109021a7a1eac5f70ca90f1e1e3875c87a712543c043d188ba00a429d8b1e879b03345a343cb8232032a0aec15f02b90f262068a88878f1b2457340d3878e2fb406a80d312c10f1e428880501b220ca008c01110f90f162f782731af50ee6537848114350eb60168b5881d703ac4bd43ab99ea33b21d4c17506f50e9620484e908a10e8607080f100510e7e0898a82838f0b740e340c184e603021cdc60f1b690e4e1c28c4686ff132c3c142f980460be212cc49f04b107a632b81e886cb132c62041e783ce15421b0c48d08d50d7e30b86ca86bb12243b94345899a1c7a176c5ad05d90d0e2068902868309cc525433f8bea33ba17dc49b07710be600b8a5285ef005c34742d38c5a2bda035c4d500d50afe2678e2c857b09c46fa4047808e098a14fc0491945012e07e81010096270a0ccc29f0615001605d819900090aee2f18cb0856f03dc0728580856b13542d883ff07e10a4618c847f164d096607883310599095e29587d70aed094e2fc873c84a317e456a424d8a3e151a120c65709ae2a6a11ac3210555083e0af85908417101c57384b1019a2b8a104c5f9194107ae1a88617081a11920f4c4d71851076616f84c683ab183c20284510bb2352a0e3c0d9031506de0fb8a96813f1524367819280e729ec2db8a7c80a301cc028809f16c906ce39680ef81de329a0d6c1ad03562b020d7c75f071e02720d4c2df00fa1b0c12741a78b8e098a0d2c4d90555064e12f82d5051106262628a9483030624284417b85d209bc3b441779b3e244a0b2c8e902ca23ca0b5c0670bda1e1206bc5fb0902035c0b585fb01ae1b120b5c5d30e79059e018857882c708ac3824161969a2c3c08c8abe82bb32ac3bd86df0e261d24161414b85be0b6447941498bf226ba0a3c6570c8104fe2368c6d06d504ee05f8d50822b0d2430d840d0c020cc41ae845d030a04544e881eb005104d616c873a8263138c56484b0825f16bc5b0412d804e08e2092c4790c16102462684e10e4a1c3433586250247159422841118e560bf2060c2e91b2a0304152410f991a378c3958b091c65031e17e85ef0521030e19b8b76816b14ac25a40af8b461b32051c3510133085c2bd407f804a006c07e407780ee035406b889e80ef22dc069895e801f1f1c0078483090a27ba01acc05180d004646a80d31329003e3e38a310f8e12044fc40078542003c0638007043e0042003c0c7001e026400380af03a21e9a003c0b5018e02643cf84a708e2003c0ad83750542025c5fd817f194e1f3403b836706520cbc70487a7166616240ca80c307c6) (q (ReplayFast.packedGroup 6 0xb74074847d10c220dc107c40909d2083a074cdc50a0e0b8407482ad0a222182283cdc50c16113408482ad10c220dc274815f07dd0f0e30c82170e4e15a46e2827f11660ec41e1882b12b2250c20282d902050f0e1e983c2896f0ab442543d388fa11d442543c385ba0ab4079884a876322641568800875f02441afc619042e0acc0e787270312128c03885ed0bce176c111829f02b10926274840905460a9c170810904910b4e19083a084ff132c3168601093228744cf804b017602f4299827e856709cc62f4251812228d432b81cd024a21cc17981e905c212641be8a0f197e0ab426f89871956099c165877c82e312d44394125894607a2091c09d06fa0d3c65f83af013100266e282b3001103d6278837906ca32fc1c5838f1af1024653180910bea04946548873090a0d7c5388ca70ab21b3406680f501f2283c0918251137e0ba44fe8171149d094649682d705a6094452742d3925a0b5c30d82670c060b4c016851f0a0e29ca091c12501220d7c65380f9141e03345388609195221cc2428267146a2a5416584050e221df438d84b702460e6a1afc09105660492065c16f01950ace30c8ca904ce329c2ac86cd042e0ec4153835f023504964c382b314e2187c048812508fe11e45078c75146904960388091039219bc0768a0f024a0f4c51a4125839204743f287e902fe101422f89bf05d236540ee815b149e04c45858d6504ca049405483c30b7e2cc2076c07101da127c5d5445f84be18242fa840508be04240a780cd152a1c4462a84c30ac22d8a22fc45f08a6158433b42b3930e0244159861f855a21ca159cdc50011091e10b835f0c3230d40d983510146179c2f785330a6e1f5c2e283dd1a0e31ec03782230b0e0db20f2c857055a259a0b3c5b502cd03a61568836808b18043168ddb03c9002610b8619039201c411181890bda179c2f785db0a6e0a9c0f28045022603a40044189842e19c4123409194c6188c46581890cea261c30f8a71119624b416f81d303e61f643f287e904de0acc2fa8d95153e02ec1128667012219bc25b89e303f2275a33ac6230fca1fa413782b3055a0b7443982e90ed2364425b8a710ccf17d469a89ad0aaa143c0de81c30c521dec5b1878d0b7e1bb230fc1d30402180c137862f0c32085c15382f7005e16041858bea8ad3099c6538d0b0cc9091e30c82468313232c4df818905b217d42b48619042e1c9c30f807100de21cc22e82ad054e261c36682f70cc9187e10b8a73044607cc578892c8ad30b6453985f514e214a4283c5b714e62b7c49642a9868229d20d9c217055106264658189130e329c06686cd015e099c3018a63137e187c311862b03fa141c055853900b606cc17b80bb01ce21cc5fd8a0f03820b841eb8a91149e137c64f838f0139141e46589bf05b217d425b8a350a0e38344394507930e1f943f4811d0ade0abc507866305962a34398877d05ca1424283839b038615a20c4ca63137e187c31185f5055a097c43980710cde199c28f85ef0cea283c0c48a35092a1e043b481bb05c22a4233ac5ed093e11ac12c81550226016a0c4c40501b20622338c619042e17042bc46678cde01c44df82d90ce2088c5618667125919c633789bf05b224b463086668cdf137c27184b70ea2293a333c5f50cce10ec31d89ad150234d2333c5f50b6a2c145b1466588ce1b3232dc63f0555195605d80fe87470fb41d14653890e0f22324c4ef08c5090626a851c83d3073412081e88b83170404e45d7862a175a322c1f70325190e061802882572eb40958c148c83117415346398f36088a0f7c1f3152d000e00181ee8acf000c2b345018006140220ec0030839106e001841a8157000c05544e78006139a235c00308d50f4600183d0853f000c14f43a180060e821cfc003073d011e0018046878b000c1e242b780060ada0d7c003035d06ce00181b28483000c12041158006045203cc00300f1044600181108277000c09d4581800616020b0c00302c1002e001800a8b0f000c2c3430d80060c32319c00319ed185e0018a4c8bcb000c52c45cd80061caa220c003088109d600182748b3f000c6ab459980061cb2087c003021d165e0018b1c8b23000c3af457580062c6a262c00313d909b6001826c8453000c114445d8006117219ac0030669119e001874c8817000c58442fb80060bea1d8c0030d450ebe0018bf880cb000c032409d800602721bec00318b100a600180288677000c62742cb880a11d44f0409f83ee027a148c5cf15f5060e18c82910b96173439f854682d314a426241038906082204dc4df197d024e03382cb0f09019e2d7838900ce0a3c29986b480c71d6454985ed099e0e2403386d706f9017e001841b081600a202ec5f300b7000c0b4405981be00be0018736805b000c0fe874d0a721072010c3250349007e00180f5144d007605c811a802b291408d40038f3e017c02d8059004200540168003003e15d419d8183003a11c404983710f120ffc3c8401d974e018c00f8015000600842ba833b09ba339c0168591167a07ec1d8809b197e137c170805d181e00bc00e81030fea119c560409b80b2017c00f8015000600842ba833b00c61374673802d0b222cf40fd83b106e200742cb810280bb16640c1802d0006026c02f805d00b601641d780930b8e1ac430b84a68b33007c00a80030042) (ReplayFast.packedGroup 6 0x268c23e8836852f0f4c5cc89f084ff2004420807d102909de13b89f308fa213213bc48308ea2162132c37719bd0986242847910b1096624f899f05a6270a0c5c2df0315092620284e50c1217d422f825f0376142439787310ea619ac2b18ad0848f0c8426241dd8f3a011a0ecc7a30541022600b8088838f02cc1f081aa837b2ca415041b5812203f20a8c151051d06ae20784cd075202ec1bd419990aa0ab4240416b8c0218b420785f2809f0cc4027410b8c020cec30b410989ca17d428585551a6e26b462a871b0baa06ac1cd8cc7080a2d6c043845108a6042c6408504820716e450140fb84ce046c05c823281ab03ec28840c189b2030421c82ab064a0e82060c4d908220cec1d0833705a102463f18438808b0114411847d12a5011623a8483104900b62078044801302442c18009021200b424783b110ea03045098aef07920c842b584b08183160c0f488cf10ea186c20f8483055a23d4133893113ae0b7c08c82090c92101c52a402d8212002404885830bea299c0c38875005a1214509840d0912030446781c1055a23d436680af126207f416f87dd02c1030618884b0805b02442c18109001218740c3887514ce186c2fa841f08fe00b446781c1055a035447a8267194e24c44eb82df004a030405d8103135a05242b4840709be0c646308a551a0e327c642816b069a2a1a016c1090122160c533847f001218740c388750c3617d415688f5185a099c36680af194e15640178931019a00b452a840713fa1cf416b89c4805b24c406681fd03e618b4268802d0b0e2cac53c882f14662b6463e89c509be065c64282d70cfa0fb41db4187892a02741a68d4d00ca3702091c3210051042612380098122160c2fa8009021228e41d7887508fa048c47a86cd015e329c49881fd030e233c16f83c314260cec25a856a830f329c06689310cae07341888e0f1426271420282d70e79048e2c181308213186410b8199021206244b641098332042430c82170e4e15a4418847d024605fc00485f5036a09fc0c38976836b371430c82170e4e15a40bf83ab12be01dc6d24199801206641af82ad10b506661568623021202446e2883904be048c16e827902fe085c30c80090c0e17d42ce884f04fe21940c3c4090c32092427485ef0ac1048e10b86190012061c091889f03131c9c2b44187821200240918167855a200a084c35f001302442c185f50012299c51c8479021221d40b381c112620b7c6ba41678122160c004810910ea299c51c84790c16233c272816711ea329c18880cd1426101454a871104b22a620b3c0910b0600240848131855a21d2084c0910b0600245338a390bea04c4467810911ea099c2b78a1312620b2c0ec41098122160c09888cf00e2047423c860b0bea0b740848bd91426127c0c38167037635d20b3c49f04f201c40ac8157019a03c407081890446059c4e2820703c62a7a0c4c213052e00a4190819906dd059e12f822303e61b12084c2dd0fe6101406c8109152a271438887190d92365462a871b0c621cbc0ad818f038e02840de84e518ae0e6c2a0845304b61e3413089b0826311e430585830fde1fcc2fa8ca911ea03b450984e5080a04244e282e91b2a07740ad8a55013a09dc58583ef026209946b283c1063206d4054825b199500260c48619042e1c9c2ed8727042e062430c846700121c9c10b818902fe18642fa860b1b8a15a41d5861f055a059c4a2461f82fe186410b85691b8a0eac41c816789ca186463b8d370ef60b840b3839a8bb715a4277446790b615a4156896c856f0ab442741e784de0ba469e8d9483131c9c30c8217056601c41118467031217bc0f3877f069e02642cf836c84b3049c581410985aa097c2a040098c32024410b8727001215a40848803055a227a084c619042e1c9c2b48dc501d213bc08484db04b200e42df8b51054e0a8c15b87a305d6067a2dfc4db0be21174198873289df25fc156886c8213181c30c84ef12be25b420284e50ac217bc01882a705c204244c945618c0e18645f58579067a16d422886db16c513be2fa82ad1072216c42782d504be167212cc4db042e186404c85790bda0adc21c835b0f9903a60748a2f08fa21b2074c48508f2216a004c2170c320acc00488c9117e06242f685ef0b0200c4153825905c204244c988b681230244074861b091e16fc46583b109de134c206861110c60d0c190845d0ad6261c07e82dd0046046406081610c920a944df84df0ac113be43988cb091e186c156898704ce1b340578ca713ae07f409d8161125a046406084df09de0b7c15289bf0ac3158452745bf81d20e9404843d18c560f422b5c0e70cc91586170815c8763123c03881cf0f010e9624781e884a313bc6d140e9946a1584439847d01d229c412888cb01220ec452783a50e2215ac50782ad130e159636680af194e039c0fe833b0cca12d61908cd2874b13a43058c550e362d8c2b283a4876321cc46585bf141e0ec425a45bf8bea15ac2ea892d05be15522b0c0e9075e024228dc0710566088c2c3802906170c2c1b7451181ce00a21e1c40504110ec6653849901ce270c1908664875f073c251837d0e86370428d86c7068e1a82074c619012203a410b872706be15a40f240e984a202441d78dc5042e18642fa87270ad20f0c1d880e912e6250c283c40909d2168a074cdc50bea))) (q (q (ReplayFast.packedGroup 6 0x12240f5405980b21f6205ac205016901ae32b81cf00d50b4e24d89f70906216a163c49f0e850ae623f847512c90ade0ac80b902ad0946198804905a1092619d823501fa00a41908500846b127c21c849f046a0e82117c97b08fe25620efc47f08f227d20eec529058d040e5148102821b04342718d0e83ab1e7466d41cb8592041c11940b18162250c16b88e0830f127c4e140ff8356267a065c577030e031e16f889e81630b5416d88ec806302f407f4013865e02c2004c00900260cbc06382ed023e00c419782ed132204444c685f50396032c25841cb865e0bb463485e108c1031e10180c68063002401882ed065e004a0c3c27905b615da018c2ad006102c624c8cd305fe104420983c080630024009818704f202c40184131893207a2018c32f0212206c16d887510f217d40988031108904c613280cb10c900c643a88790a5209e40188c690bc20c32084c32f00e2127c34e852f08223242065c40f056d02c600980090c361034197848906ba32b4669863f09b60c44169835e8027002406580130d12080c4af80b10906002400982ed062a1a2410282030b5a378c08e80cb0262238c4b6840506462b4c1e982d70211004e06580090966002421380090262032c058811f0c0e25b4009811191c60b7c16b889f105e2512009c405090616ec202898d132216dc24185ff0bea004c2d88c690786179c2f0889f08be137438140b1801202c417683150d12081410185ad1bc6032c098895f11c625b423a840506462b4c16f82d7113e04264a282e90b2d02c606580090966002406580b1084e20c2058c0090196061c09880b1084e238c16f82d7113e25141d78018816302c400480cb02620c54213896d08ea38a2058c009019604c4088896d08ea032c4c8813112da10140c38d150012119c30385f5002600c4084897e8027264429487b50f72253c1298c630e522b4c567803b0572077c05883170025044610180ef045e037c08841638456058c592859281970ab4004824905da0c5429685ad026217d40ea82510196213c482810f065601c408989cd0602128c0ab81cb03ba0e8c45b430193ee28242728d3505c23172128c27900120b6c16a857711e22a7c6ca807982da01e2065c623049204c400482ed062a16b46f18607078a043c06585ad04a1032e42d81130292371c06680d9144a032c45f41d580120bb434482050b5a378c296862b026217fc30c82171c3a2d142da833d06b60c0422e841d0a36219442d884f09d211d40ea4249855a04c40c3824905b60ddc1d7881a86ef092413c83568493061c098824906ee0ebc427437786ee11d41d7885a86ef0e6430383af10b60ddc43c40318f9e0ad419583ff06ea1e74634836d00e2087443c803105c2375a1ccc3af10e90946202847504a22b4c28f8d428493061c09885f50492282450b8d1d0bfa27da124c13118a2181c124885b021221b21bbc4050a5209462fa8dca849304c4628818704a2181c00485f5049208140ff850b18aa0ddc2db85291b921ca41128a9f0732214c55583c88733106c15b4377947a042453542b78a16169462a85b70a5237242c78729158a137c1ba822505c207844b58379153e1b8c31f8c5c849301c400485f50446084c5c68a9f0a1631542d282491b920adc064caab019213a45174249947a29ac12489c6856f16dc6e4858f158a137c1ba82e1056e17b45fd81e112d61b8a15bc43d05fa18fc199841b06f109460988c510c0e28e40848a66830f002408fc619042e387408f8b448263002409882b7060a061c1f685c3084e26444c6895f10623454241848f081609441bb8af9188a137c6b98399061e2c3a259c42712bd12c62fa850b0b4a12c42c7842706ed12c6213899088cf109c4c6440b8c3616c41b1810f02321922098c009060a0adc0c383ed0b8604c4311840a84a31b746b98250881709e4156884f10f216dc24781e90202112460042b780120c141f6861b056e080c205845f91c6117c230c991131a14a42db88e30bea2b3c39482e1045637dc4a2440b80120adc1018305030e0fb430d830d02620ab42948878856f00242138009060a0adc28f818707da186c2fa830d1322238c4c68d150816117e16b82df128a006444f440b8bde147c285872918aa1694115848b12890f4e4af8449113e0b7c0a4430d8bea0d5c09882ad10f2206c2db8acf0e520b841158df710710ade00485ff087a18d430d82fd06660c8c22e85f3080627ec20582130f9e15d418283990d9a0c540c383ed0b860c3423083d30f6e0ddc15b845189662824242884e86ef253c4c8837712ed0ade1ab8ad3056d0d5e16d82d50aee0064478430d80120bf42ff843d0c6a27ec20582130c360ccc1918640860b186c2ff862b0a5a16b434482ed06ae378c1e0830d0b0e0c14137857087df346453343ed8a5606ca1e0c20503fe00a21b1c32b07fe0ad41768c8906d10d660e7815884af1a6c12b836316ce18fc31d869b0d1214741e0851884af2d9c31f863b0d361a2428e851706b2095a0a1c14305750bfe17e82ff0bda196a063c2fd018e14bc29880d487a704c44c643c9898626ea1e0c35b04ad0d7e3088489099a03421abc5ff0c5614b44fd41dd83ba0dc219cc99908f2266a193cd7111610b4e05c80fd00920b4a188c32706ae17b429884e685a70bfc21e83390b990afe15f84fa8597) (ReplayFast.packedGroup 6 0x6f6438800f094e13dc50f8c131522049c255413981c60a2c0df412b800a00bc071812b0bc210d2095c6cd019a001407180f9005e03ec3cf84a7001e04ac17881fd0472080c3328307088a1b34101800501f61e7c07c84a701c6199418385b3023604e4170800f0516033410081fd03e6180c13c81bd09a21074177829b07890c1e18f833506d20d1c04e42f18402016c0fe823905c21e7c100820303e610ec31f866504da13dc0de8a1f189109b622786b500bd04ae0718279187604ac6308a60825730e409586e70926306c36c87a304360f12095cd450cc6115c1578c33043a04aa0dfc21b0cf500be00280e30f3e1b34145820103fa180c30d802f01ce06fc13680090cca04ec0b0829d06920c1c185819b06d109b60df86cd03fa080400280e301ce186c101828b0c0604e4178826d0bda14f41a4830702c201941b4426d8d9a07f41008139051609b2178c6cd03fa080400280e302720a2c301805b015506fe36681fd04020014071802f01ce0b8430d80f90f3e0a2c1018603037e00243328939053a02ac595805b00e6164422f864d0ef6143c16b89c8853b18ac0398aa0837f1b340fe8201000a038c01780e70c3603e43cf828b019a080c0f98603027206fc153821d04da17b402d853d060e0d241b6846f0a620f6c200426d8c0602aa0dfc47105c2180c22c845b08aa016c6be85c3146606fc19a833c837f11140dec6070c4a1d743ad87390d9231541f7413984420612073c3510366085c2bd85350a6631ec2e2402f8c361b3414581be801b14e42708c7b0b8d00163cf86cd0516033410181fd03e60014057804906de03ec253800f01ce0b8411c802f0c7e18f410d82a70bc2181421d800d0272133c27b83d7037904e622f81390012052c53780730a2a17f4532413984da1112017c6cd000a02bc0fe828b00920f4c05d80bf06de039c11c879f001e129c07d8201040607cc1f984f707ae00bc15385e10c0a04e429785c3037b09b42a04139811a0bc2017c4f70d9a087401740e78afa1b32017c50d02710016366820103fa039c0178d9505d219941d18321053a06f4155800502c10a7636684890247086c1c5402f861200bc1848ca501ce0dbc07d86cd040207f404684350bc6178430281bd05c208e40e5829d024618fc266843b001a13dc21b80090b2510de26682f10d99048e09182aa837b039c366866506420aac31e82f3043606f221ac5710d990c2e0fe86030cca161c185430981ce0dbc07d86cd040607f42388437093a10d418485e10c0a15ac27b85730012199450f814b025a163c2e185768b1f0e1c330457389ee07cc2c782e1047214bc2e185988ad70e4c332430986de1b34145811b054e0874332856b061214c221ac49d086210d4073836f01f61b341008203011a15cc302858f05c2072c14e83f309ee0bc40048c85143e052c49c8d370bee2ad403e88cc8b3309b42c9ca1f029601cc5b98d3685e3088417582f08b1f046c2bec21b054115de0398b730b2915ce366836f0ae30a2c08d875485e313dc178885517ba2ebc61186a918390dbe366828b0c360dbc024875487af00241eb436f86de1b322b6c21b185d0dbe073820103fa0884014848906420d241b745698a720a321f7c569152e0fbc32743f38e9e0fca2b5c3351a5e0eda1dcc3b910f915a65078ae7149d158e1c786e8888b27ac53b8a7b088a286a2b0c3191435035606a85908a630c7c19a836c89d323540d4893887af235450d8a5d139221f41eb8a6e838f00942c0857b09d214c40e343c5982a0f140938c208ab31e74181838d08020da22a0c073143e312a298c3dd070e1002288c5f5162a14443ae452f8b5e10ea0a5c573029622a21f5c60704db09b4383433d87d60272188c3110e0d04e642a8c4882572eb409c812b16523082136c26d15d60cf21c5cd9505d2076206ac38b0139029e43e80d5014d0ef626c83bc8877003421d451b89c2171c006853918f5138602d843a8143028458642f189c20bc2286c50d0255145651f8a19153a29b2057cca7015e19546ca45118622143a135c31104d51436133804889d314d46b3857a81ab29042748a5c805f13641d181a508720c9407380d5005d08ce42e8a3103822302115c22b120d01266438233009231c2282c2d904a5111629084448167103c059830306f5139e55985810c2d130e30584790e0d0a4626f851483b70a440ed44b5899a32b2259c38b092d0ae615c895308f2255a258c79d06d502ce2078a5f0165126e18a80cd0ad9119e3fd84750ff911263ff84790ff909a6411847f105101de2248077109d03562f880d480b309a402c418388fe060a230c62b0bb9111e31f844685f3009417c445f8bea14320edc5fb03b510f62fd8c1887a7099c4eb43c997c21c5a13bc2770f890e5666787aa864f0c9c23f8479115d09b613682df05ae2292136c8ef05b2222a0e3c3130bc615f20d5c1ab072a041c0e3426b8c0e314438340d584d60354061826c878b30e434a8c3281f7099c30c821701f60a9a180c26d0601062630c821703110e8e2f88413082200ba1ccc3310642035419d87a886ef0b5c16d894486b70b6c1abc2d5055a202218bc019062d0cf619e88a305be23b219ec2d705b2222218bc357128a0b5c47143118622229c16b888c86230b6416f88f0861b20f423e89ca86031664011802e83d7)) (q (ReplayFast.packedGroup 6 0xba401b8005001208ec2288302847701dc17480050012075c0d5c471060501de0d5830900ed06ae03b803708a200dc03b8471000a01c462881170fbe157c08282fc80ef01dc3448005001206ac18140778d1200140048071044636cc1814037847611c41158077006e18641758256806f01dc1748689000a002429f8243047a022c2e18036848701dc11d847103af0bac03881570532088a03bc23b08e208ac03b85f916ce18d429586190bfe0fb400a844c80ef002400285f901161a240d5823d0b8614fc01bc10100ee0c445fb8bf31806090c01b82551a2e075a1c0c52915bd08ee169823b091e128c34480050012181c1d183ab0e0d08ee002800904760ba4181c3ab067d08ee0458689000a00242fc81ab047a0e620d5c26f153e08ec5c680230cf503fe07f899f13860c0c0d542cf89a636542c28c6b01223572162c40f099a0e020b5c40f099a0b3c0b5408982fa022416243af839a135c58843a78c5e09bc1748df70746178458f43a384de0ba454f8b8d03790e660808c39184a2f6c5ff824316950bf65fd82fc87230ce41d6438b881a123430d811701a10b160e682c487030f241f941f185d208dc0f882a086e31acc0ab436f83921e02186c2e9153e08dc2f240fb861a03ec23a883e86db17d431283698eba0c5c287407580ea237a1b2c07d11bd0d2e46e82df11290cf632b84fd0a2d0ce603f81aa86270bbc44b4311820201dc000430f860e120c185c30b05ba0b6c440430b91b20b7c448430988e208aa183c30705ba0b6c3fb4307900e0b7c3fc4301910e0b6c44b42ef85be0bba178c99105ba0bc217fc0cb067d0bc66fe899085df0b7446f42d3865e126417f42cf8f5e0fca160c389025e069c1ee83ba853b11ec708405d8c56017214dc335077d0a2e23f8900849f093c4f24279891a1dc2136c3b707020272133c449090a099a135c31915c9099e23e88ba84a735bc503424f849e121423c880e849f204c23e890a84830c644ea423988360e1437f896b032e1aac57a40e384a603cc2e980e284570cbc17f420f8426007a101c56113d508062aa84c90baa169c2a585cf0a4210ac50a41fd849e23ca0ecc47b1965074e2f187a883970cc41d641c7805204ec05c8468837f147c39a41bd83b20b3a077c41b01dd068625883b483130ce423a847f134105d6573842d063227620a2c2d3122d04e626c8060825b2864115899c825714e4096858e8253366c1b640ef87220c4a073c2390cc1038e4d582c11225037e1ff85af18dd0186315869280b317dc6b54025804a13341c883a8801b37541294005800a01c400684a3039e1e040df83ae801b001400680611c06016205fca6d09ca28fa053c93905be2352030c0050ade03bc21386cd1952329c3cf81f303fa037c22f80bf014e0624071806109d23212030c005195203bc36681fd194e037c05f80e300c206243cf80a70ade033421384730889038e1c98028817f0014654879f014e052c2b78061084e117c00680ef0a1631541808727015f01cc029c87100a5029e0308005195215bc004826a80c30014366826700e2186c24a856d0f01003600280ef00e20034516805903a61f6401380250a720ba454f8d95014e01841c880af028215f2057ce0f0c7618f404e826307d2017a030c0611a76055a053c1450af9012635a82628063277c23f89cc801b001465380df0d9a07f407780290062003436680050a721c9c0388ac30a5e156404e8569068e0f741b84031800a329c06f86cd03fa03bc0148539194e00140a28471001a1e7c2b7842708be03343668267195203bc038821b00620a8415382bb0c7e072c30283f3013a0d1c1c68313062a06f40048310801b001465380df0d9a07f41338ca90c5603bc301861b092a045c0ba823901ce02ac2f6800d088e0342018c53904362b0c01883a706960c0c18781c706d900c601280271586146a00fc2390875001665380050cae180c36681fd051600c407181e90ec2073400f848f05d2086c110811b013a0df415383471632177c1b6853109e224dc695817d034100c6366828b000a195c13c80490afa0df401880a705d60902053c27907a60014366809d017e00c41b284d506fa1e7c101845f03fa02bc1078d2f03e60334238848f014e052c09483b7062a04e2094c37d0cae0f8428c81bb143621f446a8a5d0d3e2722053c00907d500c613c83d3000a195c366828b009215f41be809d05c21e7c101845f03fa02bc10782010c0604a40538369069a0f941a78513193218dc01886050256052c0398adc82570b4c13640a78d9a080c13c8005051601242be848f03fa02bc23883d302520df404e80bf01761e7c11082eb06da0f941ef81e104da029a057c12b015d083e00284610d9a080c0fe8657041e09e41e98129047202741be836907ca0f9c1ef84650a2509e62b28004841f1b34101800508c20a2c0fe849907a601240948239013a0df4107426d80121442107c21b04420a9c1b685e107ce0f7c14641bf813a0df41a78370837b052c09cc14913f222e4500820f133904ae269839907461db207dc483061900160028ca6812b18f404a40f989be1942017c63b01290016366800501c600bc174821b14c100be00280f901c61e7c3668201040607f4301802f01f6129c09580090cca04e41708239053a046c1838a6f037a134413685b303f5) (ReplayFast.packedGroup 6 0x59a08ac1f918ea15bc30d8009022a000c016838a857f16bc1c48c9707f2069c2f686ab0eb1030e300862d081e0afc0618d77057a0e82061c6010c5a103c15f80c304de139a14ccb2f000508d668a8990810318ac040421983f2000a0d2c4190795060636485f7098e0a640c04143865208d41b98219034a050c16840c989ee032461341a383120c9c0d181de8583085c30c82fc857f18b4300840f07260af41d08642856f01c424a836e85330a0414c418192fa25a44ad889b09ca060454a42998d921ce454b8549195e173c16e8283085222d213cc54d152e15240c985250a4e109401d80cf0f920c7203bc0050d4e0ae403b805918f2148418c8a05098627ca13ac02304e2084c53a4247848e1102134c1ed07ee023a11ac33b0469094e0f1820683bf077c129405f89a2257402f4267870e0c7c29c841684ab131c6fd8058849b16bc26e8335187e0272125c4dd076637c2121c5df0e3908be1348483090a255a108c9411276168449f41b985aa143a0c7c2110b2d03d620780f4811302241d740eb81d62bfa097c5550c4e155c32e86310a1e1dec0af85a3026a0b0c62d818f03720b8c05040cb8bee2c54065875c80c7133c2d78607162a1c1c3b182570c52018c16085c1025d06fe50e8499037d084611b827483eb0ffc26a83290b1a126466985030a3a12f466183b68197032c28741c386960b741a582db110906fe1c485af03f20ca415f834480c717b429c853b0422018c19685e483530adc64e41678426274208ac1150ca503ae13e805880d30f1c58a4033806601a205bc653037e2c7a040c5330c2d00c629981b2800700240018005006e16243038081006e000c01880050e0e02dc5318479045e28d205bc0eb090a21ca001c1670c46001406580b70102059c15681a908f2000c0e180bd00ee07dc47b40778bea131c02c8c9b0ba2148414483cd00ed070e0b384710bea202c41f84c703ee0d7c3348a971085000e0e180bd038602042fa84c70cd2326c0b381a908f202dc238803103ea000c486822f8c36045c08a82d280072b9418a89c3123a2444132861b06c224d4236800283eb07dc5af8059152e0c542e88289019a1dc451c41c3810202dc0b38471055a18740e1808b03ea0d7c12741f583ee093402c831104cd070e2fa84c70cd206aa0d4c08113be020446480b70bea0db449340b782ce00c400280cb000a253c1178479000a11c411d88e3000a17d412185570c8e01f40d4824b12da07d420680b7131a365c03286ee816f1ed42fa84c70cd2155431485c90a163154303857f062a095413c8977019a37fc1328a3b0322063c2de81c3016d090e002889e847712140028830845f0014040897e83b704f409b819082cf0a6418b410383ee1a9a018c0090062001401b8589006e076c01880810476059c0388005045e040c23885f50aae18c43c081bb141e11fc4ed847f19d6231a0edc031000a00dc2c4833e806300240ed8005010200c4185847f04ad00c6040824303b60b6401840bd842e02f216cc5f50992169c16c890506da22da16cc5f508fe0c641358afb08ea2d7c28f890b0366248a0edc243067e0b7458a88ab0eba076c45b416785b20da416e816686d302040048451067d0c5e004833e85b3001401b898704870014040800904850a6600280ca810302040dbc1cf00e2128c0ab85f9053202f60388222810302041568037017a21ca07dc50710c102f63668081055a0c1c07d8317001217d419f84c708e2326c33481b70fee203c0d586191b8a02f44048507102106de0fb8b5f00b20c542e88dcf0a0506ae43a81b71035020607d831700121b341b483ab060e0b6413783a3191e02740d5808106950da636688310d9a002418b85f50aaa0cfc2e4847d027a04dc4a588931b7a236a07dc317006e00243668369055a0c1c07d8399852e0cfa07dc6cd00120c5c1b482ad0d9a0c1c00485f5067e03ec487846706db07dc0d443698196011419f4317806e002436681c702020c5c2c488b306d20ab413f808b00010da64ac882b09060cfa18bc6cd01961b340e3848f06120ab41af80090bea131c334831686bf0d440d980a30a661f5c6a44317909e211418c826b16be205a184c0090bea0cfc2aa84c70b9219a41848821104609ac57d882d0623147c0d94309890604f409b88d9129236f444842fd889a260c08d41c78932134c30d865306861dbc19080fd0046071c020c4f3013900fe01f804107590b6646d82df112509360fb807d17a902f6300862d133e270c0258315049a02f203acaa900e9009620780248167133405941398c0204e2010c41100410b4e206835e8007000c13c4115822a0d8214ec583087904460028110851711dc1e14093862e032a031c09300c5057616c815c84af0bbc46442438486253a0c1c8df11ae060c46c40f589ae03d404e41db8e72076a12ac4cd030e1844418829d12d9090e4bf818312bd076e18c81da84770a2c49041d78c36046420c80d0835713c41c7834480ef274c23c89dc806f00dc03b8689000a0024169822b08e206aa03bc077006e1a24002800904760ba40eb823d813a0ebc1be8cbf09e2022211dc689006e1d8400280770012075e22881ab8bea0da458a4077806e1a240028009024a0724038860706da11c40eb82b715ae18ec087403780ee0ba40028009006e06ac115403780ee)))) (q (q (ReplayFast.packedGroup 6 0xb432b8009039a1d8470782e1013a010c044806184520182021c4f106fa32fa01ac051005a00d423881e90a7e195c2388069065209a4047804301be07d2034c21908e2134c0018251040e008c13a80fd03a5012e0f484d3081e267c048804a80c3026c5604035806a0ab40168051001217dc29f80690432018418140698cae00240e68e0f01ea2c54044875d02720444287406189a6180432b826f05d20e9c0de80610436000a01ac02d09a618040288009162a1d7439c80350c5e09bc0a382e91b2a0e9c05b87610f4616bc2be8002806b002458a875d00a217dc287835b018d00b6002802d00a21874034822f0c260b6c0fb861d001e00240438059053a147c0d9803480d3002417f806912fe00b403480c900a203540048b150eba1b243b18629067e036c16b80ef1b2a056c389895f15b625da06dc8d901b62372077c93b127e036e5748133134d03560048823104e031c58a840709c6036a064c06905ea002414888e2818f201c40f82d7067d01a6016805100120ab40638103101a204419f828300d1031e028800905ea040c1ab833e805b00b402885f70192031c31080d51ac203bc1898897105215542e481f903b60d944a640ef801217dc2428307104e138c26381f90b2a19a400185b503e6028c54b882c81ab031c31080c9005a0144004861d0bee0ab418380d5049e204440984e3098e165433485b503f2028c00181ef102d035615684710c0200240fb8925010e016418a80cd053a147c16687710bc617a42f882a901aa085c43540d5842e0982063c0c9005a014400480ef01aa043406388dd10fe181c27181c119250436189833e818f0324004805101de031c19f40ef855a0356183833e8193014430e84db019211c406a824f081a1dbc155809101ca043418a80510c3a093c004832107a20e9c07740d58192014406a847109b600246b0840d0ede0aac04880e5062a0c841e883a713220f5416b8075090a207a06ac47100120b6c0fb89250936021a064c00901922c5419f875d0e72238c0288009055a0d5c6e281aa8193136c01686010012035413782e91b2a00640b68b150eba1ce419f80c90c3610346f4805d0a3e03dc6f2854681930144004819909ee1e8c5d48bfb000e16d4131863b05e615f40ca80c9048a2f7206ac009052100b620784cd005a11c4048899f00a214fc06a804b8096008c1038a1d0005037610b8da681ab00b423889c3062a0144004861d05ea037412780d501de0436403848511bd03be156835707aa206206ec02d08e2270c18a80510012249406e848512fd037611d8828805b0144004802d01ba0c0c0df83a6805b0144004853f01ba000c0f9802d1bb61814103802301fa175c1d640dd80a2002417a833f06ee0d5c47140d5899a032e2b1809c80ef13ec1a380ee80db0fd40144051800a01b402882fb039e032c06a847100ee1354052c0030442029203bc1cf0cae145c4c583db00ee066c3c040cb80a2073c32b84cb01aa11c428b84f1013902960d4835880ef073c19e406383ee021a028c06d00a2018c2388077014a186c08b8b4700e203440eb809d097e04141a68003066a0daa052c07708e2029403880571b2901de23880090182157419382b9014a0b7c0fb8dc500ee08b449281df062a0afa060c61b022e118c27a809c814b0eac00485f70aba0c9c15c818903ee142c2ab84c900b2068c69f86590b4e147c3b2867104f20e7403b406380a201b40048b1500c60cfc1d5830b04ae070c137817b159a25d2031c00900c605ec181406380122c543b186290eb631543ae87470e721c341818dc504de060454b848b03e6000c19f806305e10146036853f022a035423880cb00a20ba46ca8d3b00ae0a84109821d0182000a028c53f022a01b406a80cb09ee1884238811d0bee0eac08680dd09020abc038850b0aaa34d42ca86d300ae1c842e48051119225944a0850712e1014612d847912c624f43d6889302be1d141728b9f079e197c02880a50319043627b850f0a161dec390810d11922454475850712150436238811d08f2053444188e9121205745b1807102be168c3a282e305ca015c5cf8403079e01440f6829917a5037623880090bee07dc63c808700b20c54066829d0a3e173c16685e3021a2324038815501ba290c4dc85071455043623882cd0bc611e4038815501ba26940868a210b4622f206ec217058e1aec2bc40cb88e214fc1628a9f01960f6400140579a76055c02b815481ab01b405640cb9bb6094a056c0090195021e2fb825480db049407681c9010e11c4056861b022e059c1b7815300da037409d802901aa0342056c471039200242fb855d057201c416d81f702b2033412a4087856e002458a875d0e261b2439c81c901da047419f8087015a05fc0d884810306237426e820a83630a041418b1682ff23ec42f855111fa102406dc26f123502b627b8009162a1d7438986c90c0e072408e8103094a0abc24086d317522b04372825b05c20b9c56b81ad036218f46498c17042225c44ab80ad12e9021e004833f162a1d6c38d875d0c0e05fc17a80750522154444e831b05a60abc46d86d50d5a139466e808701b50b4e16a82830d5a23a2148c377067d06461ff84d50b5e0ed406f837500f6319c148819084330d0c57780fd0046081c10c40e78c3214cc13a80e682070b6c081416784e2) (q (ReplayFast.packedGroup 6 0x25404d4023816e287c01182e10bee143c3bd803f90e2193a011c0b7000a00bc04a8022804f0014013820f0f7e0a8400e82928047009c10782a10236008c00f40278bee131c33485ed0a3e2fec00e8293062a1c8c2a54025803600ec266802d004a0ba40658027015a041c4cf83ad06ce17dc287877b05c20bac3d3808c804b006c01d84cd013600942668005007e2a7c6ca8173046e1e8c017824917f601bc1988049071e1e7465b404980920d1201fc025005e02b404b82a0804b103c31586010c32085c6e28533057a00940408ddb0446180401f403b81be00b400d803b00b60ba431584db0c020bac0708be102fa02ec3ab40eb8e4e16fa070c2eb162607ea02dc05b01bf0ca4126405b89b6026c01d85f70aaa18a402d409797f6083a02dc09d00b636543d1809717f60394070818e80b7027450f805b01be084c02f809717f6083c31d82f30376038407284c508e2142453740e581ee0cc43e640e1871a0c8424b405f89b6332408d801d0826017a06fc4db05421efc664801d00bf38143e6405b8c32085c226898302360106299809d0b820d5201dc05f0bee143c285877b1a7e00ec0d782f509b60104061816f00b60b84207862b0c0202741c7834509be1ad414687ab0c0a193a01dc2e105ea18ac30c82170a662d4412e803109b6001402080cf02b616d401d82c30bfa26aa02fc4db0136136c056804105422fec061816f00bd036e247808e81ab085c6d382c90899033e10b876b0bda33543d183f2819317141f483e306f2257408d82ba8173001405c4083882610bc218850101063552063c32903f2103c19a83f3032e09b204fc5af07060fec1dd40438086027203bc97914ae26dc48f8521013d017e109802900be0c8403b40c381ee072a05cc48703d2071a056c7a3004d029e1d6840f099a357c0728029070a08e41a2837b04961aac1db409b891210343088091064218cc08c83d080430084262833701ee0b4204cc1b3014607ac29987d6811b21bc343885c802f085c30c801700de0cc453a82230be23762019c2730172037200dc01b0066073c0028087824a01c425181b703520562042c4cb09e236140ce406d8856360c2028c6480670014019879f00d300b429140658972251c16e88a8809b013447282d7128d013616d82d511e500ce00d804f0a7e0134002879f006501661128073050e29f2027c071000a0adc5a384950182075c04e8105069a3534032836a806700b450d8a7b132a14842fb8871148211cc019404d80e2001430c80bd013a02dc1a7821501321ddc09440478bee09ac4a840458bee108a01ec52101d500ce2028dc301e500ae2fb84c9098e169c38a89951a9e286a00dc2fb0035009e26680408037006c016811d0562156c3368027005602b408e803d0b8601cc0fc807107b20ca450f84f7187a00cc5d8403d89b203c419a849f028500ae076801b01e2023401380e1019a02b4016811d0562156c336802b0b8601cc038809b007a287c27b8046807b02b405380448057038407880ad0c32085c6e280690b0205ac50f84f700e202f4393802b0ace15e42cf82c6804f006c076802d004e16bc26c85f7007a07e424f807106520cd40d0403d8b5e18ac07080f1015a18046e28069010e030c0a5812b010a287c285845d01020dd462a87210d82100c25782e1141a2922013c0ed003603c4056802d01c200f424f80710136013c50f8059093e01c402b8d9508d618ac07080f1015a1804013863f041e0134175837080b31044219869c809b127c03880571b2a11ac07080f1015a1efc1508141004e18f41794027829601c424f800504920aac013831500da07cc561804c809f127c12c82c5004e0c3201ec46b0ce1006e1f8801b015a00b408e82b10ab619b4076849f00e22d1c4cf815902aa13dc50f808b007a170c0398047976208c45ef403d85d600f41a78cba80370fc405680ed005a127c038899f00ae3654045814b016e127c4cf807102aa044c5a380050a7e287c02381f30036081c02d802703c6013418a82d1027e112a026c5f70992169c2a585cb00b22bcc2ca401b80e2127c00d804d0d39011e05b899f009e016c03682d1166a18fc09f81a704c6011c1ee836a80db0c8403640b78a6619c2056c4a11949026e0b38361069200a2043c0f10c020c94219845d073e0372042c085077901a60b3836106a60e8202cc46d18da3702028c5f70992169c54b8087131d01162fb84c7193613242d38071000a09640c38213062a088c0f9854b0ba21484144898e806b17dc01a8ae51265010620783f2807726f44c0825f058500d62fb892515ca263a016c00500d200d4028802d08e207a418785f7013600ec156813d026e120c46c889112aa155409a85c91276381c0c5403b805a01a423881e9006a014418786570076011418484d507fe0104289403b805a01a423881e9006a014404d830f0c4200242fb8555098e175401d8811169620342038087085609f42a18672807717dc26485a7007600240fb8925010e016454b84250a3e06cc426409b80d211c401a802d00a2023c02282ad006a01a4028802d08e2023c02281e9061e00ea047c6570c361054324837f007900ee2fb84c90b4e002430e890f08ce07dc492808700b22a5c01d8425019e149429382770f161e1c260831d042e1abc1ce807d011608345eb4069815a) (ReplayFast.packedGroup 6 0x383c2fb850b1a7e131c64d85550baa07a4238801111e607dc69c81311339004632b809d0ec20b840f48471039a2d740c9815b03ee021448f813115ce241a006c79f00360014016899500220034016801b00421e7c00b40219b42186c1d1400d8f3e00b400d800d000a0042006c79f005a001c32b801b000a17dc01180291b8a131c64d8021001a00c42fb84c7193615542ea802500da15140c9883b11520a2c4d5400d805a00142fb84c71936008400d8031001a018c0124029800a006c011879f000e195c016802b005e00a450d402f8c36123c04781e6805700b400280070f3e008c00d86570bee155426385c919360084014848f011e00ac4ca88d5007e24e40fb803b0402064c18a8421032226da015c5f70aaa172401a805100ee0c5443484070056011c0c888a08057183401e4029804a00a40a2803e805301440fb800c804b20cc450828b12dd0036256800c8047006c003879f000a00b424c82cf132a005e2fb84c7193624e40fb8193139100360798176801725840c9899c800f0034005800700360014016879f004a30dc00c85f7098e326c2aa85d5000a008400b802908e2008a014c42d18560c646e88d38802f005c10b800500662aec3d08222804b286c01288770a4218344ca82850089009650d80410e460142010c961133a1914483400d8016001c00d802d001a00845838dc5000a034c08085f70a1e1554285872f0baa16940128023160e371430c835f04ea08fc5fa812d01e609040a44025800a034c10b8471094e06cc05185ed19aa166c2da87d70dc607840148175025a29fa010c0050f3e034c017400d8016001c00d802d001a00143cf80d3020217dc00bc0170042008e1af800e8043005c6e2861906be09d411f8bf5058204b417080e2802f085c25387270366028c1a8853719aa171408c86bb18f601bc27c400d80360014016879f01a604042e18073001a0ee4600400d805a006c3cf80730b86001408080d308e2286c01f8c028017003400b81af000e006c002802d0f3e002c1dc80228017001c006879f005a006c00285f70aaa18a4018800b004221445008a0b026604dc4d3402196fe2652005c007001a005c3cf802d000a006c2fb802500160c54015820100422652005ca9f046e0ba426e85af04ce002c14d402594360094020c3b9007f26542fb84c7193615542ea802b0a8a34e200bc00d000e006c01680170f3e00fc1748095019500fe00280d3082a00fc26783890eb20ea43d88066807f0014018802f8e4600ea00bc00700360034016879f002e0014069802e807717dc028820114360c64641402f8bee15542ea8a1b077205d200bc0310c36079c2d7800501a617dc287877b005e0b8432685b5002d00be2d7800501a6005c2e383dd07c602541dd40258bee131c64d80250aaa1754028807715ce3384010c1f70c25005e2fb8a1b02a215542638375132a189c64d80251a26219c48f81f701ad0036003800d00361e7c016800f000a008a006c01b000e1e7c00b800d05ea00b400780050712039c15f83150055005e016801b000e1e7c253800501a60404007801717e2008407982328043214450581c11171005e00d81d0801b001c00d879f094e003c002802d0bee005c27b8a1f0042307c006800f0047080c015400d84f613742aa85d50bb2189c006885113f2049c3078452801b082c006813310cd00860dd879f001e287c2fb8026802f1e7c253800f000a005608080d309ee287c5fe40078f3e00b40038015153e371402c4015800e006c01680150042005c01181f9004100a6536887b1a0632cc4694023803600b42fb80730aaa143c314877b015e103c2c58b4306ea2c8c536887b147e02fc0ec88d2802f00840fc861909b2001413a8329002e092401985008043008401185f700e6143c3bd80af005e12242068005012a075c0da8862804702642fb850f0ef6008450f82170c3214fc011809505c219442da85790af60ff466a834f14ea0bdc31c40238e4e186413a8217000a005c19d8029040e00cc111843906ce0a4a010c005072202cc37180d5067203fc2fb80730a1e12241b3877b03a21e9c437839b10b900560168007003617dc26d850f0ef60054010802303f202ba011c0c70b15008601181f90c32136c13a80210106357c19487270f9a00cc01440238c0218b420782bd03f20ca40534015800e00b42fb850f0ef6006c00a802300e602bc30d840d09120394123827104260a8c017c2e10c99008e03985f70a1e1dec26d860105f2030c011861b09121854123832104e2084c2ba82a309520b8407c4023818602b403985f700460b844388adc8047103c1508bfb042600a419084b301390056003801b002a0264075805f01b9005626d8099042e03240674007803600b401d802309b216bc0df801505d236546e28d3b000e2fec1318329034e0f741da4027935a29ba012c981125207dc25d4015837e005417080b703f217dc6998a1f007d005600a85af09b20ca40fc8026802b18ac3008619042e14cc22680410029008e012803b003600b42fb802304de0ba46ca8d3b005e2fec3ba8007054a143c50f82630c0a1dec3e04023804a00ec00d802d0092016c011840d0c3618ac30083950912075c06882950d66017429c809100de0cc431f813f051e171c6a98c1080b700c40114049805a006c01d80250046))) (q (q (ReplayFast.packedGroup 5 0xe044db4019801e002c1d28491001a13fc0038cbd1312233400c8a11091e00bc04789c114a2057c20380d9125e1fac3f680550a0a2614576813509d613b4113813d0141006617d80b8802b351c00c401192a2265c4f388f913d2097c0ee400b801e0094009800b039e021a005c0130cae004400584d70d1a005411e40118bfe007a005c79f14d20034438800b0042290443e899514f6286c4e48a7d080a1b8412f816880171e7c1768689062a07cc0918a690aaa17542ab865901a6002c6c1801080330ffc15a85b10656075463740158bfe051c2d683a2801f0054014801b09de003a00ac01b00460064007879f002a009a00cc07505de00641804015802a11cc18b40278012009c074833e804f01d417783011b2a2a7c03c83a28047006c0038a628037006c00780090046186c18280291b42009c303802b12be024c5c7402b8c0e0ab41ad8b8f109d009e014861b0bfe07e4206832f195a12d41ae8489006e185431b807f03ae0a7a011c00f0036009c011802b12d900666ca8a9f00f20062015c00908f213945d485b5046a0bb4344812106660c8c10d81f11585009e2ff86190e4e351c21f82170a56387401380368047003c156801b0f3e181c004802305b600ac42d801508e61c1a015c0090985008e4888607001217d423c84e50c4a2b045d48c93192a1d7412d81ad01520cfc0dc82dd0389006e007801b0052001c0b8401b801e0024003892d130e0b6c2618a34801f003c3cf8a6e801f003c3cf8994801f003c3cf802307da003c00d8029892a013c060838a80371e7c0078023060a17ec010804d0035009e06e82a3078200e406286b2803f186421f82170a56387401c82a8801f1e7c4ca80250f3e003c00f8619017a1c9c10b82b30781007e2fd86a5003e01cc287877b0736290200fc07105da1a2429685ad06660c8c0ff83c10226007c6ca830d02da02ec50f8057029e11c40dd8026802b127c084822b19721c9c05a852b03fe042a007c5fb0052003c1d1804d023e006a007c5ff0c560bb4344852d0b5a0ccc19181ff021e003c00f8619042e0d02007c4a7001e3654186816d002900a619782ed074601340148619087e16a410b852b0c6a2d42014c5fb0a1634fc26485ab0a1e1dec03988710736192c0298913147e26ac26f84cd02c500963cf8023800e29da00ec2ad1131006e53d893914fa0084039852915be272200bccc9003a067a008c06500490036639804d05d21d846fc88a0800f001c3cf800500d1001e0038657000a00b42fb879f001a07343b084d71c1e0b8428585571a7e191c00880cd0dd6067c03d815b132a0a145ae81fc802300144ca8657039a) (ReplayFast.packedGroup 4 0x6431a85530a9e27ec05583c10be2105c1cb81608033043c0bc8018802b002c00680030012187409183ab002a005e30381450e0d0056007800b001a004c008c003165e00240038589067e00440e3801f020222cc241827f000100462fa800703ca048c165847d01f62002006c00f002e010c008800d001e005c02180150023005c00780db000e162400581e50042007c4598297080a0044104801c8043002c00b800f003712640254017801e195c00b868d002e003c00a800f001a005e00b800b001e195c00480070c0e006c0e681e91c1e11c405887068037001c303841f001217d427f85891166006c19f81e50906186c41587930f2a200443081e7080e20dc12f812e802f003c26a86570016002401085ff0b62051c01181cd074a24dc00b82430bd60a9c10f81848047003c010800d0042005400740218016003c0048007003e00840f4876108e20b840304021800e006c05c81e4803f12dc4ac401b800e162432b800908860e641ff84d50b1a07d404f84fc803309cc0d2401181e6215a006c48f0815002e00786570016110c248800d074a00642478013005e0fb4182808f14d20ec403985c306c6034c0808c010036022c000801111a222b413288d2802301cc00f807d132e057c008401f903a059409e8134803701cc52d8a57123e)) (q (ReplayFast.packedGroup 2 0xbec0e7812500d6128c0524001801e195c0068001039a010c70780888003003c00880db0016003400080030012187409183ab002d0006007800b001a00440098003165e002400385890c0e006c00f810111660004383848304fd0046005800d0006003c00885ff040a07fc00a861b0172079c080848f060a) (ReplayFast.packedGroup 0 0x1400780010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25912 : (runProg 6 (evenMask 217) (s25912,get4 s25912 0) p25912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25912 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z5766,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z2080 u72 72) u120 120),Z7169,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,(R Z4927 u86 86),Z269,Z269⟩,⟨(R u28 Z1299 28),Z5890,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2255,Z3388⟩,⟨⟨Z489,(R Z5271 u86 86),Z489,Z489⟩,⟨(R u65 Z1689 65),Z6300,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459,Z3665⟩,⟨⟨Z653,Z5401,Z653,Z653⟩,⟨Z1899,Z6734,Z1899,Z1899⟩,Z2665,Z3974⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5791,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2138,(R Z7484 u116 116),Z2138,Z2138⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z336 7),Z4950,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u91 Z1388 91) u92 92),Z6028,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,Z2284,Z3456⟩,⟨⟨Z548,(R Z5292 u86 86),Z548,Z548⟩,⟨(R u100 Z1740 100),Z6416,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨(R Z702 u94 94),Z5552,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1928,Z6789,Z1928,Z1928⟩,Z2764,Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4853,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5814 u56 56) u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2188,Z7822,Z2188,Z2188⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z424 65),Z5027,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),Z6120,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2342,Z3527⟩,⟨⟨Z573,Z5333,Z573,Z573⟩,⟨(R Z1788 u36 36),Z6492,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2563,Z3799⟩,⟨⟨Z771,Z5575,Z771,Z771⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,Z2863,Z4406⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨(R u57 Z1245 57),Z5839,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2230,Z3323⟩,⟨⟨Z470,(R Z5202 u86 86),Z470,Z470⟩,⟨Z1553,Z6220,Z1553,Z1553⟩,Z2402,Z3594⟩,⟨⟨Z612,Z5380,Z612,Z612⟩,⟨(R u100 Z1853 100),Z6664,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2614,Z3861⟩,⟨⟨(R u1 Z830 1),Z5736,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2018 71),Z7038,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121),(R (R Z4662 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4770 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5771 u56 56) u120 120),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u57 Z2095 57),Z7198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4931 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1313,Z5934,Z1313,Z1313⟩,(R u100 Z2270 100),Z3422⟩,⟨⟨Z493,(R Z5277 u86 86),Z493,Z493⟩,⟨(R u65 Z1698 65),Z6328,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2477 u46 46) u64 64),Z3690⟩,⟨⟨Z664,Z5406,Z664,Z664⟩,⟨Z1905,Z6744,Z1905,Z1905⟩,Z2719,Z4010⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1027,Z5796,Z1027,Z1027⟩,⟨(R Z2159 u46 46),Z7612,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u7 Z343 7),Z4977,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6040,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,Z2295,Z3472⟩,⟨⟨Z553,(R Z5296 u86 86),Z553,Z553⟩,⟨(R u100 Z1749 100),Z6436,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2518 57),Z3739⟩,⟨⟨(R u7 Z710 7),(R (R Z5556 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1955,Z6866,Z1955,Z1955⟩,Z2770,Z4258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5821,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2198,(R Z7849 u116 116),Z2198,Z2198⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z431 65),(R (R Z5039 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z6148,Z1485,Z1485⟩,Z2347,Z3563⟩,⟨⟨Z579,Z5363,Z579,Z579⟩,⟨(R u100 Z1793 100),Z6588,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2582 u54 54),Z3805⟩,⟨⟨(R u96 Z796 96),(R (R Z5584 u56 56) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2877 u87 87) u127 127),Z4569⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4883,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u121 Z1268 121),Z5845,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2238,Z3352⟩,⟨⟨Z477,(R Z5226 u86 86),Z477,Z477⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6236,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u63 Z2413 63),Z3611⟩,⟨⟨Z623,Z5385,Z623,Z623⟩,⟨(R (R u100 Z1865 100) u116 116),Z6680,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2621,Z3873⟩,⟨⟨(R u65 Z849 65),Z5748,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z7048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2959 121),(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4776 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z5777,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2117 121),Z7275,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z305 7),Z4942,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1339 u94 94),Z5968,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2274,Z3428⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5282 u56 56) u86 86) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1704 65),(R Z6344 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2493,Z3707⟩,⟨⟨(R Z678 u46 46),(R (R Z5412 u56 56) u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1914,Z6750,Z1914,Z1914⟩,(R (R Z2741 u54 54) u61 61),Z4022⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4796 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5800,Z1046,Z1046⟩,⟨Z2166,Z7627,Z2166,Z2166⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z395 1),Z5014,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z6080,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,(R (R Z2318 u46 46) u61 61),Z3501⟩,⟨⟨Z557,(R (R (R Z5304 u56 56) u86 86) u120 120),Z557,Z557⟩,⟨(R u100 Z1753 100),Z6460,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨(R u7 Z719 7),Z5561,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1962,Z6882,Z1962,Z1962⟩,(R u126 Z2815 126),Z4282⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5826,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2210,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z450,Z5049,Z450,Z450⟩,⟨(R Z1497 u94 94),Z6176,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u126 Z2384 126),Z3570⟩,⟨⟨Z594,Z5371,Z594,Z594⟩,⟨(R u100 Z1799 100),Z6620,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2596,Z3833⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5718,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u7 Z1995 7),(R Z6915 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57),Z4594⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4890,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2242,Z3359⟩,⟨⟨Z481,(R (R (R Z5232 u56 56) u86 86) u120 120),Z481,Z481⟩,⟨(R u96 (R u88 Z1652 88) 96),Z6260,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,Z2429,Z3642⟩,⟨⟨Z635,Z5390,Z635,Z635⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6704 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2633,Z3877⟩,⟨⟨(R u65 Z856 65),Z5755,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2045,Z7078,Z2045,Z2045⟩,(R u121 Z2963 121),(R (R Z4698 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4780 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),Z5784,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2125 121),Z7392,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z317 7),Z4946,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1384 91),Z6008,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u100 Z2279 100),Z3446⟩,⟨⟨(R u91 Z535 91),(R Z5287 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1729,Z6384,Z1729,Z1729⟩,Z2504,Z3715⟩,⟨⟨Z685,Z5542,Z685,Z685⟩,⟨(R Z1922 u69 69),Z6760,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2755,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4823 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R Z5808 u56 56) u120 120),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z2183,(R Z7683 u116 116),Z2183,Z2183⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,Z6100,Z1458,Z1458⟩,Z2323,Z3519⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5310 u56 56) u86 86) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1758,Z6476,Z1758,Z1758⟩,(R u121 Z2550 121),Z3776⟩,⟨⟨(R u7 Z725 7),Z5567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1973,Z6887,Z1973,Z1973⟩,(R u63 Z2839 63),(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4871,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2222,Z3317⟩,⟨⟨Z459,(R Z5198 u86 86),Z459,Z459⟩,⟨(R u62 Z1510 62),Z6200,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2391 126),Z3585⟩,⟨⟨(R Z598 u92 92),Z5376,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1845 100),Z6644,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2610 u116 116),Z3854⟩,⟨⟨(R u1 Z823 1),Z5730,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z7031,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2950 121),Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4898 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,(R (R Z5863 u56 56) u120 120),Z1288,Z1288⟩,Z2248,Z3382⟩,⟨⟨Z485,(R Z5266 u86 86),Z485,Z485⟩,⟨(R u1 Z1666 1),Z6284,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2451 u79 79) u127 127),Z3649⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5395,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1888,Z6713,Z1888,Z1888⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨(R Z885 u20 20),Z5759,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z2057 100),Z7155,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u62 (R u57 Z2971 57) 62),Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4748 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z5768,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,(R Z7172 u116 116),Z2083,Z2083⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z291,(R Z4928 u86 86),Z291,Z291⟩,⟨(R u28 Z1300 28),Z5898,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2258,Z3390⟩,⟨⟨Z490,(R Z5273 u86 86),Z490,Z490⟩,⟨(R u65 Z1692 65),Z6304,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2463,Z3670⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨Z1900,Z6736,Z1900,Z1900⟩,Z2668,Z3986⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5792,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2145,(R Z7486 u116 116),Z2145,Z2145⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z338 7),Z4973,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u91 Z1389 91) u92 92),Z6029,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R u100 Z2286 100),Z3458⟩,⟨⟨(R u28 Z549 28),(R Z5293 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1741 100),Z6424,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨(R Z703 u94 94),Z5553,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6790,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2766,Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5818,Z1082,Z1082⟩,⟨Z2189,Z7827,Z2189,Z2189⟩,(R u63 Z3228 63)⟩,⟨⟨(R u65 Z427 65),Z5031,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),Z6124,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2344,Z3531⟩,⟨⟨Z574,Z5334,Z574,Z574⟩,⟨(R Z1790 u36 36),Z6576,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2570,Z3800⟩,⟨⟨Z773,Z5577,Z773,Z773⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2873 u87 87) u120 120) u127 127),Z4414⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4879,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1254 57),(R (R Z5840 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2233,Z3326⟩,⟨⟨Z472,(R (R (R Z5205 u56 56) u86 86) u120 120),Z472,Z472⟩,⟨(R u63 Z1568 63),Z6224,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u63 Z2404 63),Z3596⟩,⟨⟨Z615,Z5382,Z615,Z615⟩,⟨(R u100 Z1855 100),(R Z6668 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2616,Z3863⟩,⟨⟨(R u65 Z843 65),(R (R Z5740 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),Z7039,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4773 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2099 57),Z7199,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z4933 u86 86),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1322,Z5942,Z1322,Z1322⟩,Z2271,Z3424⟩,⟨⟨(R Z514 u27 27),(R Z5278 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1700 65),Z6332,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2485,Z3691⟩,⟨⟨(R Z675 u46 46),Z5408,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1908,Z6747,Z1908,Z1908⟩,Z2735,Z4011⟩⟩,⟨⟨⟨Z35,Z4793,Z35,Z35⟩,⟨Z1032,Z5797,Z1032,Z1032⟩,⟨(R Z2161 u46 46),Z7615,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z387,(R (R Z5009 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1393 91),Z6044,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2310,Z3491⟩,⟨⟨(R u28 Z554 28),(R Z5299 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1750 100),Z6440,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨(R u7 Z713 7),Z5557,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1956,Z6878,Z1956,Z1956⟩,Z2771,Z4274⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5823,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2200,Z7850,Z2200,Z2200⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z436,(R (R Z5044 u56 56) u120 120),Z436,Z436⟩,⟨Z1487,Z6152,Z1487,Z1487⟩,(R u126 Z2377 126),Z3564⟩,⟨⟨Z581,Z5364,Z581,Z581⟩,⟨(R u100 Z1794 100),Z6592,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2585 u54 54),Z3806⟩,⟨⟨Z797,Z5708,Z797,Z797⟩,⟨(R u7 Z1990 7),Z6898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57),(R (R Z4578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4884,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1270 121),(R (R Z5847 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2239,Z3353⟩,⟨⟨Z478,(R Z5228 u86 86),Z478,Z478⟩,⟨(R u96 (R u88 Z1640 88) 96),Z6240,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,(R u63 Z2415 63),Z3613⟩,⟨⟨Z625,Z5386,Z625,Z625⟩,⟨(R u100 Z1866 100),(R Z6684 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2623,Z3874⟩,⟨⟨(R u65 Z851 65),(R (R Z5750 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2024,Z7049,Z2024,Z2024⟩,(R u121 Z2960 121),Z4685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R (R Z5780 u56 56) u120 120),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u121 Z2119 121),Z7287,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z306 7),Z4943,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5972,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u100 Z2276 100),Z3441⟩,⟨⟨(R u91 Z522 91),(R Z5283 u86 86),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1706,Z6348,Z1706,Z1706⟩,Z2501,Z3708⟩,⟨⟨Z679,Z5413,Z679,Z679⟩,⟨(R Z1919 u69 69),Z6752,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2743 u54 54) u61 61),Z4025⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5803,Z1047,Z1047⟩,⟨Z2171,(R Z7628 u116 116),Z2171,Z2171⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,(R (R Z2319 u46 46) u61 61),Z3503⟩,⟨⟨(R u28 Z558 28),(R Z5305 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1754 100),Z6464,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2544 121),Z3762⟩,⟨⟨(R u7 Z720 7),Z5562,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1969,Z6884,Z1969,Z1969⟩,(R (R Z2821 u86 86) u120 120),Z4294⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5828,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2212,(R u126 Z3302 126)⟩,⟨⟨Z452,Z5052,Z452,Z452⟩,⟨(R Z1498 u94 94),Z6180,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u126 Z2386 126),Z3581⟩,⟨⟨(R Z595 u92 92),Z5373,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1805,Z6628,Z1805,Z1805⟩,Z2605,Z3835⟩,⟨⟨Z811,Z5720,Z811,Z811⟩,⟨(R u7 Z1996 7),Z6929,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57),Z4602⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4891 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5857 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2243,Z3373⟩,⟨⟨Z482,(R Z5233 u86 86),Z482,Z482⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6268,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2432,Z3644⟩,⟨⟨Z644,Z5391,Z644,Z644⟩,⟨(R (R u100 Z1870 100) u116 116),Z6705,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2655,Z3878⟩,⟨⟨Z864,Z5756,Z864,Z864⟩,⟨(R Z2052 u36 36),(R Z7093 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2964 121),(R (R Z4699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4781 u56 56) u86 86) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5786 u56 56) u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u121 Z2126 121),(R Z7393 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u71 Z329 71),Z4947,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1385 91),Z6016,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2281,Z3447⟩,⟨⟨(R Z541 u79 79),(R Z5288 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1732,Z6392,Z1732,Z1732⟩,Z2505,Z3716⟩,⟨⟨Z689,Z5544,Z689,Z689⟩,⟨(R Z1923 u69 69),Z6761,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2757,Z4042⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z5809,(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨Z2185,(R Z7792 u116 116),Z2185,Z2185⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z418 65),Z5022,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,Z6104,Z1459,Z1459⟩,Z2325,Z3521⟩,⟨⟨Z564,Z5330,Z564,Z564⟩,⟨Z1763,Z6480,Z1763,Z1763⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨Z758,(R (R Z5569 u56 56) u120 120),Z758,Z758⟩,⟨Z1974,Z6888,Z1974,Z1974⟩,(R u63 Z2840 63),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4873 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z5833,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2224,Z3318⟩,⟨⟨Z461,(R Z5199 u86 86),Z461,Z461⟩,⟨(R u62 Z1518 62),Z6208,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u126 Z2393 126),Z3586⟩,⟨⟨Z599,Z5377,Z599,Z599⟩,⟨(R u100 Z1846 100),Z6652,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2611,Z3858⟩,⟨⟨(R u1 Z825 1),Z5732,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),(R Z7032 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2951 121),(R (R Z4637 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4899,Z247,Z247⟩,⟨(R u28 Z1289 28),(R (R Z5866 u56 56) u120 120),(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2249,Z3384⟩,⟨⟨Z486,(R Z5268 u86 86),Z486,Z486⟩,⟨(R u1 Z1672 1),(R Z6288 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2452 u79 79) u127 127),Z3651⟩,⟨⟨(R Z650 u69 69),Z5397,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1893,Z6714,Z1893,Z1893⟩,(R Z2662 u116 116),Z3882⟩,⟨⟨(R Z887 u20 20),Z5761,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2058,Z7160,Z2058,Z2058⟩,(R u62 (R u57 Z2972 57) 62),Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4749,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5769,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2086 57),Z7173,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R Z4929 u86 86),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R u28 Z1302 28),Z5918,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2261,Z3412⟩,⟨⟨Z491,(R (R (R Z5274 u56 56) u86 86) u120 120),Z491,Z491⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2472,Z3675⟩,⟨⟨Z657,Z5404,Z657,Z657⟩,⟨Z1902,Z6739,Z1902,Z1902⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4790,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5793 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2151,(R Z7562 u116 116),Z2151,Z2151⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z339 7),Z4975,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u91 Z1390 91) u92 92),Z6030,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u100 Z2288 100),Z3469⟩,⟨⟨Z551,(R Z5294 u86 86),Z551,Z551⟩,⟨Z1743,Z6428,Z1743,Z1743⟩,(R u57 Z2515 57),Z3737⟩,⟨⟨(R Z704 u94 94),Z5554,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1951,(R Z6791 u116 116),Z1951,Z1951⟩,Z2767,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4856 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1093,Z5819,Z1093,Z1093⟩,⟨Z2194,Z7839,Z2194,Z2194⟩,(R u63 Z3229 63)⟩,⟨⟨(R u65 Z428 65),Z5032,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),Z6136,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2345,Z3534⟩,⟨⟨Z576,(R (R Z5337 u56 56) u120 120),Z576,Z576⟩,⟨Z1791,Z6580,Z1791,Z1791⟩,Z2576,Z3801⟩,⟨⟨(R Z779 u32 32),(R (R Z5578 u56 56) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2875 u87 87) u120 120) u127 127),Z4554⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4880 u56 56) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1256 u27 27),Z5841,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2236,Z3328⟩,⟨⟨Z473,(R Z5206 u86 86),Z473,Z473⟩,⟨(R u63 Z1569 63),(R Z6228 u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u63 Z2407 63),Z3606⟩,⟨⟨Z618,Z5383,Z618,Z618⟩,⟨(R u100 Z1857 100),Z6672,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2619,Z3866⟩,⟨⟨(R u65 Z845 65),(R (R Z5744 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z7041,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2957 121),(R (R Z4681 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4774 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5775,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u121 Z2112 121),(R Z7200 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R (R Z4934 u56 56) u86 86) u120 120),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5950,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2272,Z3425⟩,⟨⟨Z515,(R Z5280 u86 86),Z515,Z515⟩,⟨(R u65 Z1701 65),Z6336,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2487,Z3694⟩,⟨⟨(R Z676 u46 46),(R (R Z5409 u56 56) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1909,Z6748,Z1909,Z1909⟩,Z2738,Z4014⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5798,Z1038,Z1038⟩,⟨(R Z2162 u46 46),(R Z7621 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1410 28),Z6056,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2313,Z3498⟩,⟨⟨Z555,(R (R (R Z5300 u56 56) u86 86) u120 120),Z555,Z555⟩,⟨(R u100 Z1751 100),(R Z6444 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2538 121),Z3758⟩,⟨⟨(R u7 Z714 7),Z5559,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1957,(R Z6879 u116 116),Z1957,Z1957⟩,(R u126 Z2803 126),Z4277⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u54 54),Z5824,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2204,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z440,Z5045,Z440,Z440⟩,⟨(R Z1495 u94 94),Z6168,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2380 126),Z3566⟩,⟨⟨Z585,Z5366,Z585,Z585⟩,⟨(R u100 Z1796 100),(R Z6596 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2586 u54 54),Z3823⟩,⟨⟨(R u96 Z800 96),(R (R Z5714 u56 56) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1992 7),(R Z6899 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57),Z4582⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4886 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1271 121),Z5848,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2240,Z3355⟩,⟨⟨Z479,(R Z5229 u86 86),Z479,Z479⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6244,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u63 Z2417 63),Z3620⟩,⟨⟨Z631,(R (R Z5387 u56 56) u120 120),Z631,Z631⟩,⟨(R (R u100 Z1867 100) u116 116),Z6688,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2629,Z3875⟩,⟨⟨(R u65 Z853 65),Z5753,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z7050,Z2030,Z2030⟩,(R u121 Z2961 121),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z5781,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2121 121),(R Z7288 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z314 7),Z4944,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1379 91),Z5976,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u100 Z2277 100),Z3443⟩,⟨⟨Z523,(R Z5285 u86 86),Z523,Z523⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,Z2502,Z3710⟩,⟨⟨Z680,(R (R Z5415 u56 56) u120 120),Z680,Z680⟩,⟨(R Z1920 u69 69),Z6755,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2744 u54 54) u61 61),Z4027⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5804 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2175,Z7670,Z2175,Z2175⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z404 1),Z5016,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1450,Z6089,Z1450,Z1450⟩,(R (R Z2320 u46 46) u61 61),Z3505⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5307 u56 56) u86 86) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1755,Z6468,Z1755,Z1755⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5563 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1971,Z6885,Z1971,Z1971⟩,Z2825,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4869,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2219,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z453,(R (R Z5054 u56 56) u120 120),Z453,Z453⟩,⟨(R u62 Z1507 62),Z6184,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u126 Z2388 126),Z3582⟩,⟨⟨(R Z596 u92 92),Z5374,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1808,Z6632,Z1808,Z1808⟩,(R Z2607 u116 116),Z3837⟩,⟨⟨(R u1 Z814 1),Z5723,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R Z6957 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4610 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4895 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5858,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2245,Z3375⟩,⟨⟨Z483,(R Z5259 u86 86),Z483,Z483⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,Z2438,Z3645⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5393,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1871,Z6708,Z1871,Z1871⟩,Z2658,Z3879⟩,⟨⟨Z871,Z5757,Z871,Z871⟩,⟨(R (R Z2053 u36 36) u56 56),Z7114,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4722 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4782 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z5789,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2128 121),(R Z7395 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),Z4948,(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87)⟩,⟨(R u91 Z1386 91),Z6020,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u100 Z2282 100),Z3452⟩,⟨⟨Z546,(R (R (R Z5289 u56 56) u86 86) u120 120),Z546,Z546⟩,⟨(R Z1734 u36 36),Z6400,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2506,Z3719⟩,⟨⟨(R Z699 u94 94),Z5549,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1924,(R Z6762 u116 116),Z1924,Z1924⟩,Z2758,Z4058⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R Z5811 u56 56) u120 120),(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨Z2186,Z7816,Z2186,Z2186⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z421 65),Z5024,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z6108,Z1461,Z1461⟩,Z2332,Z3522⟩,⟨⟨(R u28 Z565 28),Z5331,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1765,Z6484,Z1765,Z1765⟩,Z2556,Z3780⟩,⟨⟨Z762,Z5570,Z762,Z762⟩,⟨Z1975,Z6889,Z1975,Z1975⟩,(R u63 Z2842 63),Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R (R Z5835 u56 56) u120 120),Z1235,Z1235⟩,Z2225,Z3319⟩,⟨⟨Z467,(R Z5200 u86 86),Z467,Z467⟩,⟨(R u62 Z1519 62),Z6212,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u126 Z2394 126),Z3589⟩,⟨⟨Z602,Z5378,Z602,Z602⟩,⟨(R u100 Z1848 100),Z6656,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2612 u116 116),Z3859⟩,⟨⟨(R u1 Z827 1),Z5733,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),(R Z7034 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2953 121),(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z4901 u56 56) u120 120),Z267,Z267⟩,⟨(R u28 Z1290 28),(R (R Z5869 u56 56) u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2252,Z3385⟩,⟨⟨Z487,(R Z5269 u86 86),Z487,Z487⟩,⟨(R u1 Z1677 1),Z6292,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2453 u79 79) u127 127),Z3661⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5398,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1894,Z6731,Z1894,Z1894⟩,(R Z2663 u116 116),Z3883⟩,⟨⟨(R u84 Z892 84),Z5763,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z2061 100),Z7167,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z5770,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u57 Z2089 57),Z7185,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4930 u86 86),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1305,Z5926,Z1305,Z1305⟩,Z2269,Z3413⟩,⟨⟨Z492,(R Z5275 u86 86),Z492,Z492⟩,⟨(R u65 Z1695 65),Z6324,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2475 u46 46) u64 64),Z3689⟩,⟨⟨Z663,(R (R Z5405 u56 56) u120 120),Z663,Z663⟩,⟨Z1903,Z6743,Z1903,Z1903⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z4009⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,Z5794,Z1025,Z1025⟩,⟨(R Z2157 u46 46),(R Z7564 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z341 7),(R (R Z4976 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6032,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,Z2291,Z3471⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1746,Z6432,Z1746,Z1746⟩,(R u57 Z2516 57),Z3738⟩,⟨⟨(R u7 Z707 7),Z5555,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1954,Z6815,Z1954,Z1954⟩,Z2769,Z4114⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u24 24),(R (R Z5820 u56 56) u120 120),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2196,(R Z7842 u116 116),Z2196,Z2196⟩,(R u63 Z3230 63)⟩,⟨⟨(R u65 Z430 65),Z5036,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),Z6144,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2346,Z3559⟩,⟨⟨Z577,Z5338,Z577,Z577⟩,⟨(R u100 Z1792 100),Z6584,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2581 u54 54),Z3803⟩,⟨⟨(R Z783 u32 32),(R (R Z5581 u56 56) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),Z4562⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4881,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5844 u56 56) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2237,Z3351⟩,⟨⟨Z476,(R Z5225 u86 86),Z476,Z476⟩,⟨(R (R Z1574 u27 27) u32 32),Z6232,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u63 Z2411 63),Z3609⟩,⟨⟨Z620,Z5384,Z620,Z620⟩,⟨(R u100 Z1859 100),Z6676,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2620,Z3868⟩,⟨⟨(R u65 Z847 65),Z5745,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z7044,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2958 121),(R (R Z4682 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4775 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5776 u56 56) u120 120),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u121 Z2115 121),Z7224,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z304 7),(R Z4935 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5964,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u100 Z2273 100),Z3427⟩,⟨⟨(R Z518 u27 27),(R Z5281 u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1703 65),Z6340,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2489,Z3696⟩,⟨⟨(R Z677 u46 46),Z5410,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1911,Z6749,Z1911,Z1911⟩,(R (R Z2740 u54 54) u61 61),Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5799 u56 56) u120 120),Z1044,Z1044⟩,⟨Z2164,Z7622,Z2164,Z2164⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5012,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z6068,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,(R (R Z2316 u46 46) u61 61),Z3500⟩,⟨⟨(R u28 Z556 28),(R Z5301 u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1752 100),Z6448,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨(R u7 Z716 7),Z5560,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1961,(R Z6881 u116 116),Z1961,Z1961⟩,(R u126 Z2806 126),Z4278⟩⟩,⟨⟨⟨Z87,(R (R Z4865 u56 56) u120 120),Z87,Z87⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5825 u56 56) u120 120),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,Z2207,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z446,(R (R Z5048 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1496 u94 94),Z6172,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u126 Z2382 126),Z3568⟩,⟨⟨(R Z593 u92 92),(R (R Z5370 u56 56) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1797 100),Z6600,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2593,Z3830⟩,⟨⟨(R u96 Z803 96),Z5715,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57),Z4590⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4887,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5850 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2241,Z3357⟩,⟨⟨Z480,(R Z5231 u86 86),Z480,Z480⟩,⟨(R u96 Z1642 96),Z6248,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2428,Z3632⟩,⟨⟨Z632,Z5388,Z632,Z632⟩,⟨(R (R u100 Z1868 100) u116 116),Z6700,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2632,Z3876⟩,⟨⟨(R u65 Z854 65),Z5754,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2032,Z7052,Z2032,Z2032⟩,(R u121 Z2962 121),(R (R Z4697 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4779 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5783 u56 56) u120 120),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u121 Z2123 121),Z7304,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z316 7),Z4945,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1381 91),Z5996,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2278,Z3445⟩,⟨⟨(R u91 Z529 91),(R Z5286 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1717,Z6380,Z1717,Z1717⟩,Z2503,Z3713⟩,⟨⟨Z683,Z5540,Z683,Z683⟩,⟨(R Z1921 u69 69),Z6759,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2751,Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5807,Z1067,Z1067⟩,⟨Z2177,Z7682,Z2177,Z2177⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z5018 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1455,Z6092,Z1455,Z1455⟩,(R Z2321 u61 61),Z3506⟩,⟨⟨(R u28 Z562 28),(R Z5308 u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1756,Z6472,Z1756,Z1756⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨(R u7 Z723 7),Z5564,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1972,Z6886,Z1972,Z1972⟩,(R u63 Z2836 63),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4870,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5830,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2220,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z456,(R Z5197 u86 86),Z456,Z456⟩,⟨(R u62 Z1509 62),Z6188,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2390 126),Z3583⟩,⟨⟨(R Z597 u92 92),Z5375,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1817,Z6636,Z1817,Z1817⟩,(R Z2608 u116 116),Z3840⟩,⟨⟨(R u1 Z817 1),(R (R Z5729 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2007 71),(R Z6969 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2949 121),Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4896,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5860 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2246,Z3378⟩,⟨⟨Z484,(R (R (R Z5265 u56 56) u86 86) u120 120),Z484,Z484⟩,⟨(R u1 Z1663 1),Z6276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2450 u79 79) u127 127),Z3647⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5394 u56 56) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1879,(R Z6712 u116 116),Z1879,Z1879⟩,(R Z2660 u116 116),Z3880⟩,⟨⟨Z882,(R (R Z5758 u56 56) u120 120),Z882,Z882⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z7116 u116 116),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4734 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4785,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5790,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2136,Z7483,Z2136,Z2136⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z335 7),(R (R Z4949 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1387 91),(R Z6024 u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u100 Z2283 100),Z3454⟩,⟨⟨Z547,(R Z5290 u86 86),Z547,Z547⟩,⟨(R u100 Z1739 100),Z6404,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2507,Z3722⟩,⟨⟨(R Z701 u94 94),Z5551,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1925,Z6776,Z1925,Z1925⟩,Z2761,Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5812,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨Z2187,(R Z7821 u116 116),Z2187,Z2187⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5026 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z6112,Z1464,Z1464⟩,Z2336,Z3524⟩,⟨⟨(R u28 Z566 28),Z5332,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1787 u36 36),(R Z6488 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2560,Z3782⟩,⟨⟨Z765,(R (R Z5574 u56 56) u120 120),Z765,Z765⟩,⟨Z1976,Z6892,Z1976,Z1976⟩,(R u63 Z2843 63),Z4386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2226,Z3322⟩,⟨⟨Z469,(R Z5201 u86 86),Z469,Z469⟩,⟨(R u62 Z1520 62),Z6216,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2401,Z3591⟩,⟨⟨Z609,(R (R Z5379 u56 56) u120 120),Z609,Z609⟩,⟨(R u100 Z1851 100),Z6660,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2613,Z3860⟩,⟨⟨(R u1 Z828 1),(R (R Z5735 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2016 71),Z7035,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2954 121),Z4642⟩⟩,⟨⟨⟨Z268,(R Z4921 u86 86),Z268,Z268⟩,⟨(R u28 Z1291 28),Z5878,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2254,Z3386⟩,⟨⟨Z488,(R Z5270 u86 86),Z488,Z488⟩,⟨(R u1 Z1678 1),Z6296,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2454,Z3663⟩,⟨⟨Z652,(R (R Z5400 u56 56) u120 120),Z652,Z652⟩,⟨Z1897,Z6733,Z1897,Z1897⟩,(R Z2664 u116 116),Z3885⟩,⟨⟨(R u84 Z894 84),Z5764,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z2067 100),(R Z7168 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z2996 121) 126),Z4744⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25912 ok25912)
