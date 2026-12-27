import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s41736 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 7010528444612839030810) (lf 90117)) (node (lf 30239724216359) (lf 1008911878707740736) (lf 30239724216359) (lf 30239724216359)) (node (lf 14161600707) (lf 7896044233139708969014) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483))) (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 7010528450110397169700) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 1117021359509012586) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712329) (lf 8265105217603160948794) (lf 1712329) (lf 1712329)) (node (lf 131956832239816) (lf 7453367386077380771848) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10805715081) (lf 3539313) (lf 882806693846089776) (lf 10805715081)) (node (lf 1466531) (lf 1035951066443415576) (lf 1466531) (lf 1466531)) (node (lf 1008921229322158224) (lf 8634058121173113978952) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8855513644349823500462) (lf 7453250294686092181516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111373) (lf 123154631229480) (lf 1812111373) (lf 1812111373)) (node (lf 105015911276699) (lf 1117012562409111592) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354475983048) (lf 101164197519368) (lf 136354475983048) (lf 136354475983048)) (node (lf 2040055) (lf 747685509140365334) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204359) (lf 3457321) (lf 765702107344224292) (lf 1204359)) (node (lf 26940786663433) (lf 1026930675532202056) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369543813) (lf 8043681236124437119030) (lf 15369543813) (lf 15369543813)) (node (lf 13134604257418382426148) (lf 7674521149379438624776) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1269899) (lf 3359063) (lf 7453376408669798318116) (lf 1269899)) (node (lf 4228243495) (lf 864785690750451736) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173196812426) (lf 8634103149472806371386) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 3375485) (lf 936856486981271620) (lf 10403111059)) (node (lf 1499191) (lf 900814488306286632) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 9150639012831959007304) (lf 14698569923) (lf 14698569923)) (node (lf 16174948529) (lf 8781559983183671934988) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966595743) (lf 1035922481355735084) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 8264961094718503436332) (lf 35738356244511) (lf 35738356244511)) (node (lf 120410684874907) (lf 1071939182538899478) (lf 120410684874907) (lf 120410684874907)) (node (lf 16510730462) (lf 6494001593950499291158) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 909820593955225642) (lf 2483134469)) (node (lf 129204361732267) (lf 1026938371845161046) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 8855419040162426601526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 936836692550746120) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253963) (lf 3490145) (lf 855785095410728998) (lf 253963)) (node (lf 35737416605737) (lf 900822184887795736) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989323) (lf 9150485886046581620800) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 6272568601973985820684) (lf 893029) (lf 893029))) (node (node (lf 47830836387863) (lf 9060024344) (lf 7453376426261984362564) (lf 47830836387863)) (node (lf 101717107859607) (lf 864793387331960872) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 9150639020528540401750) (lf 65427317907527) (lf 65427317907527)) (node (lf 111830139851395718072385586) (lf 7453223277486374420500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1335331) (lf 1026920779927552054) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 8265006130714777223212) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756454942) (lf 114359947714640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 3309887) (lf 909834887606386756) (lf 73735)) (node (lf 33538124898341) (lf 1035951066443415563) (lf 33538124898341) (lf 33538124898341)) (node (lf 1477224663142154248) (lf 7379562422871689527354) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 135805726941351) (lf 7453250292487068925960) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3441003) (lf 7453277332776530870314) (lf 1695879)) (node (lf 132504104607917) (lf 1008916274136809496) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465225) (lf 9150611986836148224064) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 792721504743063564) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 153933305774088) (lf 128651921014808) (lf 153933305774088) (lf 153933305774088)) (node (lf 136902151184567) (lf 963880277192015912) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 9150612004428334268512) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 981886982677020730) (lf 1351717) (lf 1351717)) (node (lf 106115624272048) (lf 9150548925446248644652) (lf 106115624272048) (lf 106115624272048)) (node (lf 23623114846) (lf 936859781019861066) (lf 23623114846) (lf 23623114846)) (node (lf 3162391) (lf 792721505682587674) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 7453277323980437848090) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1035933474257109003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 8486340043499488362550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779))) (node (node (lf 79791760605869320014209030) (lf 3490121) (lf 7231916400593078714404) (lf 79791760605869320014209030)) (node (lf 1062946280693907620) (lf 102258474024984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 8855401027962940342330) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 3473779) (lf 7305766433879904206896) (lf 14027071633)) (node (lf 12282388627) (lf 1053967664244621336) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898621072) (lf 8486511190180933402696) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792662171728) (lf 7674638245168773726220) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1279055281267048460) (lf 131950724382760) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 104466155454618) (lf 1080987063388209192) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696389844703002698) (lf 666609718919331852) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007675) (lf 855771900197453846) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3244331) (lf 891802896910827556) (lf 1335435)) (node (lf 1333091880732491784) (lf 1053952271081603083) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 47833655337027) (lf 8633977046484216512566) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676963) (lf 828747002958528520) (lf 15906676963) (lf 15906676963))) (node (node (lf 3020038157) (lf 3391835) (lf 8781559996377811468324) (lf 3020038157)) (node (lf 11879702695) (lf 1008900880973791256) (lf 11879702695) (lf 11879702695)) (node (lf 5033730061) (lf 8855473085556978401338) (lf 5033730061) (lf 5033730061)) (node (lf 1071986469458690218) (lf 828743704692031500) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161240211) (lf 3473789) (lf 999907981276201030) (lf 14161240211)) (node (lf 34638307581975) (lf 1116987273641295912) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728661) (lf 9150566962934502342742) (lf 1728661) (lf 1728661)) (node (lf 958547) (lf 720660612706942996) (lf 958547) (lf 958547))) (node (node (lf 12819095703) (lf 1080958477629521964) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 990912328639266970) (lf 936833392740794394) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 135255903944894) (lf 8191102048734865047574) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 909823892490108976) (lf 9463472261)) (node (lf 129204361715875) (lf 1080981567642140758) (lf 129204361715875) (lf 129204361715875)) (node (lf 127008023044291) (lf 8634085132875273601078) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007367) (lf 7231862342004387381256) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 3391845) (lf 936849888703545382) (lf 647199)) (node (lf 62125695672337) (lf 1035930175722176536) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 9150548936441364922432) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 7305586270103599759372) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517438318590189256710) (lf 105562176487448) (lf 8191291225207982391364) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 1008908577555300392) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672278) (lf 8855446081551400173658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 7453232284685629177876) (lf 1859795) (lf 1859795))) (node (node (lf 3422871587) (lf 1053942375476805639) (lf 3422871587) (lf 3422871587)) (node (lf 12819292319) (lf 8855301941074556616748) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 792724802137096230) (lf 15101321435) (lf 15101321435)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122439) (lf 3440961) (lf 936857584882286662) (lf 1122439)) (node (lf 26941055082509) (lf 1080987064931844192) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 8412580091001303466042) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128805) (lf 7305703361494888349704) (lf 16175128805) (lf 16175128805))) (node (node (lf 7600842271574581133446) (lf 3162479) (lf 909828291207708714) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1080973869248479256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965257) (lf 9150639008433912496192) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 891800696545394700) (lf 16175194347) (lf 16175194347))) (node (node (lf 6107127827) (lf 136348502523928) (lf 6107127827) (lf 6107127827)) (node (lf 34638710399003) (lf 1035937872303685672) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068439) (lf 8855491120846208843872) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528357404677) (lf 1035930175722176523) (lf 55528357404677) (lf 55528357404677)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 5534653800828964536328) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 891800697484918810) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 999900282681540634) (lf 548883)) (node (lf 127005875298467) (lf 1116998269764829248) (lf 127005875298467) (lf 127005875298467)) (node (lf 6778593349) (lf 7379562420672666271798) (lf 6778593349) (lf 6778593349)) (node (lf 15772475619) (lf 8781316786604770230280) (lf 15772475619) (lf 15772475619))) (node (node (lf 109960357789828) (lf 3375437) (lf 8781442902787499622436) (lf 109960357789828)) (node (lf 1433647) (lf 119852807553048) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 8634058113476532584506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 7674755336560062316552) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1543675923) (lf 3408249) (lf 7674737344151785357360) (lf 1543675923)) (node (lf 12416606357) (lf 1080990361923141656) (lf 12416606357) (lf 12416606357)) (node (lf 5839151123) (lf 8486529204579442917448) (lf 5839151123) (lf 5839151123)) (node (lf 16175194349) (lf 7453340366678639755276) (lf 16175194349) (lf 16175194349))) (node (node (lf 4228112411) (lf 837764098019508268) (lf 4228112411) (lf 4228112411)) (node (lf 4362575931) (lf 1080992560946429992) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825607806998102042) (lf 747674512212148236) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 892989) (lf 999887088273571862) (lf 892989) (lf 892989)))) (node (node (node (lf 1597603) (lf 3375405) (lf 101166211137574) (lf 1597603)) (node (lf 32438613270563) (lf 1117002666804314119) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687899719) (lf 8412679167994082541622) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 738678308946083848) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174300680324) (lf 3539291) (lf 7453250308979743342630) (lf 79174300680324)) (node (lf 12819226795) (lf 864791188308672536) (lf 12819226795) (lf 12819226795)) (node (lf 1495254455284219916) (lf 9150666026733141884986) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613))) (node (node (lf 1677893637) (lf 9059893259) (lf 1071967774337515594) (lf 1677893637)) (node (lf 11437512784544503578662) (lf 963870381587218472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810629) (lf 8855446079352376918102) (lf 1810629) (lf 1810629)) (node (lf 974931) (lf 792721505279934484) (lf 974931) (lf 974931))) (node (node (lf 123708011454623) (lf 864791193073483830) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 8264979109117012951084) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 96767761670192) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 7674611229068567592982) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 108864000491590) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1008926172627337306) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466157489772093574) (lf 8855464076158700388406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911015) (lf 828753600028393480) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 3539301) (lf 7453340380972290916390) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 900825483422728216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 8412724209487914467392) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 6125012663782550487052) (lf 15906676909) (lf 15906676909))) (node (node (lf 819742003734659206) (lf 119855827861528) (lf 8781587036667273412678) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1080966172666970152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 8855464095949909688410) (lf 14430134471) (lf 14430134471)) (node (lf 991349) (lf 7305703368091958116372) (lf 991349) (lf 991349))) (node (node (lf 12013838499) (lf 1080963975187660854) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028284) (lf 8265042159511796252716) (lf 175926223028284) (lf 175926223028284)) (node (lf 14967070935) (lf 101166881873968) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 6272640672762163413028) (lf 13745036271621)) (node (lf 90673421238059478307602444) (lf 1080989264223535204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646791) (lf 7896107285733515526202) (lf 1646791) (lf 1646791)) (node (lf 16175128777) (lf 891813890416492552) (lf 16175128777) (lf 16175128777))) (node (node (lf 5435957261) (lf 3309935) (lf 7305793452179133595690) (lf 5435957261)) (node (lf 1080969475564863632) (lf 1035945568885194776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085573321) (lf 8412679177889687191624) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058031) (lf 7010501415318493364236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957989897410068490) (lf 100064886702120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1008923970718318632) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761481) (lf 8855491123045232099428) (lf 1761481) (lf 1761481)) (node (lf 16577781975) (lf 8191291198819703324692) (lf 16577781975) (lf 16577781975))) (node (node (lf 15369281699) (lf 1116994970222804999) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 7231754255613330292744) (lf 15101321377) (lf 15101321377)) (node (lf 3424537) (lf 828752501724708890) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7674755346455666966554) (lf 1138821)) (node (lf 1035927981531652230) (lf 981894679258415176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15369543875) (lf 8412580088802280210486) (lf 15369543875) (lf 15369543875)) (node (lf 15772442787) (lf 828744803935240200) (lf 15772442787) (lf 15772442787))) (node (node (lf 221195) (lf 3539277) (lf 1071957877390688292) (lf 221195)) (node (lf 7449485359) (lf 128649974317080) (lf 7449485359) (lf 7449485359)) (node (lf 129207314768067) (lf 8486511182484352008250) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 8781587002582412951560) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10134659219) (lf 3506553) (lf 891817192172601406) (lf 10134659219)) (node (lf 12349489300) (lf 1117024657037197336) (lf 12349489300) (lf 12349489300)) (node (lf 1728659) (lf 8634112164368642523208) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 7453376395475658784780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375858207) (lf 963864887586111532) (lf 6375858207) (lf 6375858207)) (node (lf 532541) (lf 7084369473998944649260) (lf 532541) (lf 532541)) (node (lf 121510733373595) (lf 792716006044074006) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577847519) (lf 828752501456273430) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 936839992696242214) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 981902375571374166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 101165808287752) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 139275) (lf 3375457) (lf 7305703377987562766374) (lf 139275)) (node (lf 16040583343) (lf 1053942375476805656) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8412616123096857378880) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 5682272791614206427148) (lf 7315742765) (lf 7315742765))) (node (node (lf 1237015) (lf 117656804573195) (lf 7453376422963449479230) (lf 1237015)) (node (lf 101717107957927) (lf 1035927976698888232) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960373522580) (lf 9150611998930776129622) (lf 120960373522580) (lf 120960373522580)) (node (lf 1007667) (lf 891800697082265620) (lf 1007667) (lf 1007667))) (node (node (lf 123158188531870) (lf 981884783385329718) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691372719) (lf 8855274919476792344620) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001999) (lf 108862389575750) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 8191147084731138834454) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 130854233047150) (lf 13221666949)) (node (lf 1417261) (lf 1117012563415990362) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3457383) (lf 7674755353052736733222) (lf 1433739)) (node (lf 106114751783085) (lf 1080969471201902616) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 9150593972437638709312) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929871) (lf 7010456379322219577356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026205551422750854) (lf 123151744958475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 981890277923356712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038103) (lf 9150666044325327929434) (lf 14967038103) (lf 14967038103)) (node (lf 8121147479) (lf 936849887495585812) (lf 8121147479) (lf 8121147479))) (node (node (lf 15235080355) (lf 900822184887795719) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389105) (lf 8855337969871575646252) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 111063023444042) (lf 14967038111) (lf 14967038111)) (node (lf 3260687) (lf 8781559988681230073878) (lf 3260687) (lf 3260687)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 7305658340891777351716) (lf 22541666230281)) (node (lf 95119232770189) (lf 1080990361923141643) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 8486403096093294919738) (lf 114912455598217) (lf 114912455598217)) (node (lf 16711983305) (lf 1071957875511640072) (lf 16711983305) (lf 16711983305))) (node (node (lf 9731940489) (lf 3441009) (lf 7674755355251759988778) (lf 9731940489)) (node (lf 3691405331) (lf 1026940568519524376) (lf 3691405331) (lf 3691405331)) (node (lf 123709085524113) (lf 9150548940839411433544) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 828753600296828940) (lf 16040943823) (lf 16040943823))) (node (node (lf 981871590588432522) (lf 109960491499560) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124558541550600218) (lf 1008926169741606952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843401) (lf 9150666050922397696102) (lf 1843401) (lf 1843401)) (node (lf 206716307161204) (lf 6272586621870053474326) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1026915284114751620) (lf 900825487650652224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624713411) (lf 9150638997438796218412) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 5534689829625983565832) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 7453250302382673575962) (lf 155653)) (node (lf 56628540153895) (lf 1008911878976176192) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235342531) (lf 8043618185729653817398) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 828743704423596040) (lf 7181475939) (lf 7181475939))) (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 7453250307880231714852) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 1117021359777448042) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 8412679170193105797178) (lf 14027399305) (lf 14027399305)) (node (lf 136354878750920) (lf 7674728314962298044424) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 11879456905) (lf 3359091) (lf 891813893100847152) (lf 11879456905)) (node (lf 1466515) (lf 1053965465221333016) (lf 1466515) (lf 1466515)) (node (lf 1080978823360086160) (lf 8855419050058031251528) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974385) (lf 828759097855049740) (lf 1974385) (lf 1974385))) (node (node (lf 4093861901) (lf 126450682626059) (lf 4093861901) (lf 4093861901)) (node (lf 105015911211163) (lf 1026943867054456872) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 909801899371872264) (lf 1794139) (lf 1794139)) (node (lf 2039993) (lf 765699907649880086) (lf 2039993) (lf 2039993)))) (node (node (node (lf 1335431) (lf 3522857) (lf 792723705108496420) (lf 1335431)) (node (lf 26940786647049) (lf 1035937874518523976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026930679425286276) (lf 8265042165009354391606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134604253569890156580) (lf 8191029983444245594120) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1400971) (lf 3408215) (lf 7674737337554715590692) (lf 1400971)) (node (lf 7449468967) (lf 900814488306286616) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 8855464078357723643962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 3391869) (lf 1071964475802632260) (lf 12013723795)) (node (lf 34638307680295) (lf 1008900880973791272) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 9150666034429723279432) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 720658413683654676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579287) (lf 1035922479140667403) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 8633895976193365557292) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 101165405528090) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16510730430) (lf 828753600967917590) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 101166882226224) (lf 2483200005)) (node (lf 102815948431523) (lf 1035945571099918422) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007083520195) (lf 9150566945342316298294) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219110) (lf 999887087334047752) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 3514795) (lf 882806693175001126) (lf 385035)) (node (lf 26941055115281) (lf 963872580610506776) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449731147) (lf 8265105220901695832128) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 6493929530858903093260) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447000599) (lf 94567328481304) (lf 7674737355146901635140) (lf 47832447000599)) (node (lf 135802102669479) (lf 900822184887795752) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7674584206371291693076) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 1035927978913873974) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 8412580083304722071596) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 130852622131310) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3350935) (lf 936856485370658884) (lf 188423)) (node (lf 24741897609229) (lf 1053965467167572064) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 7896071256936496496698) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 7674611221371986198536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3457387) (lf 8781442906086034505770) (lf 1433759)) (node (lf 132503030833297) (lf 1026930672914726936) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965263) (lf 8634112159970596012096) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143398363182) (lf 101165808320524) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 128652189450264) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 981894675969933352) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 8634112177562782056544) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 8191237155624174780436) (lf 2040055) (lf 2040055))) (node (node (lf 55528088969251) (lf 1008908580172857402) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115624272032) (lf 8855419034664868462636) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556818512) (lf 936859781422514250) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211543) (lf 101165808435226) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3522845) (lf 8191147086930162090010) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1053947874981527616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8633913996089433210934) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7453151213295266594824) (lf 15772459235) (lf 15772459235))) (node (node (lf 79174032212100) (lf 3195211) (lf 7305703376888051138596) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 105557411561496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7181295691) (lf 9150548933142830039098) (lf 7181295691) (lf 7181295691)) (node (lf 59930564976683) (lf 7674737322161552801800) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14027202705) (lf 3539315) (lf 7453340386469849055280) (lf 14027202705)) (node (lf 12550824099) (lf 1080989262411497496) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8634085142770878251080) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 882806691430170636) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 156134677839884) (lf 136348502523944) (lf 156134677839884) (lf 156134677839884)) (node (lf 104466155389082) (lf 1117015860944044072) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002650) (lf 675616917771436044) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007725) (lf 882793497961725974) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1597579) (lf 3260715) (lf 909817295420342308) (lf 1597579)) (node (lf 1400875) (lf 1053952273296474184) (lf 1400875) (lf 1400875)) (node (lf 56629748359235) (lf 8855337975369133785142) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789637) (lf 7305604282303086018568) (lf 15369789637) (lf 15369789637))) (node (node (lf 3020005381) (lf 3440987) (lf 8781587017975575740452) (lf 3020005381)) (node (lf 12819243183) (lf 1053936877918584856) (lf 12819243183) (lf 12819243183)) (node (lf 7315529797) (lf 9150620990736868098106) (lf 7315529797) (lf 7315529797)) (node (lf 1071986469458493610) (lf 7010429357724455305228) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 837769590141796392) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832787653) (lf 8412724221582542372950) (lf 14832787653) (lf 14832787653)) (node (lf 958515) (lf 7453178241490100633620) (lf 958515) (lf 958515))) (node (node (lf 14966579351) (lf 1116987274648551468) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893935505438) (lf 7379535393577343860780) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999919527894007962) (lf 999883787524096026) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 1071953479075741744) (lf 10000343173)) (node (lf 129205167055019) (lf 1117010364392734806) (lf 129205167055019) (lf 129205167055019)) (node (lf 7896134315035445444742) (lf 8855446061760190873654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007335) (lf 7453223270889304653832) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 35737416572945) (lf 1053944574500093976) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448523) (lf 8265123235300205346880) (lf 14027448523) (lf 14027448523)) (node (lf 15906726061) (lf 7453160222693544607756) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546408279848181766) (lf 109960223064088) (lf 7674755370644922777670) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 1026922976333217832) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 9150593986731289870426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 7674593213570546450452) (lf 1859763) (lf 1859763))) (node (node (lf 6644097059) (lf 1053942377423388726) (lf 6644097059) (lf 6644097059)) (node (lf 7084410014100092207262) (lf 9150449846254446313516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321431) (lf 101166210834470) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 7453367393773962166294) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3473729) (lf 936859783905542218) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1117015861950873696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 8633941019886220738618) (lf 14027399367) (lf 14027399367)) (node (lf 16711999717) (lf 7453277314084833198088) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187857) (lf 3244399) (lf 936849888971980842) (lf 1187857)) (node (lf 1080961229026328720) (lf 1117002666804314136) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 7584096337) (lf 9150666030031676768320) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090831) (lf 909815095054909452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6107389979) (lf 136348770959384) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 1053952271081603112) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 9150639026026098540640) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 7674755343157132083220) (lf 2023655) (lf 2023655))) (node (node (lf 10773096719422698307588) (lf 1035930178205564986) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 720652915320127496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 909815095994433562) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 7453340374375221149722) (lf 548899)) (node (lf 819750800901554310) (lf 1116998270033264704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940559313576148996) (lf 7896071254737473241142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363))) (node (node (lf 109960827576454) (lf 3391821) (lf 882806693040783396) (lf 109960827576454)) (node (lf 3288719403) (lf 123151745089560) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 8855419042361449857082) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609002) (lf 8191264170624869285896) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812111379) (lf 3424633) (lf 8191246178216592326704) (lf 1812111379)) (node (lf 12013838485) (lf 1117019159478976536) (lf 12013838485) (lf 12013838485)) (node (lf 1761491) (lf 8634103157169387765832) (lf 1761491) (lf 1761491)) (node (lf 132507192107185) (lf 7305793435686459179020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6375596059) (lf 864785695515344940) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 1117021358502264872) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350227) (lf 87970997510166) (lf 122610379350227) (lf 122610379350227)) (node (lf 1711434936395595836) (lf 6125057705276382412822) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 882796797167697958) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 1117002667811340360) (lf 58826892337187) (lf 58826892337187)) (node (lf 47834057990211) (lf 8486466144289054965814) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369543845) (lf 747685508200841224) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3277151) (lf 7674611237864660615206) (lf 774698310208405636)) (node (lf 16040452267) (lf 900819985864507416) (lf 16040452267) (lf 16040452267)) (node (lf 1495254454881517580) (lf 7896107289032050409536) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7584194667) (lf 7674512144379207122956) (lf 7584194667) (lf 7584194667))) (node (node (lf 1243006692703223812) (lf 9060024331) (lf 999913478834339920) (lf 1243006692703223812)) (node (lf 11437512784544503578646) (lf 981884780365135912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810581) (lf 9150593984532266614870) (lf 1810581) (lf 1810581)) (node (lf 974899) (lf 101165808386068) (lf 974899) (lf 974899))) (node (node (lf 123708011454609) (lf 900819990092513334) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405487) (lf 8412553061706957799468) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 12349341813) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 828759098526138390) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 111063023747146) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 1035947767908483083) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8486466157489704943750) (lf 9150611981338590085174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 7231871349203642138632) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 3359079) (lf 7305793449980110340134) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 1008911876090232856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 8486511185782886891584) (lf 13893198023) (lf 13893198023)) (node (lf 1080994218402152620) (lf 6272586616372495335436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 963857191810515078) (lf 119856096296984) (lf 8191291228506517274698) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 1116994970222805032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 9150612001129799385178) (lf 14430134423) (lf 14430134423)) (node (lf 958565) (lf 7453277320681902964756) (lf 958565) (lf 958565))) (node (node (lf 15235063971) (lf 1080963975456096310) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047702576) (lf 8412616112101741101100) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967070927) (lf 855780694075883568) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 6494001601647080685604) (lf 22541666164741)) (node (lf 97318390292645) (lf 1117018060974129252) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 8043681238323460374586) (lf 13490512009) (lf 13490512009)) (node (lf 16711999689) (lf 909828288926007304) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288473609) (lf 3342703) (lf 7453367404769078444074) (lf 3288473609)) (node (lf 1466419) (lf 1080981565829988376) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 8486466154184659615816) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 7453223273088327909388) (lf 16175194319) (lf 16175194319))) (node (node (lf 120409073901723) (lf 102263909990440) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 1026938369496236072) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040023) (lf 9150639028225121796196) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 720660612841160726) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611185285) (lf 1116994971229945914) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 8855473077860397006892) (lf 5570617411) (lf 5570617411)) (node (lf 123710025113761) (lf 7305541231908302716936) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490073) (lf 7010501423015074758682) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 8191264180520473935898) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1008916276754251848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 8633941017687197483062) (lf 15369576645) (lf 15369576645)) (node (lf 8634112179769926238370) (lf 7231799291609604079624) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 352267) (lf 3178833) (lf 7453340379872779288612) (lf 352267)) (node (lf 3154468903) (lf 131948911853592) (lf 3154468903) (lf 3154468903)) (node (lf 981897982089117834) (lf 8634085135074296856634) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407546245291) (lf 5534689831825006821388) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10403094675) (lf 3539321) (lf 909831590682116158) (lf 10403094675)) (node (lf 101167016476820) (lf 819749693805658152) (lf 101167016476820) (lf 101167016476820)) (node (lf 14698602707) (lf 8855473093253559795784) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 7674737324360576057356) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805829787) (lf 981879286095626284) (lf 10805829787) (lf 10805829787)) (node (lf 499757) (lf 7379517379178834346028) (lf 499757) (lf 499757)) (node (lf 122610245066955) (lf 101165137043478) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577847487) (lf 7305649325995941199894) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 792727003643379754) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 981902375839809622) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217785703672605851654) (lf 8265123229802647207990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 882793497022201864) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 3408225) (lf 7453277330577507614758) (lf 253969)) (node (lf 1450033) (lf 1080963973643681816) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8486403099391829803072) (lf 6376005711) (lf 6376005711)) (node (lf 7584194661) (lf 720658413146783756) (lf 7584194661) (lf 7584194661))) (node (node (lf 30238247673875) (lf 119856096296967) (lf 7674755366246876266558) (lf 30238247673875)) (node (lf 101717107957911) (lf 1053942375476805672) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8855473100950141190230) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 909815095591780372) (lf 811091) (lf 811091))) (node (node (lf 1008911880453079184) (lf 981884783653765174) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575607) (lf 9150422824656682041388) (lf 12953575607) (lf 12953575607)) (node (lf 53332690001951) (lf 111061412782154) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3211583) (lf 891817190561988670) (lf 13221798021)) (node (lf 26941055131685) (lf 1117012563684425818) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 8855491097756464660534) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 6494019600652427411464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3539303) (lf 8191264187117543702566) (lf 1695883)) (node (lf 132503030849709) (lf 1116998268757737496) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 8486529200181396406336) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833871) (lf 7453178237092054122508) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 13745439023113) (lf 123154631229464) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1008911876090232872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650887) (lf 8486529217773582450784) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 7453340371076686266388) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013887651) (lf 900822184887795723) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389089) (lf 9150485875051465343020) (lf 106115691389089) (lf 106115691389089)) (node (lf 8265145767599913156766) (lf 114361558278224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293455) (lf 738678310154043418) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 7453232293481722200100) (lf 40133852274697)) (node (lf 130303739125925) (lf 1117019160485757030) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646789) (lf 8633977048683239768122) (lf 1646789) (lf 1646789)) (node (lf 16712081609) (lf 7305766411889671651336) (lf 16712081609) (lf 16712081609))) (node (node (lf 10805715085) (lf 3457393) (lf 8191264189316566958122) (lf 10805715085)) (node (lf 11289668611578869858322) (lf 1080983764853276696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178546321) (lf 8265123239698251857992) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943791) (lf 7453232280287582666764) (lf 16040943791) (lf 16040943791))) (node (node (lf 981886983952621706) (lf 117656804573224) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178115550791936065562) (lf 1026940568519524392) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2040033) (lf 9150666053121420951658) (lf 2040033) (lf 2040033)) (node (lf 206716307161204) (lf 6493947550754970746902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1368103) (lf 900825483422728203) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 9150666019036560490540) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 720657313366704136) (lf 15101206689) (lf 15101206689)) (node (lf 3244315) (lf 7231871359099246788634) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 7674611231267590848538) (lf 286725)) (node (lf 56628540203047) (lf 1026926277217255488) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 8264979114614571089974) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 7010429355525432049672) (lf 6778806339) (lf 6778806339))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 828759099465662500) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1117024658043895920) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 8486466146488078221370) (lf 14027399305) (lf 14027399305)) (node (lf 136355549855944) (lf 8191237149027105013768) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 14026940553) (lf 3391859) (lf 909828291610361904) (lf 14026940553)) (node (lf 12550856883) (lf 1080987063388209176) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898670224) (lf 9150566955237920948296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 7010555458514021908492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 156134677889044) (lf 126453166161960) (lf 156134677889044) (lf 156134677889044)) (node (lf 102816351084699) (lf 1035951066443415592) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 909801899774525448) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 792721505414152214) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597575) (lf 3162411) (lf 101166076919844) (lf 1597575)) (node (lf 1333091880732508196) (lf 1035937872303685643) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1630279) (lf 8412616117599299239990) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 720660611901636616) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1663115) (lf 3424599) (lf 8781541981979301953572) (lf 1663115)) (node (lf 7449600047) (lf 963864884028997656) (lf 7449600047) (lf 7449600047)) (node (lf 5436432453) (lf 9150611983537613340730) (lf 5436432453) (lf 5436432453)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 3416479) (lf 909835988728627270) (lf 14161207443)) (node (lf 34638307680279) (lf 1053936877918584872) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810643) (lf 8265123247394833252438) (lf 1810643) (lf 1810643)) (node (lf 1007733) (lf 7453160227091591118868) (lf 1007733) (lf 1007733))) (node (node (lf 12819095707) (lf 1053936879865249836) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 8855256905078282829868) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867162) (lf 909811794976522266) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16510599358) (lf 7305658333195195957270) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 882802294725836848) (lf 4630683653)) (node (lf 129204227498147) (lf 1035945568885194763) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486189767) (lf 8412724203990356328502) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208400238163494748198) (lf 6272631650169745866760) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 3539297) (lf 891813892429758502) (lf 385031)) (node (lf 62125695672361) (lf 1008908577555300376) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989319) (lf 8412679173491640680512) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 828744804203675660) (lf 892973) (lf 892973))) (node (node (lf 47832447049751) (lf 102263641554968) (lf 8191246189211708604484) (lf 47832447049751)) (node (lf 135802102669463) (lf 963872580610506792) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 8412724223781565628506) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 1035927976698888203) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 8486367059599694495788) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 101166076616740) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3375425) (lf 999906880153960516) (lf 319495)) (node (lf 33538124898317) (lf 1053965465221333003) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512069) (lf 8043645209526441345082) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 828759097586614280) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3506539) (lf 882806693443436586) (lf 1695903)) (node (lf 132504104607889) (lf 1035937872303685656) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434569) (lf 9150620994035402981440) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503516619794991923246) (lf 855771899526365196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3959676955) (lf 131950455947288) (lf 3959676955) (lf 3959676955)) (node (lf 136352328261814) (lf 1008916274136809512) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068487) (lf 8855473106447699329120) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 7453376399873705295892) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528357437477) (lf 1008908580441292858) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624206496) (lf 9150566939844758159404) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556818512) (lf 1071971068376105040) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227927) (lf 855771900465889306) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 909828290133966874) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1053947875249963072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899512387) (lf 8855274924974350483510) (lf 4899512387) (lf 4899512387)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635))) (node (node (lf 900799099506311300) (lf 3260747) (lf 7453277329477995986980) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 109955994943512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181262915) (lf 8265123232001670463546) (lf 7181262915) (lf 7181262915)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7305793455477668479024) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 1117018059967332376) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8855446071655795523656) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792661942320) (lf 909828289194442764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302559) (lf 136348770959400) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 1117018059967332392) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844702937114) (lf 87970326421516) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007677) (lf 891800697216483350) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1335443) (lf 3309867) (lf 936838893184614436) (lf 1335443)) (node (lf 32438747504683) (lf 1080973870792310856) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834058006599) (lf 9150485880549023481910) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789605) (lf 7453178234893030866952) (lf 15369789605) (lf 15369789605))) (node (node (lf 368653) (lf 3473755) (lf 6494019617145101828134) (lf 368653)) (node (lf 16040468655) (lf 1080958476085461016) (lf 16040468655) (lf 16040468655)) (node (lf 5436383245) (lf 8855491099955487916090) (lf 5436383245) (lf 5436383245)) (node (lf 1062978719843958954) (lf 7231790286609372577804) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1220629) (lf 3539325) (lf 936859785516154954) (lf 1220629)) (node (lf 65424633159703) (lf 864791188308672552) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832787605) (lf 8486511197877514797142) (lf 14832787605) (lf 14832787605)) (node (lf 1007735) (lf 747685509006147604) (lf 1007735) (lf 1007735))) (node (node (lf 14966841503) (lf 1116987274916986924) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 7896044227642150830124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 91270203531302) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 828755799991205910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 104465953980478) (lf 11074084997)) (node (lf 129205167022243) (lf 1117010364661170262) (lf 129205167022243) (lf 129205167022243)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 7674584199774221926408) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 3457381) (lf 1071957877524906022) (lf 1187979)) (node (lf 62126769446953) (lf 1080966172666970136) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 8412697187890150195264) (lf 14027448519) (lf 14027448519)) (node (lf 16175177957) (lf 7674521151578461880332) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279781031942) (lf 109960491499544) (lf 8191264204709729747014) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1035930175722176552) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248573974) (lf 8486529214475047567450) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1728691) (lf 6494019607249497178132) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 1053942375476805643) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 7896107278036934131756) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 909818392046288934) (lf 15101321423) (lf 15101321423)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3506497) (lf 999910178688843850) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1035953265466703883) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 8855301948771138011194) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 7674638242969750470664) (lf 15504023753) (lf 15504023753))) (node (node (lf 1140957193) (lf 3260783) (lf 1071957877793341482) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 1008923970718318616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192777) (lf 8043744296414825070664) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 6493992581253686394892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673615379) (lf 100064618266664) (lf 32437673615379) (lf 32437673615379)) (node (lf 33539064422427) (lf 1080973869248479272) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 8191264177221939052564) (lf 2023639) (lf 2023639))) (node (node (lf 88255274378863047984037892) (lf 1053944576715079738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730115) (lf 8634103141776224976940) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 6051162634893771505672) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375385) (lf 6272631660065350516762) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7453367395972985421850) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 963880280480464968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495683) (lf 8043645207327418089526) (lf 13490495683) (lf 13490495683)) (node (lf 15504007331) (lf 720658412878348296) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 3457357) (lf 909828290805055524) (lf 1138699)) (node (lf 3288719399) (lf 125351036780568) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 9150566947541339553850) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288176133265261412394) (lf 8781559980984648679432) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812127763) (lf 3449251) (lf 7674755358550294872112) (lf 1812127763)) (node (lf 12416491669) (lf 1080992560946429976) (lf 12416491669) (lf 12416491669)) (node (lf 1794259) (lf 8855464086054305038408) (lf 1794259) (lf 1794259)) (node (lf 16175194321) (lf 7453367388276404027404) (lf 16175194321) (lf 16175194321))) (node (node (lf 4228112407) (lf 900814492534374444) (lf 4228112407) (lf 4228112407)) (node (lf 499771) (lf 1117024657037197352) (lf 499771) (lf 499771)) (node (lf 122610379350219) (lf 87970997559318) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 6272631657866327261206) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1089541) (lf 3457325) (lf 891803996422455334) (lf 1089541)) (node (lf 58827831877675) (lf 1117002666804314123) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630151012419) (lf 8634040096878999814198) (lf 56630151012419) (lf 56630151012419)) (node (lf 1062975421309026468) (lf 765699906710355976) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 94567664820362) (lf 3318163) (lf 828759099599880230) (lf 94567664820362)) (node (lf 12819226791) (lf 963870381587218456) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8043681241621995257920) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220755) (lf 100064618266635) (lf 1071971072872398928) (lf 1220755)) (node (lf 11437512780695877238806) (lf 1008906378532012072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1613973) (lf 8634103164865969160278) (lf 1613973) (lf 1613973)) (node (lf 1007715) (lf 855771900063236116) (lf 1007715) (lf 1007715))) (node (node (lf 105563922088080) (lf 963870384875814966) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691405471) (lf 8486340038001930223660) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 12349341819) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293443) (lf 7305703369191469744150) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 114361558630480) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1053962168901124186) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 8634112154473037873206) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 3408231) (lf 7674737338654227218470) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1026926274868150296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 8634085138372831739968) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 123151744958471) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 900825483422728232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 9150621008329054142554) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 1116992772206690358) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028272) (lf 8486403088396713525292) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 936845487368699952) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 828753601907441700) (lf 40133852209157)) (node (lf 97318390292621) (lf 1117018061242564708) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 8265042167208377647162) (lf 14027399365) (lf 14027399365)) (node (lf 16712081637) (lf 936849886690279432) (lf 16712081637) (lf 16712081637))) (node (node (lf 5435957257) (lf 3375473) (lf 7453376411968333201450) (lf 5435957257)) (node (lf 3959873587) (lf 1117010363385823256) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 8634040106774604464200) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 6272640659568023879692) (lf 16175194287) (lf 16175194287))) (node (node (lf 120409073868947) (lf 105562176487464) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 1080981565829988392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950551) (lf 9150666049822886068324) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 6051225692985136201750) (lf 16577650871) (lf 16577650871))) (node (node (lf 15369347237) (lf 1116994971498381370) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 9150620983040286703660) (lf 6644359235) (lf 6644359235)) (node (lf 15101305041) (lf 7453115184498247565320) (lf 15101305041) (lf 15101305041)) (node (lf 3522841) (lf 7453223280784909303834) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 8781559990880253329434) (lf 1335429)) (node (lf 26940786663461) (lf 1008916277022687304) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495621) (lf 9150449851752004452406) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3244369) (lf 7305793448880598712356) (lf 614411)) (node (lf 4228243499) (lf 136347495235608) (lf 4228243499) (lf 4228243499)) (node (lf 1053955576127045770) (lf 8855446063959214129210) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013707411) (lf 3187075) (lf 891820490707484740) (lf 12013707411)) (node (lf 11946721428) (lf 837764092583575592) (lf 11946721428) (lf 11946721428)) (node (lf 14430134467) (lf 9150620998433449492552) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 7674755338759085572108) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805829783) (lf 1008900883591462956) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 7896026213243641315372) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 101165137092630) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577716415) (lf 7453223278585886048278) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 101166479573034) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 1008923973335646294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821732469624815622) (lf 8412697182392592056374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 891800696276959240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 3440993) (lf 7674638259462424887334) (lf 385041)) (node (lf 35737416622121) (lf 1116992771199516696) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 8633977051981774651456) (lf 7449747535) (lf 7449747535)) (node (lf 925805) (lf 6051207673089068548108) (lf 925805) (lf 925805))) (node (node (lf 47830433718291) (lf 123154362793995) (lf 8191264200311683235902) (lf 47830433718291)) (node (lf 105015777091751) (lf 1080963973643681832) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 811059) (lf 936836693356052500) (lf 811059) (lf 811059))) (node (node (lf 1008911880453079184) (lf 1008906381149601846) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 52232909938767) (lf 111061412831306) (lf 52232909938767) (lf 52232909938767)) (node (lf 3449251) (lf 909828289865531414) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 909831589071503422) (lf 7231862348606289805445)) (node (lf 33538393350187) (lf 1026943869403299936) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 9150639002936354357302) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 7231889363602151653384) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3359083) (lf 8781559997477323096102) (lf 1302663)) (node (lf 132504104607919) (lf 963880277192015896) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 8634103152771341254720) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666995246) (lf 747685508469276684) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 153933305790484) (lf 125353386082328) (lf 153933305790484) (lf 153933305790484)) (node (lf 12953526455) (lf 1080969471201902632) (lf 12953526455) (lf 12953526455)) (node (lf 14430036119) (lf 8634103170363527299168) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 7305793440084505690132) (lf 7986798679) (lf 7986798679))) (node (node (lf 15235113123) (lf 900822189384204346) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 8265105209906579554348) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 114361558327376) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 747685509408800794) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 7674593222366639472676) (lf 40134926016521)) (node (lf 130303739125901) (lf 1117019159478976523) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 8855337977568157040698) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664420122824) (lf 7453340364479616499720) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 11879456909) (lf 3482023) (lf 8781559999676346351658) (lf 11879456909)) (node (lf 1499315) (lf 1117012562409111576) (lf 1499315) (lf 1499315)) (node (lf 132506252353681) (lf 8412697192288196706376) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 6494019602851450667020) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983751221386) (lf 119856096297000) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 1053962166686400552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2040009) (lf 666607519493423112) (lf 2040009) (lf 2040009)) (node (lf 206716307161204) (lf 828747003898052630) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30239321546787) (lf 900825487919087680) (lf 30239321546787) (lf 30239321546787)) (node (lf 15235326147) (lf 7084387493895012302902) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 6051198663690790535176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 7305703371390492999706) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1035933476472012864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15235375299) (lf 8412553067204515938358) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 7231790284410349322248) (lf 7181492323) (lf 7181492323))) (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 7010555471708161441828) (lf 79791760605869319544422404)) (node (lf 792728653582860428) (lf 1117024658312331376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1646729) (lf 8634040099078023069754) (lf 1646729) (lf 1646729)) (node (lf 136355549839560) (lf 8781532959386884407304) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 11879587985) (lf 3424627) (lf 936849889374634032) (lf 11879587985)) (node (lf 12282388643) (lf 1117015860944044056) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906933904) (lf 8412724213885960978504) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 7453277316283856453644) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 156134677889036) (lf 128652189450280) (lf 156134677889036) (lf 156134677889036)) (node (lf 104466155454634) (lf 1053965465221333032) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 666609718516678668) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 101165808402454) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204363) (lf 3195179) (lf 882795697656070180) (lf 1204363)) (node (lf 1333088032240467976) (lf 1053952273028038728) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 43435608825923) (lf 8486403093894271664182) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134604257418382180388) (lf 6272586614173472079880) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1155085) (lf 3359067) (lf 7674755351953225105444) (lf 1155085)) (node (lf 11879702699) (lf 981879282806915096) (lf 11879702699) (lf 11879702699)) (node (lf 5436432397) (lf 8634112156672061128762) (lf 5436432397) (lf 5436432397)) (node (lf 1071986469458690250) (lf 6493920523659648335884) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013756563) (lf 3441021) (lf 936857586492899398) (lf 12013756563)) (node (lf 30239992635415) (lf 1080958476085461032) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728709) (lf 8855419057754612645974) (lf 1728709) (lf 1728709)) (node (lf 958563) (lf 8191029990041315360788) (lf 958563) (lf 958563))) (node (node (lf 14966579355) (lf 1053936880133685292) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 9150404810258172526636) (lf 34638576148511) (lf 34638576148511)) (node (lf 999920078253801626) (lf 909811795379175450) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 15973728446) (lf 7453232285785140805654) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 891809493980594224) (lf 4630814725)) (node (lf 129205167038635) (lf 1080981567373705302) (lf 129205167038635) (lf 129205167038635)) (node (lf 127008023060679) (lf 8486511180285328752694) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911075) (lf 828752500516749320) (lf 16040911075) (lf 16040911075))) (node (node (lf 385055) (lf 3375461) (lf 909828290939273254) (lf 385055)) (node (lf 62126769446957) (lf 1026922976333217816) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 8855401031261475225664) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 7231799293808627335180) (lf 16175177963) (lf 16175177963))) (node (node (lf 84022336846697872777953286) (lf 102263909990424) (lf 8781541999571487998020) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 981886979388424232) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856248672326) (lf 8486511200076538052698) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023603) (lf 7305658332095684329492) (lf 2023603) (lf 2023603))) (node (node (lf 2886000675) (lf 1035927979182309430) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 8633941012189639344172) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195735) (lf 792724801734443046) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 7453340372176197894166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3408193) (lf 909835987118014534) (lf 581639)) (node (lf 33538393350181) (lf 1053965467436007520) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 8265006138411358617658) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 7231916385199915925512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 3539307) (lf 891813892698193962) (lf 1695919)) (node (lf 864788446912544912) (lf 1053952271081603096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 8855491103254022799424) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090855) (lf 882793497290637324) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3959644179) (lf 131950724382744) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 1026930672914726952) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9150621011627589025888) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 7674737328758622568468) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528088969221) (lf 1026922978950807610) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115221553312) (lf 8486511174787770613804) (lf 106115221553312) (lf 106115221553312)) (node (lf 23623114832) (lf 5460866824533992112136) (lf 23623114832) (lf 23623114832)) (node (lf 3277079) (lf 882793498230161434) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 936849887898239002) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1080969472745799744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6778560579) (lf 9150422830154240180278) (lf 6778560579) (lf 6778560579)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603))) (node (node (lf 900799099506311300) (lf 3342667) (lf 7674638258362913259556) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 117653515862040) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181393995) (lf 8412697184591615311930) (lf 7181393995) (lf 7181393995)) (node (lf 58830516477995) (lf 8781541966586139164680) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 3375481) (lf 7453376415266868084784) (lf 1204243)) (node (lf 12416606373) (lf 1053968763756265496) (lf 12416606373) (lf 12416606373)) (node (lf 5839151171) (lf 9150593976835685220424) (lf 5839151171) (lf 5839151171)) (node (lf 1657386792527724592) (lf 936849886958714892) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2080595991) (lf 819749699509993516) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 1117019159478976552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696388194831515674) (lf 87970326470668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 958573) (lf 909815095725998102) (lf 958573) (lf 958573)))) (node (node (node (lf 1597587) (lf 3326251) (lf 792724804620124198) (lf 1597587)) (node (lf 58827026571307) (lf 1080973871060746312) (lf 58827026571307) (lf 58827026571307)) (node (lf 56630151028807) (lf 8265105215404137693238) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676933) (lf 7674539163777948139528) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3490139) (lf 828755801064947750) (lf 774698310208405636)) (node (lf 11745452199) (lf 1116987273641295896) (lf 11745452199) (lf 11745452199)) (node (lf 7315529741) (lf 9150639005135377612858) (lf 7315529741) (lf 7315529741)) (node (lf 1071985919098699946) (lf 7305577262904345001996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1677893651) (lf 3383707) (lf 999910180299456586) (lf 1677893651)) (node (lf 11437260579116744491030) (lf 900819985864507432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161584277) (lf 8634085150467459645526) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 765699907515662356) (lf 974947) (lf 974947))) (node (node (lf 8191210140627843104918) (lf 837769595577647158) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 8043618180232095678508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810651) (lf 96767761621040) (lf 1810651) (lf 1810651)) (node (lf 3195139) (lf 7453250300183650320406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 107764488863812) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1008926172358901850) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 8634103147273783115830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 6272640657369000624136) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 3506533) (lf 7305766428382346068006) (lf 1187975)) (node (lf 62125695639569) (lf 1116994970222805016) (lf 62125695639569) (lf 62125695639569)) (node (lf 14966989007) (lf 9150566950839874437184) (lf 14966989007) (lf 14966989007)) (node (lf 16175177901) (lf 6051225687487578062860) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 117656804573208) (lf 8191291226307494019142) (lf 118209782145171)) (node (lf 135802505322647) (lf 1053944574500093992) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038163) (lf 8634103167064992415834) (lf 14967038163) (lf 14967038163)) (node (lf 135255098540210) (lf 7453250299084138692628) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11476967587) (lf 1053942377691824182) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047702576) (lf 8043681230626878980140) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 101166479269930) (lf 15101321375) (lf 15101321375)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1071967772726902858) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1053967666459263076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081639) (lf 882806691161735176) (lf 16712081639) (lf 16712081639))) (node (node (lf 3288473613) (lf 3285391) (lf 7453340383171314171946) (lf 3288473613)) (node (lf 1080969475564880016) (lf 1026938369496236056) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901350691461298454544) (lf 8265105225299742343240) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 828752500785184780) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738740763) (lf 100059182333963) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 1117002666804314152) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843415) (lf 9150621013826612281444) (lf 1843415) (lf 1843415)) (node (lf 2023607) (lf 8781559987581718446100) (lf 2023607) (lf 2023607))) (node (node (lf 11611185315) (lf 1080966174479351866) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 8855464070661142249516) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 6272523563778688778248) (lf 15101321425) (lf 15101321425)) (node (lf 3408153) (lf 6493992588950267789338) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 7453376403172240179226) (lf 1106053)) (node (lf 1035927981061849222) (lf 981894678989979720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819))) (node (node (lf 106507) (lf 3490125) (lf 936849888569327652) (lf 106507)) (node (lf 4228259887) (lf 126450682626072) (lf 4228259887) (lf 4228259887)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288167125515646877738) (lf 8191291192222633558024) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5570256915) (lf 3473785) (lf 8191264192615101841456) (lf 5570256915)) (node (lf 12349489316) (lf 1117021358502264856) (lf 12349489316) (lf 12349489316)) (node (lf 1728707) (lf 9150611991234194735176) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 7674728317161321299980) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375596055) (lf 900814492802809900) (lf 6375596055) (lf 6375596055)) (node (lf 4362575917) (lf 6863008545114027376684) (lf 4362575917) (lf 4362575917)) (node (lf 122610379350171) (lf 747680009367633942) (lf 122610379350171) (lf 122610379350171)) (node (lf 1933532) (lf 6493992586751244533782) (lf 1933532) (lf 1933532)))) (node (node (node (lf 872488965) (lf 3522861) (lf 909818394931970086) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1117002668079775816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687883331) (lf 8855401025763917086774) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 792721504474628104) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3342687) (lf 7231916401692590342182) (lf 94567463469188)) (node (lf 16040452263) (lf 1008906378532012056) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8265042170506912530496) (lf 5436465227) (lf 5436465227)) (node (lf 893035) (lf 8781316788803793485836) (lf 893035) (lf 893035))) (node (node (lf 1220741) (lf 102263909990407) (lf 7453367415764194721854) (lf 1220741)) (node (lf 11437512784544503480342) (lf 1026920777309929512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832672917) (lf 8855464093750886432854) (lf 14832672917) (lf 14832672917)) (node (lf 1007699) (lf 882793497827508244) (lf 1007699) (lf 1007699))) (node (node (lf 123156108132496) (lf 963870385144250422) (lf 123156108132496) (lf 123156108132496)) (node (lf 12953575611) (lf 8633913990591875072044) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034719) (lf 108862389526598) (lf 53332690034719) (lf 53332690034719)) (node (lf 3318163) (lf 7453277321781414592534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 122058140024926) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 1080983766665396314) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120453701) (lf 8855473083357955145782) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 7453232278088559411208) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 3424615) (lf 8191246172719034187814) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1053947873035026456) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040714443) (lf 8855446067257749012544) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 828747003226963980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870386419851398) (lf 123154362794008) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 963875879145439272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716439) (lf 9150639022727563657306) (lf 16577716439) (lf 16577716439)) (node (lf 8121147495) (lf 909828289731313684) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013854883) (lf 1116992772475125814) (lf 12013854883) (lf 12013854883)) (node (lf 175926223011888) (lf 8633977040986658373676) (lf 175926223011888) (lf 175926223011888)) (node (lf 14967038159) (lf 111063023394890) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 8191264178321450680342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134925950981) (lf 3293509) (lf 7231871364596804927524) (lf 40134925950981)) (node (lf 130304007577771) (lf 1053968763756265483) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399365) (lf 8412616119798322495546) (lf 14027399365) (lf 14027399365)) (node (lf 16175112393) (lf 999900281473581064) (lf 16175112393) (lf 16175112393))) (node (node (lf 5436219409) (lf 3408241) (lf 7674737340853250474026) (lf 5436219409)) (node (lf 3691405347) (lf 1008926169741606936) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353737) (lf 8855401035659521736776) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943847) (lf 6494001588452941152268) (lf 16040943847) (lf 16040943847))) (node (node (lf 837756402512576650) (lf 109960223064104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 1117010363385823272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868617) (lf 9150639029324633423974) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929))) (node (node (lf 15369281669) (lf 900825483422728199) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 8855491092258906521644) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 7674476113383164837896) (lf 15101304993) (lf 15101304993)) (node (lf 3162395) (lf 6272640667264605274138) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 747687708834709540) (lf 1597573)) (node (lf 22542605918217) (lf 1026930675263766600) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418382426180) (lf 7453160220494521352200) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1155211) (lf 3342673) (lf 7453367401470543560740) (lf 1155211)) (node (lf 7449468971) (lf 837764092583575576) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173398212746) (lf 9150593969139103825978) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411962059) (lf 720657313635139596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 3219847) (lf 909834889216999492) (lf 14161191059)) (node (lf 12349374612) (lf 864785690750451752) (lf 12349374612) (lf 12349374612)) (node (lf 14430134419) (lf 8855491107652069310536) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 8191264172823892541452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819112095) (lf 1026915282369413164) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 8043600165833586163756) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 936831193717538838) (lf 122610245001371) (lf 122610245001371)) (node (lf 16040845503) (lf 6272640665065582018582) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 891806195445710890) (lf 1409392645)) (node (lf 102816082665643) (lf 1008923973604081750) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217821735768226848774) (lf 8634058111277509328950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 909815094786473992) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647185) (lf 3473761) (lf 8781442903887011250214) (lf 647185)) (node (lf 62125695688745) (lf 864793387331960856) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302214727) (lf 8855337980866691924032) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 6124994649384040972300) (lf 7584194605) (lf 7584194605))) (node (node (lf 30238650343447) (lf 126452897726475) (lf 8781560010671462629438) (lf 30238650343447)) (node (lf 105015777091735) (lf 1116992771199516712) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 8855491115348650704982) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 999887088139354132) (lf 679987) (lf 679987))) (node (node (lf 123158188531856) (lf 1008906381418037302) (lf 123158188531856) (lf 123158188531856)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 105784551419033653416149022) (lf 114359947665488) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 936849887629803542) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3277119) (lf 891820489096872004) (lf 1105927)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477224663142154308) (lf 9150666024534118629430) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 135805726941383) (lf 7305676339897124077576) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3391851) (lf 828759099868315690) (lf 1433735)) (node (lf 106114751766673) (lf 981894675969933336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 8855464081656258527296) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 765699906978791436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 153933305790472) (lf 126452897726488) (lf 153933305790472) (lf 153933305790472)) (node (lf 16711622839) (lf 1116998268757737512) (lf 16711622839) (lf 16711622839)) (node (lf 16577650839) (lf 8855464099248444571744) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 7453367392674450538516) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 963872583899070522) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 8855401020266358947884) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818512) (lf 130854232694894) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178773) (lf 765699907918315546) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 6494019616045590200356) (lf 40134926082057)) (node (lf 97318390243469) (lf 1080992562758418538) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 9150485882748046737466) (lf 13490495625) (lf 13490495625)) (node (lf 136355549855972) (lf 7305793433487435923464) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 14026940557) (lf 3506545) (lf 855785096081817648) (lf 14026940557)) (node (lf 1532083) (lf 1026943867054456856) (lf 1532083) (lf 1532083)) (node (lf 1080987069898670280) (lf 8486484168583169130568) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911023) (lf 828755799320117260) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539877081226) (lf 123154362794024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1080983764853276712) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950537) (lf 666607519896076296) (lf 16711950537) (lf 16711950537)) (node (lf 25233924212) (lf 7453178242589612261398) (lf 25233924212) (lf 25233924212))) (node (node (lf 56627600613411) (lf 963875882433953856) (lf 56627600613411) (lf 56627600613411)) (node (lf 13624729795) (lf 7379535399074901999670) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 6124985639985762959368) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p41736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b415480e8a5b7064404c92daa5bb0ca491752db822a4b661949274a5af035417752d5a4ee20a2969c22105ae472490f52cf896e01841f892cea5a30184967c45b08751f5e3eb80caa45348a406547d78fae49dc04247dd8fba032a966c68d09211ece03087b2a5971f4c06552c9a446082295fd2bf0195241649289050e814b1e39082eea58b018410f803b01014b0e1b883a8a58349dc41e525587ee112a917c06124aa22d440c8207001e0014917525580c21f3c3f49254a493492410652bf8fb2217e477885ea57b1c8417552bb84b20b9a91ac015019648d43d7482d916a20b295cc06b035615640a952b78e2e463295ac119251122164318884a5670f6438b82eea5632184957c8b50ffd4ab63ea80caa5574a641eb5241839a4902954c115028d08de1b88236a54f14342da858aa42701b490952a5813608da951c39705820f5a427c925109d4a86477882aa53f0c54146529d81fa09fc173529b813e03f413f926aa533244c43452978552084a3bdc77b0f2624444928922904323f4410529581a2037492852138552484a949c5090bc122a649288a890cb4934414484d909a24bc4324913922a244a948c7db0195471e1ae83e2904b20948e382d0a4cf071c933921e8f8b0f3c3e2884ca51f0f9c946c0fb242d4a2e26880e88f7703e43dd528980d606a419f8150a50f0f6c08081b4a50b08e4941c0cb246a209a940c91d104949fe07c808aa4fb01348e8527b838e18f41075279921a205293bc90d0f9549b6032822124d949d603180cb24960532939c92f109949c6084926f8bf606f2929c82724a60b4a046c04b011949b601c8080a437486c16951758e821e4c8ba8902a4d7014c0575269813601940e3925924cf08e4932c81324c7247c4135249a4922052930c06524b14916077826905a51eee04f8049015d1ede44280cb0f761f723d6c81110321eb43db87c71106491243fc7d701951ece06587d30fae1eb43d987c710fe49169228084a4bf243443f525d9022496292dc819116a220a92cc1c7041132a611a8ca8a4af0fc42a18440a4ab02040018146a33701348cd42d585aa032a929c91f10754946025808aa49f029426580e8a48f491c065524d921a1f92925c7e5249324343eb52478fb247040a342d58fb60b5441fc7b7107d4916003843aa42f027c90b47e1923a1f82921c0812433032c90c87c6a4830ad4036833d042548fe47787fca47b0cf418b522ba456204291dc18f028d48e648e88108ff3247c3fc487b923a21ea91bc0cb0ff248d648f87d4a45348a43ed417b814205ea919c0d105cd48c608c81508fcf1f9c4778816a45f051c040922d8fc248ae48e87c6a443028c91051ad814a46b2914c207244f1edc40c52258092022a46fc92511bd488e40c80cb0f6e1f6a910c2b104a5487e0e38206a43b0b4490dc0cb1072486648e87d2a42f0144057521580da0ad4909c1cd04254846034809091f701b415a81cd04291efe3df88fa88f3013c23c520f8202022a0bfc0a102fd212e37787a28f871f0c425520d83ae07643a7486590ca0f42905c7570ef148260b581848f7b244c3de8869079d481e3ae84310a8d481617e8318a3ff1e4c2f191ff12451f0646087c110da0f42901d1b100651f163e28864a4032194421c92f108547fe49288baa3fb050c19951fb84060cc2483c9070e81229e453892f100147e63b187a2a3ef04241f347f38f821fca8fac8af118621528f9c92f114d47c62c591ef8e8222ac48a8906914324bc45051eda3d21d3a8f5c2e505ba03a28f4c02d005e186a8f3c1dd056609428f2c761028615228f1c2b1049d47861578250a3bf1de48eec5df0a13244c48a88bc89ff13fc06a8508a3b70e241c691d98146073c1588250a39b13648e651d7876e0e228eac5670ac204aa8e9c0690206022a8e7c5b1239d474603484870121473e0dc81b7033e0f828c4c3ff231147362aa91a2a397029426983ff0945472640891c7923a20e242cc91d10b1471606a80e5036d023603481010119470e44091c191de1f9a8dfc44d237b1924329874ea3770bfc18b51b98eda468a8dbc0db01c200ca8dac7530c4e46ce3c988cb122a249a8d8c1d103a61d3a8d7c06f09a6112a8d6c4d5094546660348109233146ae08091a9833a06d28d3c4dd01d1469626791a38342176a8d0c101233f01a4045519d8202463a0dfc0cf01ba06ea0dcc1bf01a206e28cdc0692333121404751978be646562678506a3270bbc07181baa32301a4081808ea31f01a423f808ea31b041c1ef82eea3171d8c3b5867ca3130294269849aa30f17e43cb51858bd61e5a8c1c1a1036e17b43cb5181814a0fe48c04463899a01bc23183f7089911e6034810508f202328c0c4cb093545fe266846f089545f628e851f0e9a45e418b517b8f260f3c491892510cd45e60fb81f1006545de3c3848f0d6e16243c988a722eb24bc49051738566094a8b8c1d5049d45be3c386b7091e1a528b6c7510ef618848b5c9111193249446451698f0e123c2c7516789e213e4074477d8ea21d643be5165825205e23bfc7510efd458e3a8875b0ef931b61cc839518d92f261cc839b1791458628b851900652e4635c8b90a2bf1afc163870ea2bb1e2417a839f07220dd28adc1d5055e086a8acc7870b6a14342c45157858e1afc1355155840608923bcc7510ef1) (ReplayFast.packedGroup 6 0x8741348041040e206440888b5123a1f6c3da87e91072032c00a814d05a60fa421984e30a7643d48bf90f8a55f0a5c04d81c7255e3dfc7658371047a20a4486880f1f1e097c0e393031f3a087402081eaa55f49747f58329038e026c032829706e208f4414890d102a487c10e92a9a0563bac8298181062a3cea92ec329038e026c032829724ba3b6c12f82391052243440a921f043a49ae8d0804d1fe949761948195038e026c14b837110b949560348ffd1df6060481b8f49020249428d2c19100ca0ca495451378be64692231c04901f2467a1d6c3ad08c64344885901321de39f47e391372235485e3198422a26f485c82e445380ca44dc22987c70c6e247492e51378102022401e845524aa44da90bc18f01e6071c04c8221052a019407d926b02b63d6c90b8b9f04b244f411c8827123e1f5441d930705a24abc89d526b81e6071c04c829524d608e4414890d0f9649b49628f5b264b0c5484d526b81f6499604f825904b649ac84d486181324992231c3ad08c642ec8588e571ffa0dc40c88861206d4afe413891f10b60eaa958c31520f5218604d829701f61ff44308fcf973e436a430c827123e216c3ea92b08ffb026c04f823d0476071412c926b20f51f9608a819101e601841b8809b052e1f940b885bd21b640dc07d8b9e8b7b16f40a687e926460eba2dec5bd257e0eba3f2c06101361fec3fe890d11de1f9441592a90476056c12c9037251a3d22231c3ad00ca0a8443083291efe3edc70f8faf013206441108371038e08f44148827121a247c3e588150faa216c104863708c63f5c7c7819101f606847e79321879a06d27e7c2a10755118e07980cb096a4c1c26284c91faa3f3c7ec80ff08c63f2c7c7803d010a115498fc715263717ec2834861854201944308e2d2012400c7bf80f30442026c0e38195243e48bc7f5881502b624347958829251a096411c4861854202640c8886103220a8404f90e11f5e398411080f3208248bc07d815b1e9e014405852c383724a862fb8796973f06842f881b6875b4a841d68b9f217642c472b8ffd1df60a5c04d83710322097c11d8827123e1f5442d90372562436c96183cd264d4b0e14b83aaa563018414b930721b20eac957c3cd24cf17ec0dc4b9f86524c947bf43ada542499c9508b9f013206441d690bb21623bec14b837104be203411d43ad8322026403282a1075a39ac8708fb71e0e0dc40e3811501da00dc11e8829104e243448f87b10fca20543ea8015029a083c06583e9086a14ec31b84b5221e47360378452875b0a840c88099075a21861b881c710bb08f4406c827123e216c1d743ad8542064404c85831f5e3984780822101e641041d6880d034217c496181bd239a176c08490f50a7643e425c92da901b064415080f3044248bc0ad8f4f21d2410401b8065013243ec0dc85fb21f24c1c3e98315123a420c40681c304d207aa1d6c115054201940c880990b060f3443090fb034217c496185db0a760eb40a6924d10b9218608a82a100ca064404c83ad10ba218448688b50fca1f6c0a685bd01954a86868910b202643bc73e8fc71e22019414a8099038e0884079818f022a00dc12f823924d220a44138637121a247c3d887cb0faa20ec00a808501960b4c206842709ca44dc89c846322752e7e9958b9f24cf3ff471690091db6400c03282a10442025c12f9266973f4cac990809903224ca40c8809905422e7c8708fb706e2071c08a926582e24a8411e4b9f854201940c88b9f079a4abc11080f3263e49947808115006e410495885f1075a217448687cb0fca02140a684550a761e0c2c052c380ca12d426c84dd249243d431e90fca5632ccc28a85aaa55f064404c8e611c3e0dc49618115256205c25cfcb9f255e4c6c110931f265d4c6e730837107162ff2957d31b24ca0454957932fa0824c9e2f881b8a55f0a84032819101320dc495752658542019404c8faf1d960dc490f825f24ca08ea98dc2a10322026411082c11cc2387c1b88115264d2e7e98d8c3f182a4cb462082c7173e1b2c145532d8dd21e9a995d32b1ffa0ca47bf532b813206449929329a17642c47d38efb052e0dc408a825f264f05c411d92a1a5421ff2992c1910132019415083291f6e387c7d78ecb044203cc1b881c7006e097c11e8829104e243448f87cb0faa20ec04280cb05a6115425a870309ca3e3c7ea81090a054c86806911b262e4c848635323916a218298fc2a100ca0644961931f243d4c861508065032202648748fbd263a0dc408a92afa43e05c49578818a63f2054486885ca63b44141108e72a63716ac98cc7450f494c5e863931586523ef2447c863111d474e02691d28fef24743fb53138142069c97e5311833a03a2987c1cd03f14a0e941823ca2e7028c8b9530d80d2013404745878b0e45d2985c4d90ccd4c26338808ea60f03dc25d80caa60b01248d047d98fb2032a981c04d23414c06239808ea5ff042c26680e8a5fb042c97dc4cf01d14be60a8801b241d4bde04d9274a5eb150429e9174a5e721ec3e347b780c202743db92cea5e31fe443e52d380c24b4a977c3f12599492692480caa5db0a6c90f52eb90fa222e48f888aa5d3028c15380e8893f029424f52e781fa03a2972c06101961f4c48e87c7010a001496452e385c603a2970c107036d492e065924b0291128e05284a2a5bf)) (q (ReplayFast.packedGroup 6 0x1a4e3c286928d231e1434845918f0e16422c6c7870b1916263c385888c471d4c31146258ea61892103c065040d08e604d823882e302640b8443d80ce10f221dc067087510e603384388883019c220443f80ce10fa105c0650415083e032820e84130194104420d80ca08320a6c0630299052603181488297018c0a5414780c6051a11ec09b0479124604e849086eb1e241ba458f8f0e163a2c5c7870b150df63c4837c86f71e241bd43798f120de21bbc78906ed08ee04d823a91e70e5c8ab46278ea6189a30fc7530c3d18863a9862091e301ac92848e9922a241a46bc91511ad229648a88a4908f245442347f1922a1fc2465c9151195238e4928920912724944494833924a20ca401c92510051ec648687b0901f243440748c3923a4b2a3d5c91d0f5521c648e88e890df21c4437485790e2215a41bc871106d208e4388822901721c440547f590e21fd2460c8c3118122be46188ae912f230c44b488991862222404c8c31011237647e88e291b323f446c489591fa2252443c8fd110d233647e88cc8f7324bc3dc48d3925e237245bc92f11a5218e43188f2916b218c45b489f90c6227a43cc86310f10bee45a82fa91df22d447848b391de22ca3d7c91f0f5d21d648f88748f2724b43c9492392561e4a490c9230f25242e4908792921324a43c94903924e1e4a3a0c90b0e81210648487408f73240c3a042fb90820bea00ac7b900291ed63da80148f631ec400a47af8f5e00523d5c7ab00294a1e1b88191053a0ea291dc2b10dd20edc12b520f80ca4bb28f3c11500c648ea8f1c06d252d47863c392a6a35f067c943519d8146479a8cdc0a323c1465e05191e2a32304248cb449b814a126a05bc09f016d084e0368212893b029424e44a1814a128210dc06d0435085e0368216842b01b410a421980da086212bc0a304ad093e051824e84a3028c12842538146094a8b8c0a322e109560518254889b01bc226415180d605420abc06b02ad05660358158812701a404940af813e02ba05ac09f01690556035815482a701ac0a9408f80d2023a8b2c0a122c905e6050817882ef02840bb417d814205f2227c06f089d11460378450889701bc225515b87fe46ba41dc04d2321209e082919a904b013c8ce47d380da456a065c2b92515022e04580cb21a21f4c82e47db904a08e23eac4c50aba44e23e9d013260e3d6c3e981811e211f4e9838f5b2026024473e910b033a43bc03581570fa6064c2ac913c8fa700e411080f30226071c04c829500ca15742ac9139243e44f2048c06b0121032e04587db255e032c90790088f970c5484640cb8fa63fac81b904100ca064404c829700d60dc40e3917f047a05440aa8829104e034407281ab121a247c3e587d5107638fc07980cb044203cc03292f9006e097c04282d308aa1384381850320d54be678f84c524b3157478c4815806e0c5477947d3902a400c8588e61044203cc032819101324c1c7a7819d052e01ac0a88157005a006c092812324b2070c84190e90aba157c2ac90f50e9e43ec26280cb0f0618b43e9836503f224741e6825910720b4292cc22101e601940c880990072044c14b855d0ab243d487d921f898a032c96487d30faa247448f87c70f5e02142158014902b4c1c0ce829700d6026c92c8f2b1ffa38b476d803900ca071c079822104be08e44148827121a247c3e58815107649b490f82d1025e0e940a8802f25f14966983819d00d64ccc0a8829701360dc40e3823d104e247c3ea8829121a20543e587b100ca0644017810f266a03cc11080cb24b212d431b9337030200e400a8085086a11542268f18a66f18dc25a8eb1006e0054042843508aa11347b253359c1606046fa53339df64cc60c08f48a60f0674918c06b24614abe04592af252a4122957c7db01164abc8018e61260e4102997c61700654cae18a9082a60f067407d90b100d6055c98383cd21d206f42ba8364a60f067403581510036055c07d822100ca064404c8297016703cc04f855d0ab243d487d84c50166487241ac8fd10694abe3ed808b255e40dc9838feaa65301440585307838e019404d829700d606441b8823d104e247c3ea93071e7604640a88155035638fc07980cb20da13142ae9066a60f0a5c04d81c706e208f4413891f0faa20a448688150f961ec40c88065022638fc07982210072032c92c8015010a12d431b83e9085611542269066a4db03cc93652f9838e019404d8829104e243448f87b10f9620543ea8015010a4964065842b08aa18dc25a844d202d4abe0459295833a01ac0a8801b24fd02ce12c80b2a4ff03ec058c09f0161483e783920f20924956035819d02a1483e08c81811ea51f6e04583ad0fb63fac8bf806b02a24a5442e517f8232217677581811e75206611c8827123e20ec99082d09023097c12d8ef28fb70124035927e875b01ac0ce92f881170eb404590d12216404c8778fc720ba02360e38115031e026414a8065260a3c44077825f0472209c48f87d50196023423ed3032135023614a8099038e097c11c8829121a1ec4032821d008249a400a8181086a3d6c89c847301190246024920e8117022c80490bb21c23edc04c819106e20a840e3832910b9022e14b846324aa4abc8018faf1e0202640c881150652138c841804d00d2022c048810508fa43e425690f289c703bc03280690386) (q (ReplayFast.packedGroup 6 0x26c11c925324c61c1491292aca59b2044045809b05260ff40e3804301e64b2490f93291e75138e12d84e2a43f0194089803902b63e3c829833f0352055c2ae855920ce41b40c9921ea593204402192c9259a414a968c3eb20cd4b363e584e2a593204402187cb2056014c07983fd038e0194149809b01163cec93687c7250208e411e825902ca02bc46180ff252f41ac25e9225897641bc3cf906c9023010c07983fd038e026c045819f01f6204423c93011eae056c7de819f1b060d2418c4dd9831e4ab425d85f11ed936161fb844c902348944084d83a5f20542408c479212a1f2e079829304b64bb223cc0fb03db067c046c3db0369010e1fe81c70526026c045839d008602346dd8dbd1dd6097c0779336811b07b407b80ef1bea3c7423c8f15038e0a4c98188111de608e4023808c83db071c149809b073a1f2c6fa8d831b0a097c3ed9253266a07b473983151c951f2e1ce8101235e1f2c6ebc04d233d1f2e0e382930f9620449298dd71bb23c340f690948087010c97f4e95a52e20a2021c08b008603dc2318e911ce603ec0cf83db24dd382e15c87a0808703ec04583fd08c6494470580431c96014c9648e94a4f70cfc93d4e9580a603ec0cf81c70526026c11c87db24a620a41e69279037a081c1908e731d2a3a4496891869d2b1c1474a82b9259a0f2a99ec3cd03794cee1f5843aa6731db43d053378fb6494c0f692a8a66306a491841ed847220a44078041030607b435d922ca64321bc3c95309833e06d23e5c09b0f961f6c12f8ef2a6034a3412c93210fb54bfe2318e3ea4a70a4c92982388087071c149825b0472071c414880f00854be609183188087010c0f543fd87fa40da977c367079a0f2a976c1c500764b6e11c92d501011f2e04d825b038a1f6a1fec3fd1df61f2c96d8e57044641ec863831526654b6e23e93308f973bec99887cb218d4b2e08481b68f973bec958825f052601043e5522d8f2621bc1e843fd87fa48b4912907aa45b088c9828e5687fb4b2c045922d218d0fee1fe83fb0e9d4b4e0c988c2a5a30a14057522d86420cfc9288fa71e924c1472b80f302b600e4040922d23cd4b2e04590c707b64b2a966c30f07194b2e86392af8f060d9293dd28902ae048c1c683cb0572442e3b687e58b961e823e5c1c504720236414880f03d5022e04583210fca023488547b5843e1f2a23ec1010167012c8cf408d811a41040468feb0fca022c19081c7052a02cc23e882924f2081c10e808d2551138e18a902a88fb08e493d825f1db502363f2808d08fa087411090832606398223ec08b0fca023480180b31e0211f4877832109c639843da90e8a4bb04242805219a43249b23dac03701de064404c829500ca1ed491387cf2522021425a845509c243e408485010a0617cc87d84c90e2a43f240bc89712451ed614a8321040e070c8418181062a3d3a271c4e32606420a271c0ef052a070c1348207247220e416883cd235511f6877819101320c841a88faf022a11f47308221064203bc14a81910132045423e8e61245e056c7a7803724d210b60328207102e489c8e087cf2522053425a853b010a1ed422a842d07d2112c87a447d852a4c0c2719082811b1f9414a80b301160c840e3808d08fa3b6c12f8239105249e4103821d04423fd49818e2c88fb071c14a927b105220ac93c885f040e0874110925d08fa39f292ec221043a4a1c1e691ab1c964c7418a9334811b1f940e382950166022c190808d20263b6c7bf825f24ba08e4716882904424a5e93c920e811b071c14a927b105220ac93c885f040e088494b8e7d011a3f1a94bc29506e206441d7527b847a08e41b8825f1e2102ce3f2808b01660c84885d10b20120644870880d86e20a740e383588167118c3f2808b101a400c73080b3208149a60e1932a81670a5411080f324d2067407d90ef03220264032832124a23d3c089803924f6070c841805321d24a5c1069193244e49fc3e781bd010a0f341b084550166160294bc05301f603cc94b887f24ee0214957921b2593096405752af88aa18dc38192a78f061a1294bc19d24fe0d740de527f8be217ec87d84bb21f149ee9288f4f007203cc110829500ca081c40992270f9e4a4425a80850f5e11541f48427249243d2934d0ef03220c847d7922f02b63d3c928c05124fd20363f284630116203482e925124cb088471f5257847a498c42d5251838e0a54190920f1026498c11e83711fd520360e38295064203ec4068e7d0442483c409926324ca08e2924c55d08952036190880d043a0884725922580a649fa406c0fb038e0a54907881324c608f411c837104b2096c7fa8053015d0d66406823c86a30d443a383588ffb496c21d47e581160c847fe90d1216242ec1b8829d03221f9477d825f101a08ea3f2d0d1216242ec045832108c6395c81b8ffd0fca3e9c0ce819106e203ec14e81b50ffa0f34415885f075116f60cc85bc8fb70a4c3ed51bf80ca4b228c9c0652491455e03791be8f6f12fc3db492f852a4b4a3d6c0670f5908de04d8236925b0274966492b813a4bba494c2a125b5249e033927a924b130492b4921820e464a48fc069261124760379300922b040c912490d80de4bfa483c4b925a123f614d9268810b0184042408180c20202043c061010d020e03080828113018404446958f0a1a5234bc7850d2d) (ReplayFast.packedGroup 6 0x19403493051e220dc40c8823d1052498c92692ad234a12d4765819d01d20e2c4a34fcf8322063c7e3446f8476010c156934b08de39f46fa837126a20a0c1c5934488df4d5c156829b038e026c0328fcf269a3c44790885d06e2012c11e9263255a131c78c846f011d3f3e156829b038e01949a68fcf1e394d5e0c8905ca6ab21741b888f1047a3b2c4149353a49a46929a8c7bb1c7d4d2e021934b269f038c0da534d809202c29a5c2d907be3c343dd8e729f9f026c7888f2106e2064425e92828477010c7e7823aa693016c31983f708454d1e3908502a6831c7c3cb50dd85021e5a7e7d037020e216e1ee930890b30a7c43f47f7820e1404281871f230d08ee7fe90d1032242c41b8829d24a6395c7e78efb01da00dc03080990086060481b8f49020e1fdc041845510b241ec42d90dd05ce0964140823b24c64ab425a84e121b2461c28050dd808640dc1ef90c690b7041c868806101c6216c8dc81b490b743440c88371053a026442d885f0ff2498c3ec823d21ba003c2c1817090b3041c0768061038a431c11e83df24c606d495680e3231a13849a047f7a06e041c0c08f4921a206441b8829d01da018404c87c70fee4a0442c88c3047a08ec007825902e2160c86e82e723730f341ef928706424c1c98b50dd896a0ab486e84bd0992436486d85f323721e8a7e7cfcf206d4d163558aca9f9f494c72b8043218e42c407e8ffd07be4d0c86c80f51f9e4c248684fcfa53641ec0e28099053a0dc40c8823d1052498c93b8fcea68703f4390892105e243d62fc82830f2d3f3e94d907b007603f403092ad010643d486c84bb1f9d4cce0d683caa34f014c8d350f588aa03f41ef872105de248407385f921e9494e7fe9253266640da9a0c72121b14cce23e9332a5fb0b9c17786cf0519494e48a8042876b0ed4074521f855606b497e51a784fe02ba3dac1ad0f69445e30886aca20b0fac21c491580d22452046c6cb0519010e021808d2209443e431881a819706a403580caa1c318dc2264fb782a600bc225408d808602348744f53869e0d243a74f0789b2487a3dac2b9234d0ff630586ac811b010c046900c8117136422540438116010c1fe90bb2092438480480991e0e0f6c8d78e6b01da00dc0c08f53256a3edc0c781150f6a067c0e3829b00ca06e40da85fb0be2034c06a9115222e4be425d87c710fe46fc04287b10c6e115421583e9089a443a90cc62d0e9d43ce95a8eb088ff47cc45c85de88f311fc90843fd87fa0a54021808b08f2400c76d8feb038e097c077819f047220a493b91af1c5a088401b808524a613a44088109203111e61fe829500ca010c045808d1e02410407783db235e3984110847921e63ebc19f92aea1e70f6c0cf8099031e056c7a792711e0200dc87c921911861f1c042845d0a6a43ca23cd1af1cc20884077829508f23ebc95a927f83023d3a23cc03701021f1c1ed819f013201940c788c3243243e4084927f03790ff67fe83fd2161010e045804308f2412299fc4cd08954cde233844aa1fb014c05850f59b7a43d287dc4cd0a0143d607d85029b7b1c6c3cb404388c6022c02190b11cc236f47a79251208136f68208dbd21f203fc80180f301320a54032809f033e0f6c93d8faf031e056c93687c7118643d487e84c921f64c062f981baa1eb12d415c80e900de1e7c87a84c521f536f66de9040a43312f425d90fd0f3e43ea6dec0f32006026414a8065013e03ec6de927b1f5e063c0ad9218a4f70f6c07d819f24cb49ec0de4dbd9b7a12e403790f4850b0a143cb4de381fe02c20f6c4550a05010e6f1846303da03ec93281ed01f6010a97fc051016d4b360188422a44b230c3ee87c7110a4892964c053016d010e0218fea83db378c23181ed044202347165259a36207e2912c0851e3f001c21c41ed8116010c0f68fea9c1701248cc4de387fa3ff26f0c543029936f625d8dbd035a43ea6dec4b5097a03a415c90fc9b77215c3a048199c160f2a271c55902ad02361fe808b0086087404692a904420874271847d1c960c5498e47db87ee4732271c4e30f973c340c08f5689c746bc99a408d84424bfc0cf80fb011a4c1498e418385fe0e32021c3fd038e026c045839d008603cc27187cb1b7636f4775825f0fb6494c35e818324591f2e271804307fa022c40c80d3021203cc0e382930f9637848968f0d04be00dc11c9253105249dc27480849bc349640cf80f3038e0a4c04d839d07b64ad497c87c71e3e097c01b87db24a6021435e818309d20f446f08de326413c7e0cf81c700ca026c78e8ecb031e4b241b383cb0642483c9139291097612f49128f1ea593026c11e9263255a12ec9938f1ea4b3071c14992591e1a097c9649281047149660cf80f3038e0a4c1ed92f90f8e4b247588f1d0072056c0428ecb08b60cfc92c8156a5931f1c079825f006e494c042818109d23daa3e5c0f3038e0a4c3e592c8902b020401b8f0c8f971f2c0cf80f305260f6c97c87c70102205496652f9838e48e49408207047a0c8496dc36707954b36079926d010200dc75852c99e1a097c01b92da9de73bcc18a8f0ca44b1e7c790521f8ace473240cc3fd038e010c045819f1022138c0f68f0c902303cc149809b04be2062271c04301e60ff40e382930136022c40892c9243e3cec82992cd01fe41ac95a8f8f031e138c0e380650526)))) (q (q (ReplayFast.packedGroup 6 0x4a721d3c16d201a03f4155829b07b24a747fa92c5074e1f1c0c692f8874f0aac14d809b00ca4bb496282590f8e0bb446192f9235e06b480d416d85560e9c0c6819302da087c3d5909520a644bc08383dd05ce0a043cb85ed03751eae1d3818f02da087c3d592a907b20e9c0c7816d043e1eac0c6810724ca3b2c85088f08f572ac4213416d874e064c14d81c701360194854881526b23bac836803701021f1c91c928124c208f431b816d0f561e7c1f4906f0c7a3c1c8334fd989b2473240ad0a91fb20e9c0c682ab05360f7440a50a99fb20e9c213818d05560a6c96287c71e424be27ecc3a7031e0634155829b07b24be43e392c5010200dc01c8ab121e63b2a558c3d905564a747ce927b20550e9e14d81c700ca0e9c5588fd9020e414a80ec46708993f66155809b1fb24a44416823904b23c841734fd985563c8417787210e2e44b425e91309e430f748294ab19562034479083d90556026c948887f105a23bc926823d04720d9c12c936307960ba4190870323ce1b8438b8fd89e43042c083929695630f64155809b05ce0bbc12c82391052498c93b92ad156200dc04184e126ca1c848354ab18e421c5c78e84bd1e41205697c87c710290e9e55883a720a5405603581a901d10e9e1d387c70536071c940823904b203f415583d905cd0e9e07e82ab258a0e9c1ec91a721292ac6155829b07ba067c55887c725f2087c1d34ab187ba0aac96283a6884f4a6c84a43a781fa0a6c0e3809b00ca4a7417382ef04b21c8438b8239214e4db4854416588de08ec14d81c700860594809934d084e06340cc81951fd6406c7bf8107202a1f1c940823d04720e841d38259201a0f7c1738ab1055a0d143d15015820e3b6c01b92c501063fd480683df26023612213c46f02ca010c11d934d084e3faa6c2d01908aa116c22e901726924052213d0131b0a403410f8ff51db600dc14d81c70136019408383df062a109c04187c72502230c11c825905e21c8438b9019097a4072213d00d020e3b6c01b8f2b2356115414d81c7013601941948111028e1f8c3f491c10f5e489c3ec83e9084e083c25a90e1202d361676d80370536071c6c28081047a1f1c91c920f073e40347f583df15154dc694d8ff4a69b03f49a680fd05364a6c7fa92ed04b202d29a6c21f234e3fd28d5cf251efd10ce3b685cb0f490596237823b0086059407e810720ba4d5c14d81c706e208f46c2821f255105960218165031a06440c99357223644f41ef85f103790596237823b02ca087c02184332356426c9b8911aa357010c11d846f02ca087c21992a904760a6c0e38371047a20a492691a51056217c021846f02ca087c219909f21424d3498350a1843e3e7418a8fbca13f3c643e58f25833a10d278ccecb11e306047924433a6e60a6c0e38371047a20a492691a5086623c478ad29b205523c60ce929b212a10d61ef81b488674a6c7ce416588de08ec14d81c7008610cc0c884351e2200dc0b2443583224d5c14d81c711e24a347ad803902cb02043e3928102ca08f2219c043047611bc219829b038e10d46c2823d06e23c4401b80810f8e48e4907832103023d6c983905c9b0b0a6c04d80651052498c93b9279255a02040449261096a00f401b8455085e18dc78a8d851e3110d6021823b08de10cc84f829b11e210d482e4453a4020f3a21ac09f00d60a6c0e3809b00ca06749468f5b022600e404087c72472230c3d59261096a0fa421a80e922720ab4229913f0ace132489e509f8536071c04d806506e208f44149263253649dc93c92ad258a02040449261096a00f422a842f0c6e427c6c290a088670a6c0e384331f8e0dc411e882924ee4b140408f9d006e46aa9b9d1a7213510ce14d8fcf245e0ca488d81150866426c8d393719e22060418a8f5a88670a6c9178329038e026c032803b258a1f1c3f0923911861eac0a49261096a0fa429d84330c6e473489c51aba5363b2a478c25904fe4bb484d446f8476010c23788f1235638b29b7c6f90f4146be26484bb203a1c6480c51ab9fd646bc80640b3820602ca478c8f123564da29b6d263097a4ab29b5c7030dbd4da67398e3f26cb0f649845351a6a24ab2942d28505cd4d6e00b80b0a35746ac9b2935aa6cf00648cf535b814e4d6a9b2c0a726bb0f74155930325f946ae8d5935ca6c706a415583d9067e0f2a9b0c6c726bf1ba4355535d88c64d6e059885ca6b3063c7c751aba356024478691a100364a229aad3051d9546ae0cf82ab235e3ef414d81c700ca063c8d58f0ca6a30b9c931928584b208e28d5c0690136027c3dd80e904b212d4942446f808611bc478c103020e38fa237c23b008611bc8098e2d1fd64c1476d88f11efe46ac935c3df201923c6194819511e211f479548f18536071c08881470fc6498c11c826324d511be11d804308de46a4053829b038e217471f905d06e208f4414924d234a23c47c7534d86420eba9a5c2ad0e2e0baa8d4c0a70536071c0c093451cfa4cd41b8823d105220ac926885f234a46e48d48e1ea68b4d1423e8f5aa68b0a6c0e38371047a20a4415924d10be46949a291ab07be46e47ab534588fa3c92237c043047611bc71f829b038e24549aa8f1088df11bc11d829b038e026c03293451cfa37d41b88191013e08f44149263249a4ab48d284b51c3e4c460359310a68b08ec14d81c70136) (q (ReplayFast.packedGroup 6 0x3dfc80d885b235e13142fd850708d6405a558d26b1e2a2ac48094f15a4d63d5c08380e30342406c25d885b033a3dfa42dc29b038e019404d819526a113de0218087017202f427b8f1524ce216a78ac29b038e0f747ad485b8086021c05c80bd09ee041c42d8f149ecb186c3a74f2b8e260bb278acf65020e0a6c0e3806501363d5c071818d033a068478a913b1e5644f27cec82d25093c5614d81c700ca0dc4048823d1056217c78a8f6d86520eba7b2c29b038e3d6e1ef8f9d223513de08384f71d26067485084f71d260674083911b036a3d067a087ca89ef059427b4f199eb63db47b28191098a024227bc10710b613da749cf191f7913de27b87cb09ee446c0838f4125363a4a7abc10703693d060e3829b06e208f4415885f03220f341d48321252a4c5278cc15b1ead13de08383df261213da6ecc4bb1ed913de083829b038e019427b8f4107be041c1b8823d24c637647928f189bb3026c0ad8f6b1bb206e227bc3df020e13dc94e8e931e833d6c0ad8f251f8d3a4e14d81c700ca0dc40c88091047a20a493c8e93036a06740d08f159faa12ec7eb4e9382b60ca47a0821f241d13de083934e817b02f471f804301663fac231885c817b02e414d81c70086041c05e84f708fa38b484d81b50536071c032809b031a067c0ce81a11cfa387c74983710b7b045419485bd10c113de27b81651ce513de78a84f720193d263b787a09e2b3d2427bc10707be06d40dc809301c613da05ec043020e02e414d81c700ca3c5423e8e2d1d2202f40da909b87ba39f47cec37124ae46e278ac04301723c54739804301723c54806804301723c547a4c4630f953c567a48f151c593d261ef8f11020e071c0328f15017a06d2795c4bb26a102f60c6819f034239f405e8e929e2b041c98291d307be06d407192fc9e233a4480c8f6b260a060478e40b9817240da779c33b068a3616201840188021d3a05cd2531cae021c02180b901ea03b486c8efb1b0a10ac7a44d85820e056c8638fa707be067493740b98172431a11dc885087102e602180b921b205961ef92668173494c72b8043010e3ff403080b91e920f7c083930907be041c86892b10322071404884bb036a068486d40bd8976024205cc10702b6431c7928fa68123026c14e83712505021e021823b02ca03ac05e80870122398407a80ed208243e4780900301724a6c84140b99b0a02e276dd22b041102e610f81c321de02e47d790e9033a0f7c0de85f3230e0a0c38f82ed055a1e9a05cc329234a1f9c1034091810e41040b280eb010e4c1478080f1215243e2043c165017602f4075823b0086024407a80ed01723fac80c8edb010e3cac215c0511bc5021e779803908560aac1ee819f25f21f1c04384550e4217ec27f4ef3843e4dc2215d01308563dfc806819d07be479a215c3290222483c3f381468173059404880ed01ea02f4075823b008602e47758f1d08563bcc42d8f109de7071c1b8823d1052493493c91a51d964c1c190920f043e3bca215c42b1e2236161ee82ab102910ae0e38371047a20a492691a5213d02e60b2809101ea03ac11d804301723c546c2885b08553c5610f8f15251a09fc84a91a9214d361605c8165012203d411d80bd00863e7482e83711b093e760e3928d04b20a0c11c8829249a49e49078321260e3e7484d90f3a62e446a84dc3df20cf461c0dc4f9da27646947ea40b982ca024402180b901ea43cc215d06b084f414c15583d9102902e60b2809101ea08ec0e380b9017a0194021842720ba3cec8358371022600e411e882924ee49e43d8929b07d240ac10f808724c211542158637234e419a213c0910476059405e80eb0086449410f84271f3a4a6c84d4f9d838e0dc411e8829249a469494d8f251f3944960b2809101ea02e405e80eb0476010c89891ab1eae044c01c911b038e01941b8823d105249dc93c87b1010e49841f48455085618dc8d39124a3cf06f48c382830e3e0bc274ac1c706e24a5411e83211d2946ae07580bd01ea44c48d4c3df2685469e266844ca263071c89d8371047a20a492691a51faa3c94896409182ca010c0488e2d01d62454870cedb01e24064854c485012502460b280eb0086024485480b326d142a685490e1266944be77580f120d543ce0cf83dd01d606d2870c0eb26ba2172854c0eb122a4da2850c3dd03693fd647488ab0b1136161c58a888f7711f47394091808608ec0b280eb017a024409687bb10cb02cc71f47bba3524d143dd8e72812308ec0b280bd01d6024402144f789ee0bba048c09108df217448a8e3e812346a43dd846f1e1a0244739446f838e11bc43247bb838e3c9443293051e221eec7654865838e39f470f87bb86e24694432823c88df3c343dd8259047220a488d93531f790596021816508de36148744f078de61e826c2c3d920822ac6083930888df05948748165047611bc0218ab1043e420c18a908325363c0493f90029563400c877819105424b747d7904111e3041c79247aba456081a2f6c2fd062d11be02181651cc20e9e081816d890e024a0b2c23b0086071c14d846f02ca0aac0b683a71db617b410f8ff5201a0f643d58fea902b042c96347ab9db600dc083918d05ce1c8412c8d8504724b5404145ed806e02043e3900d038e0a6c940823904b20aac1ec923325f10e9e0b682ab074e087c7fa900d07b2) (ReplayFast.packedGroup 6 0x27439589e9076e1e943d185b30dd229e47ad8faf14a6165c2ca8da71b4a205c44c4faf813202742c68899112a22b27adc39b13463d3e1238f4185fe0e1a395c3950e553cee17087228e571e2473e809901363c941bc837b073a1cac3d189090dd2225444c8a789e4b026404e885510ae22bc3c987290b1e16bc529426f8d6209bc53c8e1f0d9a1b1c36788d314da29dc3a9878512163c761cd89a29de70acc74ac1cf04a109be3588e7d1de609bc44cc09d012e3a52137c6b1013a026c44a826f14da1b4436489a314ee1e1434a86970daa1c9c3d1890907260e5c4f483b7141109be44c88370d62025c04d8f1114ee1b2c4d1826f1e2b1b2c4d18393072e27a450482ff076e1e8c34d83869e23027404d8dd89de71ac404e809711ca225c74a426f84de07944c14eeb8ef2244c4704e7d9cfa1ac43b18a7d0eaa027404b87791222224c46f8e1f14f23a5627584b09d27026404b8399030d39f63b68a450ec629f43aa80991c5a294c730d1e11c7f27144554e2d8b5e1e5a4e2c9130ef1164604c809d01361e843d185b30b92172c1ce83bb076e294c52289c513d2143417a837d23ea164270fc09d01361b343638a6d14ee376630186969563135c38049158eda1ea2478c0651106497c913887f00160822432c09d0986230a42dc09f01f603a2420c3f7266d203632188d91081015602a80b08fef0dc41d747d588764bcc04247cb833610aa3ddc1a102124bea38cc0630a8624948e1814c8b7b184435344f79dd612b4830446f855a1c642688700886b048492a442d834604840bb442b8b3a4592213c5970bd6176c200c76d0f450ff609382ff02ed0d6608181af809e463a0b2c1a302a1044e0ca8329028d02f6319847b084502e608d8087833605da038c1f906020c62024c6c907f9010e0218087009242c482090e9074e39841ef80b9017a01c410f932a817b03d407690f908023c02038c0b9074e398480181131e0200dc05e8faf256a4c1c877832105420c5484181c3040e01c491384b50f9e021422a84e10fee43e205ec3a71cc2400c05c81131e0200dc1ef81070132063c08a9269017a4c2487740bd854202f2089c3df020e0264946930904fe3c9487790831f5e3f3c15081c30076045405ec329085902e61d38e611e9e056c4788fae816701540574071813201941508191245101260438043017202f4075804900f203d403880ed016641ac77590530536071c032842b1fd6216c79d81131eb64172089c11301360dc411e88292536203c3d8902b03d60964057801b00aa06bc9689060816702cc0b2900d02ca0d642158f0c88034a34141906686b305947498f0d033a0d6488d8f4124dd0d6604f819d05560f7480a81bd09ea43d417640b39e3a44b41ef80b31faa056c7b5928d05064b0a059d019053649ec74a913a809301247f58049008621942374049809202cc3dd40498166403405983591ce6466402487ca86b302f405984f70166118c73940b3817a02cc0758e2d260a4382059c043017a03ac79280b302ca010a059c0bd0086109c20080bd0172010c3dd80bb01d602cc1ef8e1f26120d62200c0bd0086109c05e80b900861004739846309ed100678880f1017603ac1ef84350802038c0cf835923a64c1497e43598536071c73e837106520d6227bd12d01e23c3221ad3551c3d109e71f8915225d10060758434817b13dc05e8fea835f157423581551de64cfa05ec4f7017a02e404380431e2a109c0218087017202f427b8f1515620a6c0e3806501364d5c6ec85bd01c603940d781190faa446c89e8401252220b411c825910193e7624092a6901b042c95e44018992131489f91390aba11ac0aa8451267e0d1419d865908011f5655885bd035e04649ab880d064205542af87a48b7b4d5c14d81c700ca026c2de811902a2054c19087d501224a4488d9227241e087c99247d5901a1f5489e45bda6ae41741b8829b038e019404d8f8f0b7a41b26ecc4f70086021c05c80bd1bb22ac27b6c619265d37667e38dd89e2b0a6c0e380651eda3edc068818d035a0aac04d8f1520a64a441ec8f9c9f6f3db45588fb71fae4ad48294fd7a6b20aac14d81c700ca026c78a905325220f64416823d04720d9c12c82e907961c5c7a44fb795623edc7e3c11925713ede7b69359252e071c14d809b00ca4a44416823904b223bc155905307b21e7c174906f0e061b827b6cab126ae3db46ec8119035641740e380650122203419081550aba3dfe7bf84bb098a452a7bfd153097245327b7c6590cbe1d3a7b6d3571bb204640a88321101a417278cc6bd0e15376682e9357038e0a6c1b8823d1056217c7b68f8e95630a6c0e3885b20a637645588f5b0536071c0328f1901c6205278cd35720ba024425a83710216216c0358f1903023bac7b7809f20da03a426482ad20dd3c669ab905d012212d41b8885b1ede3c642ae846b1f6d3dbe2f792b90ab2176c087858310c12ac603281c720a6216c5588f5ba5124d8c091838c9563216c9ab905d01222ac40d58f15a0d612ec8364ab1896a216c0358ab1030241ac77584bd013e03f483782ad01d12ac625a885b00d63dac55884bd1ede4ae4156802725ce45fa6ecd05307b20f349ab905d06e24afc11e4ab19bb23daa42dcf8f02b63cea27bc0b9008613dc558901924d63d5c08380e301ca067c0ce81a12026))) (q (ReplayFast.packedGroup 6 0x2848cf8a751d9e3fcc7f6825f07b20f6c7f04a75814a028c05081e514ea012454182351c4e087c7fb4f75872a275c17a89ad08664cd2709c3291c26087c7ba443381b200a4109839d13ae028421983df149b4c941948f72886726340668019233e25ac06b80a107ca06dc2198a4d02863ddc70982211ef54cd604f80a301420ddc42888cb1fca0a2c14386b10da21b2c0f08a7525ce2a0a7f2c3d907be3f92995c6470e9d4c960508fdca62f24243df8708a62b1b2c3cb53098d9e0a2a982c6b9046a0dec349930191ba214a97dc0a301423f7a97cc8dd0d254bb60fa828ca5071e241c9928294ab05ac52a5299814a028494c52eb814a028c9af52e78c061882971d2e30d761ad453f52e394de1acc53852d590d23cd6489877e9dcb027c0508fe51e6a060477252d1909e2112963c0a501461ae436189cf00922702961c02701ae054295fc0d9019a0baa95ac7bf12114ac63748722a5531d443bc8911253b232447187350c414a6628d85d10b554a5e15781d504294a560839285039a0aa40fc866905d54a161549268a5071ae411a890b24e60dd293fc1db03ba1d3a93dc74f03ba0e32937c8a911761782935c09b05264a42934c1cd0429499e25f83f108824bac24852658216141280ec3f72039495e08383df05cd494e26183f10c7a1102925c63d087d3ff604e84c111853fee7fe84a91ff548ce150819910fd07ae10f81c303d548ae07e8275015d48a60d2838302ed479e3448250a387041c8dcc19f01d146be08391ab834203a28d4c4db08a1469639084cd0a0546661538273231f073c127517f87be0f6c8845153a2c2406a8a6c6bb1f5d44fe301916ca27b189c89dd16b0ef144e61cb83d0a263427c07480a1071944be25384a51d5943be8778364a24b1c2c88dc7bf122d43e63008607189d43d624d86aea1df067c2ba81bca1d3136c3d04337821203ec759432f865e1ccc19b44038aaa100c3d0865908991f961ed83210e8e0bfc3f250e190c620ba86dc66304351f960cf83cb0fca034c0de50d985560f2a868c8c11245429e07a84b720c1428634686e0a13f028c15880e8a1371c0c3715083856a084a837c127070217440bf506d8222045474e506b8f5e1f22833c86707a14186031924aa0bb097c0e392a4a083016c01947e587960ae43f2501b8c2640663b9874ea02f18d436880b6a0270a4c0e2825b047140360d1812102b13f5e2aa8fcf89b2114253cc4d314f13f1e0d2838305620f2a178c383232d0ba617880d305d13ede1d88305070d3ebe30086209e4b16c43cb4f158a361692788c11b02ed3a4e1af83549c3f0d8c1f34a7d8d8e1e5a53cc3ff089929de46588e094db24243df870e94c31d2c31a4a538d6a3c42522c5150a7128960fa831c94130bfc18e49e99212237434b49a385fa0c6a4c1c247071924fe30586a69013202449148358a121de240bc9110ef11646307860d00650de628a85a284df09bc530859114a616b41bc88ad11ba20d470f8816906b09bc530859114a61a562d687968b2327a43cb88350f220de445688dd1156244c2c88a6d1e2229dc5228f148b2320d43c8869506f222b446e88ab122609bc530809d01361b243688a7713461a5c1cb872f141228942c8483593d224fc53c8379115a23744c18a770d663c4453687970da220d44d149e984de16c4530469584de29842d88379115a237449f8a790daa1a5453b89830f2e3c5434d86cb0e8e1e6c1c389a3072627a24c1c93f14f21af43cb88350d96268a41ac379115a20d404b809b04da0b144c14695813a026c3598694927f0de445688dd1e4a24fa4e2c2db25c524fe4e28e9304de29842e685cf06f222b446e8e1f106a22ac489893f012a025c04d85eb0e460aec8f58a09073229143d182ab01d20b8c4d186c504d927161bc88ad11ba22ac79287a10eaa1d8c4e28a7c9e4b026c36a86e922de29da749c3791d2622b278ec6f501d10de61bc826f14c216c478e8f249eb74a641e84f1d86f209bc53085b10f2e1b3c78e4f258f2e026404b8e1f11ce202c0c34e9391ba1e5c70fc6b11c3d0de61378a610b620de440b8a529cfb1b243cb4a458eaa28963b1877914f922c63588796902f09bc5308a79102e1d543b18a7d0ef2244444986bd013a025c25884e90af2289240bc26f14c2172428a85a30f4a1e8415c84d70e021a643cb437984de298404c809d0b1e14342b78a4484df0de413788550f22025c4048099030d09be4588a6d06f21e441378e7d0132026c35e86b70d8a29e453b89a30c161ba43d186a9073a091c40b4da785c20f92458c6c106f11cae939880086fb091c354437984de1e5c1bc8e7d0132027404d872b11ce239442b88af0b5e294c2c6858f0b661cfc3d2839d06f91cae1bc872b14ee39f404c809d01361a5434b86d50bfe1cf43d087a30b660e746d38a530b1a22c442b837d86fa27a41db83991411369e04c809d0136164c2cb85950e9e400c1ca837f13d10de63958a770f0a39f404e809b1b4e3c947ad87931216202c46986950daa1e8c1bc8e9314113d6e04c809d01361c9c39486970b5e239452988af0b1d369e13787969b4b2014405891311331e4c39687788e5709bc395879686f3026404d839d06f20edc4f4481786f227a2395c72b1412026404e83991d26200440591f30b5e294c3c3858f0e521e4a395ce7d0132) (q (ReplayFast.packedGroup 6 0x2844c78573133206dc11a816b1fbd263e2b98a3a92a71adc7bb493b8c021d4c8ba42318e221e82116c22d1d9a1294763422d894e12a47e640aba6960f9a054c53b01b6035c53a85db131e10cc96180cd005602842be844b036e3bd44a981431efa064c052809f012a028c0b58167133624ec52885b91f063aec7c78f8d045a08c405480ab07e248d24a9c9530b6a256a77ac0a120223bd40b589529deb050c7e04ef182d64042772c7150a0d3b6606c8ed58052084a6d5c4eb23fd269e17583e6931f250c4eb89a7131e3b524ddc74d063126de86885e0931f05ac2b989bf0b06263c96383930f12036c06b80a10bb626dc8f085b5115e36ac49149a7886626ec0b589a7131d26ee72289ba9da305ac4d3c09f0142269a767c6d50f4d396e36392ea94e31b343cb4a6f9222458a4d3c0ad1dad250e4a183930ea21e244d38e5b0eb61de448888e30d621afc35c86c314e24bac5374e5b8ea24b1c52bc8e3149b24443bf49c18c221bdc35749a7814a028c02483930ea21e244d392c7139e242c471823511a624443bc872f0eaa1ccc34992830daa0e743d149a7814a028c02483930ea21e248b1891111c61ae47674963872a271a4a1c98f08664b0c53a899b0142250c0b58f7d028626642b784f781ae033405081b71fc510ce96183630866258c27b89c1134e263a4e3c75b2669269e1ca875b0f121d443bd899f814a028c36086b7133e01244d349c1813e028c72d82bb07b229344e38a570f12270435d83951da13b5653a89ba9da31d4499288e30eaa23dc38586d50f45271e72d80d90052084c1ef83d90eb61e243a889c70d620e543bd49c7813e028c1468315138d384e04f80a314af1b449764a4d81b200a410983df07b23ae404f80a313a6271c52686d1253d293675c83d907be271c04f80a314e20c54526828c938f3cbc7728371138d293675c898907b21e2406680a5013e006405086b10d960a0453f8603072a467c76888cd0c3e102c53a8a5702d629347fd8e131fc93b463a889089cb7027c051828b050e1ac436881e10f121d4442e872f0eb627043108395236521763c48395264913de1b18433135e1d6c40b8963132213dc9618363086626bc3ad80d9013e028c01488c9042625cc3bc891710421efc42e81e11cb60a2c15d83d907be089477289c706523c8c0c08eba9d73027c05182e12611396e35886cb0da227b497389e690bb029404f80a3050e0a3415d83d907be0b8435886cb1e5e271c4f789ed10ba1a3438544f786c610cc4d7896313221d6c052809f014629d44f08e5b13ca16c43cb86b10d961b4436789ed13ce0c544f7848f0c060a1c3bc82bb07be244448b88c90f7e187c387840b09ed396e04f80a322c624644608315050e0b842f384eb13dd258e1b1843312c626bc72789730eb61d4405280a30736458c48888e30f0a27b402489e703ca4aa2727c0a501461ae436189ed0092279a722c5ad25f538d62478eb09bdf130c4bec6e312e323bc9484963a586027c05180a112c625c453a897d02d602b47694971814603640148213013e38d418a8eb91e5e0f7c1ed8971015a3bc46f782211de938d671a80d90052084c12c8019014641c47278e4520fd393e06c9257204138d606c80290426096406680a5013e028c75c8e351c9e42c477a8223215a0bac39084a7216538d606c80a3043e396c92b8e349d7303349b34e45844239148d09020949b3ae476883291db1271e0508a4d1dc9258e4b18363086608d43ca80a501463b3c35586f71e521d6c3ab89c69d9f0e4c3c48751139e1d6c362877a9c4f16c40db4963a5860d8c21983930f1209640528019014600a44b183df07b646847678971046a3b547828f7492e303640148213014602847bc8ff71ffe4004713832912e13b3e00c91a107b60f7c06c80290426028c7678efd1e9a3fb472d8e4f044642b27f6c16b14ea25f272dc21f043a396a7a6c0d90052084c051907120fe42047228971844225c277ec797003200a412c863103f13bc604f80a31dfa06047a64ecf87b60f7c1c9878904b2029404f8019014600a411a83711d9e3bc4782c1f90092273c3ad8a549d9f098c12d8f0494ab1e5c358932492c74b0c1b1843312c6295404f80a3015a3b7a52ac25901b2033452a8a7d05d63b3a52ac23514a93b3e7678f290eb63fca794c6c5266d3b3e05280a3014216a42d387490d5e1e7c1f24a5594ea29524b1c259019a029400c80a3005202847f682351d9e3b547ba81f9062a01248cf89631ee63ca40ad8e249d9f096406c80cd013e006401480a105d61e5c36386cd130e07e47678a6e9fdb036412c80cd014a027c05180a11da6400c9a28fed04d23ffc1759341094e40129a2c3151e5d3b5604f80a104c6096c76a4ef19de2097c84353438eb64c9297dc0a5014217242d34f2f81464bec9a181811e5d4d0e04f80a31dbd40860519020a66f0e4c99ac789264b1d443bd4ecf815a07947675081a1023e541949070a3fb123c2c44a75814a02842d78a749fe705ac4dd4fef8ec247f2219d2c313ea10cc0b58a5b0b5e27d4961843302d6296c05280a114e93dde3018235091e1a5a7bac09f014602847678fed04be3fba53ac5150b5110ce0528019014600a40508f7504b210cc53a81f900922a0c11a900107b64bea53ac4331eea03640148213131a033404f80190146) (ReplayFast.packedGroup 6 0x39c2879c143253d291e523866f21e54a7e3c1806b00d23862941c9bd147a01ac03492578286386209dc13f027648d28f8c45b08ba44728e3c6bb136d46862568ef8a2df1b443cb4205a58a1f1c10288c2a2671da41af8fe4a24701bc03680691caa41e683c82232171445e96082d2a1ff26f452f820312fd43ce52189b5040625ea86fc06b216601a471c50b39e66056c7c350b1841e1f9c0a650ad82b63efa84cc5330f2d42560ad8f3ea11f01a4721508186c606f283fc8b923c909fe3c1827ea0e30e748fc5021819e0384280500584e60b9a7fbc06d00d60f047f9c30506b509fe07080df01ba033c036806b00d23fcc33d857708f612047fb912122663efc8648e751f06176c8018221043e441c84b82eb04fe0a0478787970b2a12a48964ff38ae6038406790050cea14047f9501180de41427f9c0dd019e40447f9495f92be252c218894ea02301a473a806d219201ac7df801700463e0c8018221043e441c84b82e103f1401607080df01ba033c036806b00d2141c8998fbf219239d47fb85db1f0616bc8018221043e441c84b90dd05d5400e4a0897b028625b2800c06d00d2394485a822320e93fee110821f21093fde06e80cf1fe706f482a4ff1844225027f6c6d103ea298418b4fe580da01ac17e83569fbf01bc0348e710442440a45cc8a111713b9607080cf1dc93e0e036806b07760d427bcc7cd1102116c21c800701053dde14a91be8f5b1eb41044f75a4020f427a6c7490e9a077a797c257060a0e22794c1a30aba054a790c1c31e0b0a8c1044479809e11e277ec4db08993bd630886ae9de3195c9344eef81ca03540de4edb87f2126a76cc76f0f450106020829f038a098c3d8882904713b4690682129a7716140b843af83320a941d74cc7831e04540a64a4980c6065c94849718a3a23f6203874e905f167c8c447338536083a164c19502990b0e033863d013a1a340e382c3237e082447e881b0592218c36f42c3858608e4417926310c64ab416786de85870b1416189710dbd1cc67ad877e8b4f15bc2d346ff89ae1a7c203849c8b4f1d5c3ac875b0eaa30dc69d86ff1a4e17243d287a113d60e741e086d50dee331c6448d3f072216b43a886b70e661cb439787931216215c46983770d22058c24485a68dff1d5c3ac8d3b0eb630dc39987550e621cb43a886ff198e29241ce83c119120e4476c85b30f3e3b443088edb0d621e4c485885723e60dd42c4822b09121aba76dc6110e661cc42de86a9091208ac2c491f506e93b663aa87a10daa1bdc69f872d0e5e123c35b8ed7921223743484ed1a2ee34fa524c7590e621d543ad87570dfe331c69d8c370ea21e943d185b30daa1bdc5248c89060a34fc1c383890456058c8b4916f1d9b23744564a499a7e0e448bb46ff986e34ec1dd89eb0b9e1e8c37f85cd1492291c07481b3238d3b1e0368215005203a273cc9111192187a739c78705ea05ac8f848a7914e061a727c6ef1b9f1dac3d04da38a2629463ba874e93cb1b044f2404b809648424f7c6030c3d27ae3b783bb0f49279e28d85a314f215b24f2c4110c3d26be18181350639264636b86070d21105e20b841f006525ce05280a3222d251e096831e9287448c73c8459225524de2bb8680923f394486184592189122e021848b1d72384c246c57d0d01122e0218eb91c2619fa132c1e10c41025646588f8803325cc04a81e100863ae44f789af014a028c70989e70d7600644f686cb0d561ab436a85ff0c2218844f588c70ebe080c45b8642803302949618433135e0364014821312e6033400c919f04ca123c4f24265a18e43cc790931c812b251c49b89af008610cc96180d9019a029404f80950032028c01480a1051a1e54365821312e6467c4f68265062e1d342d489e1091e431c10f8e7284cb425483a8eef1f32391c246848b040207f409f813b01da00dc91a40438086250c4fa891f086626bc3ad92c314a20e743bc875b0ea2264472780a301422444487884304ca238c3c387390f0a373c6ce8da306620a6c0e3818f022a2182132c9ef13220364066809f014625cc17582c51e06099486f4a518086247c4f78433135e264496180d9019a00a452889729c8b3b6c0424a51858a084c1758a3b9f6642d419490fe93cb29d44f0499b8b66178a48fc433008626444d792c301b2033404f80190052084c4b9899b0402080c4f5891f0cd2279c0fc81e51c8e3bbc0768f9901423fc4052909513d61c0c49b8095031e1bbc6f7909893372644052809f0032028c01490af1df2431c12f8263216a41d439081f90c6643244ccc4a52185250e0218991135e10cc00c80291db215ec4a189eb1332250c4f5899101b6036406680a5014627bc4b982eb13360b1410190bb009242b44f687010d1a42fa4cdc9e713de264406c80cd003200a44b982eb03f20b140f2820320e5266633a89e703f225cc0f2820320e9250e4f2899101b603640668019005219cc337866b12e627744f782eb0a0e279c0fc82c503ca13b48474043808615ec0218943086626b404f80a1015a39144cc8a5a8087250c021843314ea296c76889ac933305ac76b498f8ebe181c8ba484b8ed6212a27bcddb11c502a60f286268087010c054843314ea15cc06d80d7014228ec2ed8ef0808729d405484331332263c76c80a50142028c021858509ed266606b80cd0146))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c3889309221a09440579147228243c478981c710231a344084ff780de3c9c6fc4f7180de3d8c1938f5d08aa3dc47b1832700de17ec82f4ff3922e1dfa7b8c0e1019e4d7a7b4c56f129d3a1e2df88b50fd50c9e22d84591ec6010422a80e1019e01ac7b48f710a663a1c4a78543064d3a1e22a8f6308b2116c7b8853301c2033c0358e87064f0c9c7e64e8780fe3da474380409ed3116c22c8f6308aa3da47b8cf61204217ec79b4f69808216cc037806b1e8714a47a14f6388aa3d4600b80251e97108c31792c69e871db42b645c3916a170a793c0dd019e06da74cc4c500be065c2a18939000703cc1108295118641843e3800301013a1e2a1897a9d0b071c8df4e6785364982702c2bb0442448a2abd27904110cb610e8f7680830cb422a8041039717d470040418aae072c0348e0500823a5c22b85351d09397606f80cf05dd01060e5832d0aae38142f8804108ae01a429a8e3a858712e40348f271cba0a6c74c8f430d0e1c44984871d1d0e3a041618e669e8703840678069004a005c36880af093a37c479ec4a71d013c9e06f80231cc6094474cc6c70d921a1a731c6d10d9e1a1a020c32d0bd21e5c702855700d2072c73a85351d060fac0358e2101c2033c02f8025002e3c9c18a80b11c9a37dc04b84a91d22167c24e8e2f0d121a6434e81151d3201047314e119c223a42793c55700d2072c29a8e8301c2009424d8e91019e01a400b80b11c2312a46fb4e0f8ede3fda702c55700d201bc1968e8d0be238f22abc32d08aa01bc2ab845d08b216c4700914f0be241a2701c315214538063cb8dff81c2033c6fec71b0a05155e0e5832d0aae17bc2f8806f0a6a37e682f845b20c5155e2ab845b0a6a1c368a485fb20c9155e037853522890cb67a885571ea209fc535832d14be1d5c3bc89190fe605844ab432d839614d47a881cb065a155c22a80e1019e01a43868e6f08ae4dc2386cf510396155c22a80690a661c349ae8e831bf213a45344df980d219a452e897f062a39240f2899d1afb1b3c3cb470d84fe11540e5858100de1dc47a8832d0aae29ac07080cf00da01a422b8d7d0a0e29a472c877f122e1efc6fc860912fe199c36a9373043a1c326bec6691bf90cb66be832c9aff1dd47f9432d83960cb47a8806f00d239fc6bf8dfd882229726fcc4550d0d35fe037806908aa03840678d7f0a0e29a42748e8a9aff14cc538432d8a6a072e19681cb00de01a47048d7d9ea2155a196c1cb00de3da42f88f38864f36f428141cb83963d4422a832720420cb24afc22112fd0cb622a845908b60cb47b0455792ae01fc4bf432d804a005c19692171e850cb60368f4b043e25fa193c4550396116422d83270bde17c479e43278ade01ac7b88f271ec617ec84a80e1019e009400b8503084619a44af41cba566072c2ba827e83973d440348e0f256614ec2a785570ade01a46bf806d1bfe01ac6fc8d7d1c06115402f893d14d64dd47068a4709720cb470283271c22072c31b934d1c0201a40368dff12fe1a0c10e86331bf94d3638b8684839724f40e58a5e9c0b0374067806901ee37ec70083df03790cb603580691bf2037406781951c0a4cd46fd41cb80d2380c0e58d7f00da37fc0358df91afa017c193832d1c220bcc99552b380d2383c22a934d00d217c46fd41cb80d201b46ff80df019e0a8c15082951c2238149598e008393072c0e487b8865b21fc92f844100220fd41f99275065a4de2193c63d054621fc92f844100220fd41f99275065a0c9c9bcc77926ef1ee448748819102497c8e0887f001205229bac45520413d462ee8f50a6e7115407080cf00d24dd403485331b7a4dca9bac50726e70c5472653719cea4d7e9af8506a6db23bc37153698c061ad43104f519ea2139c13f85e5117a244c3f8816126cf1dfc4b453658d0e1a143048634a6ab037c067871d0d0e1b441754f5189ce11549aa8f5126ca11649b3535d81c2033c9ae53678a6614d49b48dbd01ba033c9b3536981c20374067850726cf06dc831536581c20374067806f26ca141c0db9068a6cb09fc299858100de4d7c8a790690aae06fc3cb83db0e221e8a9afc5331b794d766de8506a6b3222c40953578c02187a8eec2a125b93d46273845504fe0384067806f26ae3d9c283806d00de3d1c7b387211ea208848ee535789ce1154012801708b240847b0842300da3d2c13f86331e86087c8eec98b23ba1dfa9aac4e708aa038406793550a023d629aac4e708aa01bc29a902126a7449c9a8c45922414d3e7fd90009fd33fa40c08ee89cf31dfc30186b51cf14d3613f8580a69318bc3cb534580de01ac7c6815b1e714d0649988c2a66f18dc342533587b606f298ec025002e1b34211530981c2009497552fb9c5a176a712cdfb1bd737ac0c08e24a5db18bc21152eb8d8e1272963c5310f2d4b0e8f88e70a53f41ac0415283828627461018fa28fab004c00287d484ff274413f857d12ae139c4a540a98d8602a2879c2e107cd3d5622e8fc893a344cc4e84e0780d239ba523c06f148e116c22e8f5c948f01bc0348e0908ae381a4e8c78304fe2744523845b08ba01bc0358fbb223a056c29a8f54948f15f42b98783136628540a180dd019e01ac0db8f8693a31e0c03680691ca215f42b989d1136643cc50a49d18ae61e0c13f806f00d24a0c2768a4721e6274433789c30862) (q (ReplayFast.packedGroup 6 0x4392077c45501c2033c03780ef081a044c09991f11bee449a099c04100d601bc0898fbb022203bc0ad8039028e1f7c0994147822603bc020806b00de3eec0ad811108aa10347b8912701ea051c2f89129032e12ec0f585f7075e440c1ee8df30f2d0ebe037806d218a017c11082952681051e077811300de1154020840d00d63eec0ad8f71224e03d403690c500be051c894819709760ebc8818965052a49b49a087c6875f044c077804100d601bc7dd815b022211542068f71224e03d40a39129032e12ec0f583dd1be64b1a0f5c06b00de3eec03690c500be0d4488c82a1065224d49234147822601bc22a840d00d63eec7b8912700da43142d9827f09ce29ac0a381eb073a0ca41a889bc83d701bc881911907ba280496a83d4828f03bc037811308aa10347b8912709ce01b44af90c4822711544a2804101de10346bf806f00d63dc4710811302b601ec7e88fb51f36051c7e281eb075e3b220f5c06b00de01b40ad8fa50072033c02f809704d22e7c0f58fd3101e12ec9194147804a005c1ed92ed148d044e0778041081a35fc22a806f128a388449c8039025a01ac70080f501021f1c3f084e11fe23ed4088811322fe44240df8e1b0be20c848898197028d138622a806f1c4235fc01c812d00da01ac7d290b902221382710c025002e485a270c06b00de01b47d280f51262017c49c80810f8e1f8471090cf052e065427088c29c4301ac037806d1f4a0f6c70d81bf064217c40a3819721ad386e06f80dd1c0b0f6c50483ca9c0303bc206845500de3dc46bf806d21aa3fc48884945881a037406781b7081a17dc3cb80ef0082103470085f70f0638140ad8969025a1ac470d83db0ea2037401085390ade1d3428a894f12a205e43ac878707121dec1ca89449c371034706c0dd019e06d2704c2c7072e0f5a702c06f00d63d547e84e0188aa3dc26fbc5fb0a0135fe6bf80df1c1937ce06f80cf004a005c98e82ed0da2108a6bfc3df148f4a840df440d81de01040379051148e411c1d7806f1dd203b40358f8d022201b481a812d268a00e406f80dd019e00847f4817706ce35fc82d819505420ca408992dd0fd2087c991902907520f34173825904e6103481f4d7f804203740bb836701be033c03783d9245240fc95d840d80da01bc81a81c7053603b404b845500be009400b92a5105249dc3d892c52052103490b905e948f0104037806b1f1a04440369035025a03bc9a280dd004249b414a87c725021f84089905b075e3ba47f4922902ee40fc1b3905c92cb01bc0368fdf218924e6702806f2246204610f908a875f033c9ad40ef80de01a40208e7101de0ebc71e469d8136071c3d743af80d201bc0358e1d022201b403780691caa01ac70e80dd019e00845cf81b5036e3a341ef83db0bf6065c7348e7b1d160a5407b8329097624a493a8e2b126a24e46bf817681df01a403788111d1603bc020806b1c3a0444738845512ca050c0a08e3d0bee17c4746857b0f2e398c25d806d00de01a472a80df019e37cc1d7829505420a8c734917f1e563a3a1d7cdf700da01bc0348e5501be017c01187d910fe48fc42f9279148e397c127825106ce1a7434d8e891d1e34ec1d78e2b070639ea6fbc0df00de01a4011809b013a397c744869d04a137ce067806f00d2005c07880af1be5291e0e3829b08aa083c31b86850d9a1a0a4b2c0ef0b6201a403788111d1611543cb84e912ca4c749848e7f094a3a22408c06900de03bc2fd8e3c864f245c3bc40ef80d201bc738853b00d201bc22a80dd019e16048408e3c808303bc9ba83271ec601bc03480411ce239bc22b8e7480833d8c1938a4701de01042d9845500de01ac3c18f428b8701bc0348e3b1c82115c71e42c39bee115c6f840ef864e3d8c020806f00d2204470080ef1cfe38f470485fb1d1649442568df281df16c422a806b00d203bc70d8e3b032e17ec3cb8e830af60b0a077c0ef0bf616c422a8dfe81df115c26285b10bba037c034805f148e37f472081970a861e5c9288df71c1a39b42e180ee9c1b1c748c640ef812e0a5407787dc9c030c9c7b1806f00d239c47378e3908ae17ec73a4dff8b6638042fe4dfd80d601a470d84571c41291e0348a471c1920461938f6308aa01bc03680691caa394c22b81cb1cb10c9e22a806f00da0c9c789845d10223d1c86a85331c0120464088dfd1bfe380e2fa87969bff03846fe80cf08aa14026fec8111e261174193806f20d21e5c2fb8f2690233c4c22e832708aa01bc6fe8f5d1022070c6ff8e029ebb01bc6ff8f669bfb3c4c22e8f6308aa0384067806f1bfa4d4a408cf1308ba0c9c02085b308aa0384037806b004a1e0c9aa8dff1fa244447e4819701e608844088f5d12661a1c31b8f770d92130424e8f7e9f931e542d9806f00d617f47a1cf430b013dc62fd90209023037c06e80cf00de005c011871b0d8e1b3c388930910213d7607080df01ba033c0378025002e008c33e86c90da2140c24e870110230944057914b22a243dc4088f1a9e270c9c7b1804108aa01bc035911d1eba3f240cb8f71228603d425d87831fee417c2fb8797212a01bc03690d326aa443411082951e26418c99b8208a12b01bc03690d303860c5484e4f1380de01b4869829500be49e4913887f24d6025c8788f1304fa4a32831c06f00da434c06f80dd019e005c011871d0d8e) (ReplayFast.packedGroup 6 0xf041c4519d860a0f041c3519b91c6219c1eb517f8daa1c2a8b8cd7b0d7e2fe2523c76b148d2fde35e86c517ed45464559111914a47927a4c8a5115535c67a4911097db35c435f86bb17d935c66b886c317ed453e16090429b4b36940c2514b82863aea8a4c773228f18543a7514380fe0582473c38d07120ac4128489791ce239440588970736450a8a2c7710e9d450e05684b30312102c0968538a28316bc28a805b00ae14e289dc2c122f53cee3678f3a8f7b1ef43bc51298d6a44ec4f7511d82f20e3288cc2130ccd435686a849ea22707948b65111876e39a2886c76906c20d4a884c173078a4c642d250f7916e243a878c6010eae45b2877c77306ad439643792a2a1bb1d8c3d048fd880a23f286ac0e701aa435286dc30507620e2286bc6c10d8a2fb286ac2e721a10f4e405886f07320e341c38163073a061c1e980a705760a2a869c6d5073a1e9a868c4cb09ae1c8a867c52302ea1692856c74723ad42761e090978ede1e9284ac3ff09a61272734ce690f49424e2869174a103010450d50798f0a180c35a9069a366188276bc7850c061ad476b50658eda1d3a831c7650ccd417e3b88666a0bb16d44db505b859a410a41ac8350bc141161cf8f5aa07f010451949f9808227e2513c041144d40d68fa837aa05303940a8477b8eb21dea0f5c1eb07ad3fde35d8a569fe314740194fdfa5561de26ecc6b51bb13f4e3c286070eae4de27e8c76b0c12199a73dce7b0e4e1ca434b8ecd0b1d39ee48589e923e639ea775c76b0ccd26463ab8eeb13213f360d1812102f13f260f086349f8b04242834f49876e3d220c5c80903153ed627689449f4b042c1774f9b80660c347c6c51f0e9d3dfe3b18f069ef332748a68c989ee3008c06f82568a1314243bf4707918221bc2f3870707ad190621886409ed3199c339844a9eb73d6c8b14f67833603a27b1c6bb26493d7642b837a93d31e144f44f5594ee18827a8c6b31ae93d2e0ea82af04ad3d263d387a50ed61f527a3c7630f493d0e0cd81ba9e5735ec35d8d728807156c2014da58ea2369205ec05b017902460c880909263135c4984f2981ea3de2793c3932609109e0d384268e33065c38c47f7853a1fda3dbc0f50f6d24be079892e9e270e5490443af8d960eba34ec0650d3934ee0c98d3a9e0b131c9254ee982164692772c2ab238508de14e8236925b130c496492b897e24aa493c29f124d249603389249bf3016c6fc4939834e24e274bc2ad256d3a460ce81529d1f048479449918d662642746c2b721b505960908164927f1b2449f42c38c960b0a4cfc6c5133d10ae0d3842a9d171a848ce4e89855e45c2740c49f093a14541fc85389cff18f43d64e7b8e76163a735c0d301aa0944018849c9c9739ac7258221211939ae10e821f1cd539de26c8555108139b627585de9cd31d1c1c34e6385760f9272fc1cd042539561db87a29c870eec76c4e4183ca1b0c7d74e3d8552086271dc1cd042d38be387911b0efd38ae1ed90ee9c430bfc1c447d589ae0acc35187008f5b1f543d64733838e1cca70dc5d11e29381e35e86b70d8235c2700c10305dd37fe1c6827323b537f60e182a1040d37e613986331be7073c0fc4d7f8a2a1692523c74f07f6259630a803292bf193c77e49318d461272408c1d523351c3683c82211021170e080816c881b3d241e543af848e0a22161c7430e9248340e5c2a90429044e360916c81df18f47824041808203bc0e5845501c2033c01280170a023d2c08941cb88aa072c22a80ef0082044c2d8840c822701ac6fe845908b63f32020c0ef00de3d8c161845908b60ebc0208df90be2170c3864041822603bc161845b0f0601040ad9367123223044af43af88aa3dc422a80e1019e140402082c302b624c407784591ec6044c22a85ef075d170e02082c302b603bc2a18f68875f01b402f90652066065c2628543075e000c82242c381de01047b18965025a15bc2d885390a2a291c2e18d7f08ae03840678069004a005c24d8e81094e02c41614d7f8be2038406e8069004a008474b85431472126c748858502f238ba523c45500d217ec2f78dff1c85259622a80e101ba033c0db85010b85257e2f38956865b070c196494790260822206c0250819251686885e6928717bc2c185da9273167c0bc4935a54a20b4935480f86423f1a1d7c0e1019e1e0c3909355075d1f7e1eb85e703d723044364113808204b408990df00d203bc22a806b03d6386422d8f71215907ae020811302b607ac0348041025a044c86f80ef08aa381c22b8f711ce913862bd8686881b005c9a4842283d701044a3801708aa009490b411380d2044c22a81eb1cea03bc22b8f511cdd07ae22a80e1019e14042b7806900d6044c70c80ef129e150c2f78e768227044c03e8940822703bc22d804100de01b400b8023022607ac9a990c9258a49b484b91070c6614c486e81f883d7010408980ef08b2115407080df019e01b40f590c3258a49b48499101257a1c8414083af9c06141a0f5c0410072044c0408455004a005c0f59217269d07ae07080cf268d044e7b18112828f380c2804133832e150c0a4411381de116c22c9121022617ec827411381de116403690c308b644843e7883f0f8e21c491c845501c2037c067806f00d2008c2838ee50e061c844a19101098e18f414c822105a6498436f825923ce))) (q (ReplayFast.packedGroup 6 0x5236166917aa9170c0c18c528b82124a2a0d8c1b1290315ec62e41b1836217c43d29481073a306ca42c3990e6152060d885f129021e920d8c1b1183617dc3b58c550ec63174a428c5b1afa2e8c905891b10de4a8c59d54858ec631740d88c1b0ed631543aa85f70ef2244448d88c910de38245d187970da2313c87c89e50af230a20d8d4810eda30d43b18c5d0ed631543a385f7036216cc2e48c3f257a14343a8920b0f2e244435888a911c6162c1ca81630712302a0d8c76318ba06c40d9876b18aa1d543a387450bee273c4e587a71e3a482c48887970d62522c3ea85a3257a4c94a42839b18162e8c856827b02f2046c18e548b8ec631743a887470d620e1c60594898f12521e1ca88e29e3b1bcc78e5481876e302ca4087550ec63174a42c3950f12520e2d88a54a9030edc60583950f12272c4e781b328f617343d086fd18aa17dc2b7857b0f2e30d462e86b10eba4c92a3fc3e128fb0ab48d7547b877e0ef4074547983660f92a3bc5c90bf951d635b86bd1af551ce147828d05b2095aa38c04f242151be3548e890ccd5156a2a82eaa8db028405285a89f1b0c1c7c6546b873e0f3aa34c7450e8e04aaa33c74b0e860d52330c6610e9d519628a851902fd147628e8408a71f1dd49c75463851a0a3c16d8256a8c30bf480d46ed8dda5154391426b846a09aa859d0b31c71517e20c85170a71517637386a8a8970294a25545b835a0e22528c30714a1516606680d905cd515e153825294a3146c528544f81ce513aa2ac2a7055a1aa2a29c2a7049d4eb606893aca8a3068c0a9544f81aa0b9aa26c2ff0631512e1fc8032a89304440a4544785c20a3aa22c2b104ad510e3468238a883101424d543f86ae0d4c0d48152a74f50e47c693a6a87b0e5c9a2543b856a0852a1cc2fd14a150de868849ea86b1dcc183874ea837234c3494ffb87ee50aa723d41b1c8e3fec83a543386ae50c6092874e9f1b1dd47c6542f8d5a1bb4127542b86020c0c0194307860e50aaa16c33b0e9d507e2a9874e9fa71d447e9541ba83e506aa15c309006550a6267850092ef01044bb5427856e0852001c0650005509627385e6a8470c7c18e82fd06c950864d7831d060200caa0fc223043a3942a0ec39f07223d6aa0dd0b51ff63992a0cc11d023e1d3aa0bc783224150560e380909bab375453654138d7a4c92a08c2ad05dd0ed63cd874e87670ecc1da540f996630440a18ad0a81b01044ca540b87ee113a898c4f509fa44c2a04c6030d21501e1db8386a80b1d4c7fb53c78b96393a320c6d70c814e0e9c1890a84e34f1c138540386c60f8aa00c3c30dea1e8a9ffc5cd0f4d4ff636b8260a7f73b348b453f98ea21dea814d39520514fde8f583e6a4db1e1493653f58ee21d3c4b2c61312c94fce8a48032a7e31d6c9f353ef8b661e9a9f6c1e127c94fae28985390ae24fa602d8423006207e29f3c6030d6a444a9f2cff30c414d7e2d9935ea7c74a8420053e180b614e29efc1431f0d4f7635a913ea7b7016c92c53d98a3a184c8a253d78d861ad45fc52e7858e1ef27f9c8cd1fe50986361875304c2238c485907911ee234c385825b2791099e275870e84c3099c47b88c911be4b9c13093c8a2d745ac3bf4935852624d29eac6d50d2545ae8b592e6a2730e5c9909138a7a70d948dd53d1891237629e7c07f04514f367a393bf0bb502563c881e525ce025413353cb919622f2937d26f22b14c3e02b930e9eab13ac4a242678c061c2c12e82671eaa4f225f6cbed0d661ae435a8beea793180c349527ba4f6239a8d9c785236627ba9e3c83711a14ebe9d783cea78b1b5c5ea52f99212180c97c53c38c0e1d7c36b93c18406190a9dfd1f909ba3d1a7a4cf490a914ef626a85daa777135c47e84a2a7733b3434853b787f6108a86bc6b721ad454628685b522a247829dad1f3118d4ece3a99078a7631d4452b53af8f7e21aa730c7591cc14eb60728500a7571b549d4c5b321b94e2e274938aa74f14748bc53a581ce0acc9d053a3859a38ba9d0c4010bb61e9a9cfc76b0f4541c636a9070a73b08ac7a0539b8a3a41929ccc04114594e5e1cb90e5a1ca1e4a9cac4d5093d4e4e162870ea7230b14385538f8a3a1d3a9c6c4eb27170b147175389873a38829c3c39726494e161af9204a70747cc2c551f589d647d29c0c8c111fd4dfe2d9937d873a3d1a9bdc50d0b6a47929bcc4e712894dd62d9869126e71b5486e48f5858e1c2a45bc8b711e94dc616382c516b54d9e26a849ca6bf1b543d0535da3de45a29adc1c50f6220a495252b7839e4ada9aac5b30f494d4e2d987a0a69f1db494653198b124c642c7534d8b664a3280cc60920314d1e9bb920aa68b0b041e7494b8082252a23fd1e10b6a11fa9a0c49f266f135426b90dca633058c98c531d8c0e1b5c34953198b6642b2984c0a101460e2a982c51320c94bb606a85daa5bb0c2c1868032a14f027485352d581ce03541755029a396127c814856ca15b42b494652c5876e0f8a95ec7870f0a30fa44cc91b11314ade1538250985f1d643ad8c2ea567176c26e87a2a557039c2ed52a1870e3a2c3a7528d876e1e92936c90b23e645a2930c3f90939492e185860f0e9d48ce2da847f22b12fde35b8bf6a42f13ac2738d02a41313ac2738d1ea3eb139c5ec5171a2e21ae43598bfaa3cf1adc3628bf8a387136c22551a5860a) (q (ReplayFast.packedGroup 6 0xbbc723442782d64782192c60102250b2e17a8330857b43142a190ca844f03d40af41e3a0d6021202fc97f03c6017c53580410cf6286a02fc32514be1d5c3bb81e30e7628043bc8917121e2084421805f05761c5c11389bd21fe45544ce81e127a6278a113c7570ef2246c437860480bf017c707873b1402278c3c483910082286c0f1867714ba0c9452f875702771de448987510d82240a02fc95703c6187c1928a5f0eae1cec3bc890f1086280436789bd21fe26744f1805f073a1e8c3d387230e8e36f4213838880bf0c9452f87570e7628043bb8779121e210c4de90ff122e23640208a1b03c619dc52e86010c8a190c26389111042232449e806d00d2017c198832f05f20bdc8e38623044e08941f5803d057a0b2c09d929e933b0bd41cf833092af010450d81e30cee297430f832514be1d5c3bc89110daa1b3c39e86e914c51cf635a88c911be3ebc31cc63915711cee0208a1b03c619dc52e86c10c3e1b3c1928a5f0c021d5c067801722da078405894468c73078411582888c3f0c9452f80411436078c33b8a5d0c021d5c4ce86c3222518167078ed913c60e748b343698e9e14a418e432583c601043388a1a859f1dcc7f241e38c7229741b483250daa29a43268041143619cc53581e3137a3f941ae911b1401078e53483690082286c3398a6b0c72297435d83250daa1d6c3bc8911122e23243df870b12ae078c39d82bf8576078410e912283c729a419286d50d761d6c3bc89170f7e1c24385891111be0da449e84b903c61bdc53184a518a9078e15f82cf0eb61de448788431222232435d913d0c3e078c0f3821d0e7a181409d83348e774da437b8a628c730da4336908086d30da45358041143618e433c8a5c8c73297c1b48a6b14d20c9407080df226626f43af90ff04fe16cc7a3839d0e021b5406786010c86235446d88c90f864534720833103c2267417982f5062e278c1b182ef075d0da65348a5f064a1b543ab8779122e1efc1b48a01059a3c621b4c32514be1d5c5348779122e236436a89111f0643fc321890f108626f439e8331066a1cec39a88a912261d444ab839d137a050c51e876d0f4a16cc2e88a4f0b16058c71089e306d21af44814325a48e3f2453480e101ba1d443bb90bf14be1d5c3bc8911122e243c46c88431c8626f487f92070dae298c192833105e60bd44f183b723ae4e843d3859f127e19fa192ca690dae298c7e48e43137a038406e839d0f4610049d087a70e8628f419286cb0f2e1654353432594d2037c067806f00da01ac175899d058a42e47d08dc90c7214fc1928904a40f390c87f89bd14be038406e86430cfe1cf4303833114c60e7449f86c927421e9c8a9c5950f2d0df6365837ca17f29a40208a1b00da01bc3368a5d0d763f240348eeb0ed6390c2ff874b137a1e8c3ad839d076e1de48b689e3121e078417a8843062e0cc41ed83d9043a087c71b4fc980da01bc7e48fd114ba29a40208a1b0ce629ac903915313793f265348a01019e037c1778a5f1f9242fc53587570ef2245c3df925a9f933f24923ca6b217f4ea413f4fc994be29a406780df05de01b450082cd217e1b5c5318a691402297c3ab8779122e1efc41080411436033c06f82ef059a491c52e860b0d92496c112847b1f91496e166806f24b606fc823525b8c7a3c62923c7770c3a19fa903ca69019e037c177861d0eee481c531867f00de01b43088eeaa40f1d6c19086bb0eee01b4034913f238f07841b28e46a2a701bc036806b0ee6454c333874b06b60e743bf891b1c1e390c43789e314020b348b3c391079d454e36a911b14023e0e1ae8f82a2371aec3bf82cd2249198e33194269e530e640c24ee989723ca2213c4cf084d1fde0c887f69bdf1b1ca2e4c558d6a502255cc6b5279127be35a89ee939f11b477449cd8062454a102c065040904ee031813a931f1e144c745878f0e161a4e5c753238d272604e8dee9103018c923477b80c622022fac63d24a6496c10645cb88ba00f4041436b8ea64a7213bc2df05b203a20d8c36b03620e5460541b186d606c41cc839b18362e8c1db8f4107ca09dc792436b8b6206c41b584f90bfa172c61a92bd0af631743a887970d621dea27cc5ad28ed13c63b187a105723d1a1b5c56f06d61c54278436b86d61b5462d86bd186a137ca40870922361df2278c36b221630d427889cf139613f427c8c5d0bde17d43d3839d28f6306c3be8d7d12362e8c4378397268a2cea1b5c36b09f317bc86e436b98b61af48858c3509e2137c55c89cd139231743a887590ef2244448b890f11521efc45087090e1e0a6427c87a30f4216cc2e485cf187e4af428685470a92162c2c488e3097e0fc40a0836b0dca23ac431925f0fba10ec07581ec86d722842a389cf1396481c31c8c290f72459c1b583c3181513e626f8c5b18ba1af48858c350eb21de448b87bf0e12243c450891111521d443a3876b18aa13e42d985c90f3a30fc95e850d0a8e162c471863902c61ee41c4836b181513e662d86bd09be31748858c350eb21de448b87bf0e1e0aec0d884f907ce523c60d44f98f4e13c44e789cb292213e4a3d8364a9231dac62a84df18ba442c61a875915721de448b8887185210c4a4844f189be2ae42e684d109e2442c3d090dd1b9e30a461a875518ba31542188779122e221ca48c46100fe2ceaa47d3a31675) (ReplayFast.packedGroup 6 0xca1f7c6110ed60bf43a7845f0dee16f43d094970b365102193c45f008e2c0c37b85bd0c221aa42308aff138a2c149c587530ed60c9c56987a10f2e1e8c2ca83b715ee2b145378787290d0c9e3ad822b0ef22444419884f22ba2b1412391bb155207844794047949a011a08bc35306ae06a4a198da302a5011e2308aff008e2adc2f681e12369011e5318aa9158a4b342308aff0c061e1434489c5160a117c9c587530c6e0c9c46689ef0c4207840238317063e0c04096811715a61e5ca3980a70f26202c0c4816b0b5e2bda08bc2f50eb60e7c3bc8911121e246c4278905108621bc8ae925b07de26744438293038e045c166869c864f1d6c19352cd949a0e545624a4d88c22bfc301938b149a232478b8620a0f30edc1f04a638736118457f875314c641e278bc1e1237509ae1c9826a938f49fc12843478e9e199c906834688bf117c4e2846112b6017c28c85170a2a144c3a687490ed614a41b48319138e1bdc36981ef03e600ca4e3c76b0f461e840d692412616176a22fd38b08c22bfc3b5895b00be271c22f8b071e2e105420e942b0e9e291c2ff93ed135d3c5e4e284610d0e117e4e3845f00b2016c444445f88c2271c2be8e79138a13fc3b58423005e0fec4e28b050afa2b84274840b0a6a15cc57682fd02aa117c0f088898f060c7a22fc2ff158a1e2417e8ab70ec20bcc2308aff27161d4c31388c7119e222422f8783063e07e43658b030c061ee429f8fbe9cf3007496649c78ed6271c30a83010e9d271e3ca8539138a118457f8e79026a271a73ccb050afa2b8427f841109d2505a4e3c7950a72256c02f8e7908c22714583876b2716271c3658b030c261d3c343861308c22bfc3b584430ae2102457684890eb21de448888df18aa1b543d18667068f0ad41a38212938f1e5429c8aff0da618443a78aa9160a02b41cd89c7160e15f457084ff082213a497f8f16938f0bf417f8ab7138e2b1273cc137006527164e2846115fe19c42088ae0938b27143088b0308c22bfc4f788cd122e19bc3bf8b0694c7079454949c5938a19bc58349c588c22bfc4e286c7160619c473c49c588c22bfc37789c5155219c454993a316061b9c4bf8e4f0ed6298c8b3866728d715548ad4a63909625fc15886e70ce227143778e4f0ed60f04a37824f14c6456a9d1c1e5236b3fcc9b449c59c9e118457f86cf0cde19c458389c5292e39e458149c580be256c367867115c2118457f84110cde212c72781ad0dde4e2c4e287232852497406980ff27462c0c373897f048e0914562878928d62b4c1c8828f03c246d2a35c6cf0ce21bbc727876b1c8643cca23911903e60c5441783ff22b60c3c8ea8032a7472c1c73ccae1082239e29c5c4610d822bfa717d1e32426164e180831688c319a4582876b0cda19ac5708a93160e4e2c3bf8911122e22a43df84610a161e5c35e84e90e121b543d085b30b262bdc2c48489091e16f4581488785fa0bfc55b8ac5072251aa230c6090ed61d3c179866b160e2a4c3348b050cda1dfc4878843122e1efc4438ae10d7a13a471793a30e122b4c36a8e430f462adc1ce83bd0eb63b441988fd104421094230538b95c21ac4368938b15513e367c68032a93b0eec4f58e4307c60f84a3ec4dd28f9526e37b90dca9331db42ec87a4a92f137426a85bca8b7069ca2d50ab8a365102165c203059542962bc84229c3b018403180671c39428e85590a5097a428a855c4b9098e42aaa4ad2bd04464b02054c4110151524e86e921f23f1477e3ac85b523bd47f628691fca9231b2c123838b070e1d2c09389390d5937be3088deea8bb517477146e78dce16f273fc4c71cfd523e38084dd0f4952061598256a8ef1d7c101899c8f8b45741cf87c49fcf51ec3d243b9a48e0ee476c4ee79fce0604773545d83023f8a515c68d14553b5676a80e8a57b00ec95e5451843208541a1920c822b04540a45409a4fe093a9e4c4d51db54ea60ea937d8ca208529aad27f232d4b0696082d0a68b1ddc34352f98c961d3a95ec22301014aa601b8082a54f1d6c3ac8c1ea53f03440728502a4c3132c930529d8d9e02b45ed51c78036471a92dc2f506ed491e0d581569e3712f42638f1aa40f0a6c34e51c7805e108a854c09b0526096c90e4105820a42a28b3c1d5055e084a89ec12128a1448e26983ff2399446e17e835d00ae0c6288bc00d002646fa889c47b254d43fe1fc9366937b1b244de494789921b9234ec69d128d43463678288a17f16b42e485a4a17304640aa508f856e0862840c1a902ad0ece1d98f4125d20f8270dc5af1c3541ae07991170109411e2da85e0a0171aec803c75325521cbc3969068880f1d242d285a9080e4d9a7e4c76d0f4217447d0c4d509351bae86886eb0d4d3e4637586a89ef70d749024f3f86ba17b231cc603119a237431c862090030bd41ca8187073e2004939837694af1d441cc8a569e33016ca254de191c626dc43385b326fa0f426bfc75325f129ae3c48395128929a63608d7294c715942b0927e8faf01843eb4a5fa41a085a52ec6572039293ea269196947b028c15780e884a712fc1f8843883bb094c12781dd0d4d286e0cb8de09403401c7bd85432015278e82385431f0926f630586a892ff1ba435449578b5e35fa49ec39d26a91cee07980848c8b0f6c3d246238c220df230fc06b211e3cfc0ad8f908c0b)))) (q (q (ReplayFast.packedGroup 6 0x88c01d90e0a93f0f64754549d82b23a6a8c6d18d1d5151fe1ef8ea8a1c303d404247d588b6115c6f388251d59166615984d70d461f5424e849f006216646be825091d7096c10e82d290e3443c75181cd01ee21c444d88eb24be23bc263806708b613bc12e8637252e49a475282b524d63aac0ca8e9b042e0fa61a08ea884bb116c2638907259e10fc12e8eb10b760fa475a4239853e08e487086dea8e70a9c173874d28bb09cc18e541ba2ce505e19e8ea888d30fc41f68eaf1d5a11a48ae46dd86fe035415882731bfe0bb434486f90e061b7475b4e8581363a129f3cfc71d394f5610e82211d42379c413d10f104e3aca887ce451e3749f46f34e4581ee0a8c110890988b639fa448c29500ca46fc948921b0382071c47782591d4a1b7c17891970d120dfc47344b38002002c72243e989722244475925f08760fa400983eb09663ab2448c2990e0a12e437144b385321c1425c93c926ce167c3448e9d017a06440c78ea11d563a6c2598ea30c7a087436f910f041112ce1a587fc84bb003414c870501ee12e403387dd10c61b841f883eb07ea004c00680f70972019c6c38d890d6e12cc448889511a6242434b825d05aa0e4449a47fd831a3a7c92a812102ae3a740c984858ab23ad21d6c79f1d6d0d66081845506b23ab423984851d5e3c6c31e83eb0ffa249c19083ad1d3d4cae31e83eb098e1102326c64d2655257e233895ea78303a478e8f07099e1c8a9dcc78527713ccea2e8f32a77f156c2a8874e9d8715842b2920c84bf097c131825b1d85097e75e825f1f2d4eee2b5874ea7731e1c3c48c909ec344bc7b04f6ba7463dac2548eb2a74712b42528eb0a7170a5c3eb53398cce1a0a98cc5cd1e0d4c2e1908926a5f74a5c942828ca1430a7c85047df87321f7a978c1731c414b8e1cc8944a59b41843bd926d802210e28dac38d034a0e1a2fcc5f924b946ce0d3859702f545de07f9428a2d7049c0bb41eb83d617828aec04f011d040e0818092a2a71adc93651458a2645128a4c7890f0a27b28a3c7851289438e27585e69fe70e4c11a82c70f893b4e11a8ed29e031b347924ed3814a027c05180a1015a3c04769848f02d627b24b9c6b112e64b8a4f0c7870f1227827f4c35d07760d527f0c48f0d6e4ee42c44f4d8d9625ca76bc7531dad3bd611a86d721c53b8605280a31de920c61358235283620c276ecf311dc206047f04ed181b6035c53a857b0ae6176a57bc3950f12466a576c1811db929be7f48f3894db036406b80430795060e05180a10305249649292f11a75298e3c286b711c529363b5914693cb1e0c7c349c581460294024499d848e0ebc4adc28d01fa02c24acc5d1267125561cd88e291b713ac58348a383f6190a443ceb9008505260888197029120862cf91a28417070c10f820a903f0cbc405c7c311b51cbe3e380808c4f03d42e54595839e3c622a6c6b52365151e2eb8f068a230544016821a8a1f1dcc1ad4461a0be111c343445f848e09340fc43858ebe4f02100c363040108a60d0819b215908061db93bf1e8e08048fc4225870a10ac9504201a8fe4b12054c6110dee1aa203bc789072245ea023c627156e2a4c023845f138a2c149c5846115fe1d4c3b5863700ee144c3978b0706ca1d6c8b1859512222aa471688df15ee1e1ca438ac505fe0edc7a082470e9e1e8c1158b030bfe4f5203bc627156e2714582846115fe2a4c9c5876b0c6e25544ac8aed0ec2202c55481e5058a1654583857d15c202a440f88a311ee08a41128077040207f43b0870b0e1e03d422d86d5097a1e842d985470a9a14442878145246902a631b846115fe4e2c4e28b051526189c55b876110162aa42ca8b070afa2b8446480a88b2b0b140f2916327ce244446485949017189c55b804708be4e2c2308aff0ea61dac3978b0706ca458c4888e2d11522bdc3c3850d290e2b141db928d263252442478b028e5f2714582846115fe2a4c22f938b0ea615f4570872f15a60b341cc8e2d15ee1e1c2748a6c8e5f0d8c023462788c22bfc549804727161d4c4ad805f0c4e07840f28aa906be0d7417e9423160e1cbc57687590ef224444d78137139a00cc8a482110a2a3d3457b82430f0e521c562472f808e189c1ae835f03c2508c4ad805f05fa368c4d7813712c9189e2308aff1526011c9c5835f06ba2c1c569916b138a2c14166846115fe4e2c31b8ff30b2b189c310872f0ef2245c41087bf04520894385870f01ea172c15184bd0f8e21c4372404788be011c37b859516061e5c2d7848f15ed011e22f80470e961e5c193c5330631011e0238b0723f243740d6845f064e418c2aa84d925f50c9e22f83270b7a2c0c0238b0723f243742d9876b08c22bfc3a9895b00be0fbc17e949d07821d3c5698ac50a160e4428a917715ed0fbe15a92150426075c18b4327808e2c1c339876b08be12241f7859521ba51ac19386110d52459c3334327808e2c1c3b586730912165486e946b23f20fbc99b83270d3a418c309849c8d3b0ad47684595808e2c1c3398ae108c22bfc36a86f71606180c62a88e1119627921f7c76b05fa0fbc37b86510c8e4eec1a9943306ae1d3c28d83c902a50fbe0238b07266e117c86e83ef064e51848a984a2864f10142cd84a2808f117c3b5895b00be011c58186110dee1aa42de8327156e0bf43a784050bda481402b81cf2832) (q (ReplayFast.packedGroup 6 0xb43a786110f623a940e38371105608f43468eb123961f6491f81710b0646b43d451cb805e12d424e482b8132030c087882b24c648fc9568171098e130c2c18eaf23963ac23d8c38904ad19961f487b08cbb1974332874ea96f12441b394b6a0db00b410a47b1805a084a061c0c3052200b410980c30f623adc152906c809f116c0278de68f63030c148802d26f9198632d8660818700840138ea305420a547558ea7018603167728e9e81873a8c1518eb709ae3ac426d8eaf07e2137475a829b1d4a0a5475382a11d5603140618291021e00b437c825104ae09cc1b383831d423a740e18d3b0ff61ec401d9310a9c71e6c350874ea9b322cc2e254aba1ba0d92a21c4d7277f1a7c24e531f83321ff419f8eaa83af4c7c0eb81d9277d4c7e018930b88e2113a97ec68d1d49331e15185430c7a331a2e3c4bd098e130c7598eaf1d620294486433b897a0a9443f417f9d56066475a8e9f020e3aac0ca8e9b03223a740908e9f00fa1ff41ef833b02a606f41c385c702fd1cee110873aa31b463474f5249a49206647558e9f293e01f47ab524988b653cc2638067053e026c3ec88c30fba47043e3888525fa4c2c31e8ea3250a38f47508321007602149248e9b0a8649b450d530b81360a7c26392fd00ce53cc94892270fba221422d807d0f66536421f8e9b0a764924751930b02ad4bf603394f32522489c3ee888508b601f431b890729b210fc0098e9b0a76055c190820f29553b3e34686e49d870a7ca214e978c6e3a5c75182a91c7a0bbc17592fb0da219fc1b08ea89d2f18f475b8ea91d2e3a7a3bdc77b087106363cf8eaa811b489c399407d9d8601f498f8eb325fa3abc072845d1d5a4074327808c80fb4c7c759807d0976538a03ece9f263e3acca7994eb00fa3a8c0c685c30336067c6f38e9d1d56026415092e504423aa47678ea71d2e3adaa79c0f5262153c62e18e9ea9d718dc97e8eaf263e3acc07294eb089a29e41fb94efa25e3ac2a76d01d1d5953ae97e94e188e23aba97ed4e125f953a623d8eaca9cf00f475654e588ae4412a70d4e11d3d3b0e7618de6a9c34c7c75984b900fa3a8c2e1819b0342067c6f38e9d1d6a3aac07a854312514c7e07280d11d9e3adc240931f1d3d537e93f8256a95b03cc988ce9f0b86379a95ec0f3257941b6a0b8eaa80fb01f4046cecf1d6d01f6a7081cd03aa3a940eb807d1d3e066c0cf8e9d071e3aac1b8808d0cc73a947508ea7050e096c58e407d80fa3a6c06880e30cc6379c8cf801d07d2084a331c07d1d36038c7678eb71d52537c1a08e5e80fb038c98883211d86379c03e8ecf00fe3adc74f94df033606840e6926920da3ad433186371d5e286c2a184c50fd6221421f531181a2038c109801d039a467c6f38ecf29be3ada761c0d102d901f60c680e31bce01f49348215252e086475094df1d4a0c8411194ad1d6e026c14f8ea71d364c4440a8eb31d3e3b0c07a819b20da220203ec07d25fb3a6c0ce8e9e80fb194475b86571d5e131c6f392fd00fa538e75a81a11d3d4bf66f380d101c6084c8b381cd1d42088c75392fd2623379c75482231d4e052e1ef8e9e80fb3abc2a18eb70c6e0634190814b0fd62214a6c844100fa00340088881054a0a7c9888eaaa9c3038c9be54df9d42088c0468ea6a9bb16c429c54db898e132425e84c31d5e3ad47598eb108d651aa767ce9f033e068476754d98a8610faa6bc481263553562938eac811b039406880e30e2e19449a58701252e0232a69c00d1d4a110431b9296a9a3459c04d8ea4a99f09cc17554cd8642084aa65c0f50fad53268cf8de6a98f136c8e6541ba97a3a9a9b6c1a902b14c46a0d8ea4a4930aa49428219295a3a824bec107262107b631b897d1d660abc75282a91d4e0adc75b80630522039c069926b053a23bc92f86e30e06195c75781ed087d25f61578ea501360aa475382b71d6e018c14880f7097a1c144be51c986e205c2223ceb70e0a12f407b86370522039c29d844724923a6c031819521623a8c1578ea526da49aa858c19500c60ca4004887f24ea49e4007820e8013002400590b091d71c1407b8291056a0ac47518ea5221e4f547508e67239223aa924c4492491531614882a905563a8c75581c70652331e10787e7198d530e74d834b86963aaaa60c543297f1e7c75a5431824650c2a5ec1071d3d3b0e25b84b909763ac47578eb51d86448aa4ac1511d354bbe149825b292a4bbc95254bb8a76150ca4e4435832e064c74d8e9d086a3a7aa5cc46d1d6552de3448256a96b1c0c17454b388b617bc759429d81360a7443f54b1866e52be25c84b7097a3abc7588eb70c9e448a99fc46d267d52b610f94ab9d520d04751504187f64102a54c1951d520d0474d54a782424ae2a51c1ab02a54ea61488293052a0a647528ea327523ada027c4571d5a013c22a9210a717035426b8eb1035e44ba288c7d500ce3a9c07b8223007602143e3887b247214447518295038639141038eb70642137426b8eb51d623ff41298197032614ec74d900d1d3914463ea8ea701ee088c01d80850fa2227c3e7883f0f8e21ec25a94a30c6e529475b84dd09ae3ad4758809d04a614ec2a18e9b0a2244f41a58e9d1d5606449c554a59d4e088c07b82990e0a4a5c169825b1d49528e25a80f7259e3ac426b8eb70e0a097612e84eea943040419b8de70faa) (ReplayFast.packedGroup 6 0x3a7c07585c3066e0dce3ea8e7f1bcd0cae0658125024600bc195836da37a4732195c3231d6e130c013802100fa032c07480eb0cca3a8c03281211d3a026409180c30a76475475a81930b0a53643ec4323818a009c010807d019603a407580911d561994751806502423a7404c81250246030c087802f005a1e6c3cf874f1d6a064c9df8eb109823ff42c287d925221f7441c923f1166489c4478d3b0b8a0d9c29d832304ae3a94742920f0c6e0c8438083cb0e060f348f582d71d4d0c8e34486110922531c1f88eae818b032c0928123005e0314757847122ad031601380210196024475586651d460c8c75b93d5018a3a9a191c0270196008403e80e901223aac1918ea502460494326802f005a1e6ca71874f04a21c0430d82e30d9e18b41474323805e048409181250196009c010807d01d21994751864d0f7203ac0488eab00ca3a7404c80c3021e1e6c3a7879f1d6a064c3ec87dd247e22cc4478323277e3ac2191c1931b0e36241f885851a7612441b683730d1e1a2c97a85c48197024475586651d4601940908e9d0132048c061810f0036009c6c38d8901aa12d41f983ed1d4a0c8c1fa8eaf08d23adc06584dd09ae3acc75a8eb10326161402783f10fb221fc3ee923f24be223c69d832b04a612441b683730c7618fc3d84469a7aa3a9c754838d26c50fd619186651d460fcc1f68ea5038e12d406a80911d5601940908e9d0132030c08784d909a6136c75a8eb11d6e064c2c2868d0fba21844478367125a11a46f382211d524d8c75343238cca3a8c1f983ed1d4a048474e812507ea3abc26c84d309b63ad42d58eb11d6e064c2c2868d06462df21fac3f51d66199475183f307da3a940e384b500ca048474e80990186043c6c38d890b0e3adc26e84d71d6a3ac40c98585009e0fc43ec887f0fba46fc91f925f111e18ec31f8d3b04a612441b683730f6314f434591748b0f071c25a81211d3a030c00d80ef0c7a206c742888503260cac75a83f10ad7135475843f587e60fb475284b501aa024475586651d46048474e80c3004e133406584cf1d5e3adc75a863d03263a121f9c0911d5601f4a798eb307e6379c0798ea71d3e0f7493843f3a9e6041475943ed81223aac1f68ea9067e1ff21f6c4b501aa024475586651d4601940908e9d0132048c061801b0fb24a4443f87dd247e489c477925f111e02fc75b83ed09a6132c7578eb30c7a0cac00980ef27aa3a9c1f986890dbe1c0ca4f82ee87e700b4a2e8250865712d406a843b120e0caa1f6c1211d3a026406184b50cca3a8c03287d9247e1f7444780bf1d6e21fc92f80d5021e006c0168eb10646095c1b38d3b1d6a13642678eaf1d6618f41f892cf08760cae6f38455011d0c8e7588eb7096a026406180650fba223c43f925f252223bc344893f0646161475a84d9099e3abc759863d07e21b7c274843a864712d4017801b09220fc41f68eaf1d5a119c21140bf896a043c01684db09ba135c7578eb51d62161469d83f1296d02463328ea300ca048474e80990246030c087802d073a064405f834507ea48fc04884b509b6137426b87dd1d5e3ad4758888f0b0a34ec1f8837107e61242048c0bf024a048c32683f5247e02fc1a281211d3a06441ce86651d460494091810f005e00b43dc856b01223ac47b787b1235a3a942c191c8812300bc05f856b068a048474e8099018606443328ea300ca048c09287b9252220b41fa885f247e0e74087802d1b0e3cbc3d88ea50f32071c1b887f7046e1d3c048817107360cac19185ff0d72161a797c0650d121e643a786a11e5d15ae05f834502423a7404c80c3032219947518065005e048c09287b90fba223c1fa923f073a043c0168eb51fb23ac42c28d3b06e23a943d886a10d121d3c24883f11d5e15aca634fd99d3a12747b7c0650d121a8c797d4151d491ee63dc8eb5098a13047578eb1128f531ca2193ba8f7323b475787b9097e3ac23dcc7b90dd24d9a476c567298d0fd605f834502423a740c886651d46019404c81250246030c01787d907ea3ad447684b9096e3abc75885671ede448a476c0bf02423a740c88099018619947518065068a1f64013802100fa12d4446c0e910570cdc74f47b98e02170634f845f8f321d3a1fac4bb098a3abc7b794b91df90d16010802700fa03aca7980e909a23aca05fc1211d3a06441ce86651d46048c0618021004e00b403e8eb7068a03aca7980e91d66133426784cb1d5e3ad4758863d0b0a02fc476888d128e24ac1f9c6890f623a9205fd4f31d66133c75a84cb1d62161405f88b30b8217748e28e9e868b3adc0908e9d0322199475180650132030c6c38d891056472c948887f244e497c1a2853b0aba3abc31e932b1e0a1104756845500260fd41f991bf041e0cac19194711d521ee46f3890f00fe1de43c18b12868b048474e8099018606443328ea300ca472c94888ef244e00bc1a28eb508be18f49858eae88bf0e743328ea302460484061802d00fa251c34487b11d4a1ccc1908156868b472c0178fd91d5e3aa492386651d4618f403281211d3a026406181912522489c1ce81250246006c0168321068a1ccc10791930e9e3a940e193d51e5e3a84753860b08be46628e5c1230242132426384c31d6a3abc75891d5224520ae3b58eb702423a740c8839d0cca3a8c0328099024a048c061810f005e))) (q (ReplayFast.packedGroup 6 0x32e0478eaf1d6e131c0328e9b031e026403180c3021e00bc0168321024a3a9ca56821322ce4ab494880e71d4a1fe4477837102e2160c87a84a31d9e3ac2047c4731bce082c31b808f0642019474d80c3005e008401384c91d460ca47558ea9019602ec0cb818f027e3ad474f8e9d09b20f6c09381291f8e3b947528ea7038e088410492390f8e0db404440cb80ca3a6c04784c91d463aa41948eab08e6379c234820b0c6e0c8403180c3005e006c010802700fa138c0658ea7121a0f6475983cb29e61dac96e8567043e3a84324864f0e9e3adc0948e9d01324a4447786e50d1237fa2b3c02f004e008400d80651d36023c1948eab0186082c31b846908e6379c271832100fa3aa40658ea707b20f2c96e890d1d6653cc0318e851d4a3f1c74e812b0132147c8df92e52522070c22a88ef1d421b7422540cb80ca3a6c0478ea906523aac065855787b63a7a065c20b0aae196432f84db018652b4234863708e6379c1108e851d4a019474d808f06523aac2718321005e006c0108027005a01f41e58fc71f363a7422580990195155e06194ad08d2082c31b84731bce08847428ea500ca3a6c04783291d560c8475b85671122155c04c83cd27cd159e75b802f0e061c14759846d267e442c27f4557a95a224416b800b0aae20f2271c2ab05623a9c75294ad04423a12264c657041511ce239801b242111a625a820b011e0c840328e9b005e006c0108027005a01f4a6d8ea91d3e3adc746865f0cb23a8c1948eab05720f6c07483cb1f3652c2217c0651d360084013807d243e042c75592df06523a8a1f6c4a5105e3ac2105c02f041611c4226420b811e0c840328e9b005e00b407380d504363a8c1948eab1d5211c42278e2b1d3d023e0328e9b0186043c01783ed096a136426984cd1d6a3ac47598197013a53cc93a853b26160fb426c8eb500ca3a6c25a8197099a3acca79810f0186134c758809d24ea14ec0319291244e035400d8637088a023c6f38ea91d3e195c3c18ea30b021ccc106820b0bee146475282211d4214e46fc8ea687db0fb475984711d3e0cdc6fb43ed805e11c422583ed07eb155475a43eda9e600bc238844d0c6e112c28f853b00ca3a6c061810f032e12ec93a809900123a7475181270cb90c8e19180848657088439d8323800a081a11ec7e70e6508dea5e80e8824b0aa401694cc818b49d4048c321042d01e63ff9323105a1fec93c81c7065208dc10382c1250d0196061810f005e048409181251d3a026404880c500f23adc15682b905660adc7538eab1d4a3a8ca56837100ca0c8c11e8eaf11da3ad44a38eb11a76130491b423d812201e475b82b71d460cac1598ea50036034c1568ea706b2483c190807d047a055a1c7c1bd1d3d08f604880791d6e0adc75182b31d4a071c061801b01a60ab4753835900ca048474e82b91d560dc4a568123071e031404c8125021e00b4331823d02e21ffc91f882d0fb208dc26282591d6a07e42b49218847b006c04880d300f23adc15b8ea3055a3a9c1ac82b31d4a0cac0e380c30412467c6f38065295a03140908e9d0132160c11e87c9255a12fc25c842f1d623acc39d918129cd08f62c1809100f23adc15c812105663a747558ea506e20adc75181c70186039c0179263047a1a242518e3486b30884a64432b812201e475b82b71d4601940908e9d05723aac1598ea506e2071c1568ea7295a031407380990186043c017881324f2498c3fc887f047a05c425f868906550c8e03c8eb7024a048c3264079818a02440908e9d0132049409180c306463a9c15483ed00f23aa41ac91bd1d5d0d66751806500fa131c95694f31d663a7c1ef927080f30fb4409809106463a9c1548ea300ca048474e82ab1d560a9c7528371038e048c1c780c50132030c8e592ad07ea3abc31e80ef06b2379c03c8ac887eb02441918ea702420aac09186d501ce00bc8e691d512290fb60908e9d01220c8c75382ab1d560a9c752837105523a8c0e380c501ce030c087802f24c61fe411e81710d121a34195c58309463ac2191c3231d4600b409181251d520d0410b865525f10c8e04880d300360c8c11093d51bce24747574323a95a031404880e702423a7404c802f06463ad4264832b1bce0ee475783ed0c6e11cc22643ed87723abca5680d3065a3a84239930c877352b431e832d104e3a82195c0c500ca048474e8099018621fc92f9291244e01f41958eaf0c7a03bc8c980130642110429d8156865703140908e9d0132030c04880e7024a048c017832b06db11548ab432ba5ca1f5c31b803d29d90c8e0178323097a131c75983f51d5d0c8ea569311018a048474e809901860244073802f00fa0c8c757863d23260c8427143238ace473422586370197115497240c58122039c06981211d3a0494091802f0042009c03e819303223ad474f8eab0f6a170c77282b51d6e379c7538ea3018a3abc7228eb30ab20ee4938409182423a740928123005e032c1f68eaf0122064c75a80c58ace0db2048c027004201f406580e91d3e0cdc1918eb712fa3a9c38284bd018a03ac0488eab0cca3a8c0908e9d01320cac44843f58ace4cfa195c3ed1d5e0cac75886370aba448a1f6c3231d6e0314013802100fa032c07486651d46030c1f643f38d121b92195c3231d6e0314013802100fa032c07486651d46030c1958eaf07db) (q (ReplayFast.packedGroup 6 0x3a8c0328e9b00c6030c00d887f24f207b475b82b31d4a0d6490741ed811e3abc061863d27aa08320e4c0c51d46023c75780651d36018c06182ad054e3adc752863d0136488c39940c5817e3ad40328e9b00c6030c03e81c901ce0abc15a82a9056e3a947558ea71d6e026c0ca94ad0fba223c0e58e9f018a14ec2f885da818b03140328e9b03920aa475394ad056a3aac0ca81ec818b031474f41cb80f23a740478eaf0b06167c4958eb0818b07241578ea50136030c1548ea7295a019474d8063056a3aac0ca87dd111e0adc75b80e7017e3ad403c8e9d011e3abc062853b0be204948d18eb10b0624aa062c1c905523a9ca5680651d360ad47558195055e3a9404d80c3021e00b4062418d832a06320e4c0791d3a04a4017801b0042009c0168213042a192ca1a412589aa2082065c021004e01f407594f301d2133c75940bf805a02fc7518125056a533405f8ea3024a0ad40328e9b032e023c757854300f23a7409481270186043c0168a1b0fd622140659275013602740068ea51d6211041c186371e96086c352834d0e9d032e01680ca824b02fc751802d1d5604940e494ad1d4e0aa4065c0cb0c6e08520e4ceab0392023c757810f00ca3a6c0928a1b0fd6221492680bf1d46065c2a180791d3a049c03180c3005a49d414e800d1d4a1104157863704361dbc1aa41c9811e3abc08780651d36049450d87eb110a493405f8ea3032e150c03180c3039249d414e94d2839301e474e8129295a3a9c15494510c6e032a092c0bf1d46049475394ad0642019474d8197011e3abc2a1802d042e07b410940bf80ca3a6c05f832904163aaa05fc0bf1d4e023c75781c91d6e18f40e580651d36065c2a180c3021e032c0049274841702fc75381c90b660c8475483d92955072e0478eaf00ca3a6c08782a705563a947558329047a286a0e4c0bf1d4e019474d8197011e3abc2a180c3021e01f4156834501de49d41948e9f1d560f747ab40ef80f23a74017802d0136027475280ef1d6102fe00d80bf02e347446f340918c7a4f5404840bfa95a019474d8197011e3abc2a180791d3a030c017802d0442024431e8eb7017e026c04e8ea51d620acc077c4d70d46095c0ba84a2817f019474d80c3032e3aa40478eaf0a86043c93a832106523a7c75583db255d02464789117088101e603c80ef1d6e0084013807d055a0d1411b80ef1d6e019474d818f0132023c7578063018612d426b84dd09a21f747588eb51d662214048407981de3adc0328e9b031e02640478eaf00c6030c75394ad017e1f74442807909ae13742688eb11d6a3acc048c3f10a86013c21c40799d4e52b40328e9b031e030c04c8063017e1f7445a80911d4601e41948eab01de3adc3cf8eb5011e3abc0328e9b0a86063c01785c50b06161424d8eb0817f019474d80911d4601e41948eab01de3adc0478eaf098a52fa03ccea700f2023c7578021004e01f40b88ea7017e3aaca5680ef1d6e019474d818f0132023c75780c3021e530493a40bf80f252b40778eb701223a8c0328e9b031e02640478eaf00c6030c016807d03924ab4494836d04161fe4445853b0a863a941b38eb5017e095c34486a31d620fc424885830bb617c474f41c9811e3abc010802700fa05c625a84b9111901e6a5680ef1d6e024475180651d36063c0478eaf0186043c01780e705720acc7558ea506520dc403c836d02e212fc2c18eb10df6128a077c0911d46019474d818f0132023c75780c30c7a131c07781c91d4e52b41dc81cb1bce0ca42718eaa839303bc073808f1d5e0244751863d00ca3a6c0c7810f00fa0a9c1558ea51d56071ca6283710652331c29d892703963ad440994f30ff23acc4a1817081df023c75780911d4618f40328e9b021e0084013807d039203bc07594f3295a032c0748eb31d4e0ca426784cb1d563aa475a8eb107b24b6c49240ef811e3abc26380911d4618f40328e9b031e026403180c325221f74913888503960ea475393d5077203bc6f38013000a11040a192428753019474d80911d46072c75483291d56023c75784c7031e030c04c80630fba221494888ef255a1fe40e4863d021e00bc03e83d907960d9c37186e502e21c0c34485831c02379c1778fa501aa3acc25192cf1d61072e0478eaf098e019474d818f0186026403187dd110a4a4491380911d4618f408788812326083c9ea801303863a9c21d8ea108aa01fc41d8de68393023c75784c701223a8c31e806502c63a6c0c7809900c6030c0878d871b120c84184812b0a16032c94887dd110249d48c99227110a15149ea820f0026070c0e4843b103a4f3a065c08f1d5e019474d810f0042009c03e80eb29e603a475984cf09963ad438c8eb0812300b40658091295a072c753409181960ea40168469055e0ad47528eab01220db2234c0cb20d90fce26785ef0bb50ea60478eaf0042009c03e84c709723adc75982b725163a7a065c02d01960ad4a0b8212819701940b19469005a032ca7994ad1d663a9c8f182a9102a0c240a583548197019474d86371d56194475b864b0196018c0478eaf098e063c0618099252223bc1b68ea504160d9c1f98f4a8417023c75780651d3602640c7810f018649d42a18eb500c64a44991820b07510db60478eaf00ca3a6c04c818f021e030c93a85431d6a018c9489323250e082e1e693271d3d) (ReplayFast.packedGroup 6 0xd744e143458e2e3adc759871d0f2e53c46f382a306b2087c750832d1d4a492475a807d0bd20e3a196c2a7200901e6757808d29e2379c07383450f2a0d2c05f82d9102a0bbc75b8eb30e060cb475182c325f60d3432a836d1d62135475a92491d4a51cc03c874e86db12942988eac865b096425a94f11bce0a8c1ac821f1d4209cc7529249038e0cb21acd4f11bce53cc484434da2ce484c146434b817e513a1a2c0e70f2e1c748c6432d84723ad4346856a8647116c87042dda93e3aaa046c08d00fa3d5c74f42d98e2e5042046c08d1d4618dc16c87030e2e1c8416e82e11d6e3acc151863d1d5e11c4a79807d0b8e0f34a788de700c20c8c53c84d91d623ad404e949f1d5606643ec87dd10be218c1d586e121420d9c34494571d490b660468ea30c6e0b649a582eb1d6e0aac31e8eaf08e247e434242d985b23a5ca7042d985b20cb474b8eae865b18dc342807d064613649b984db1d6d0c8e03780e900561132046c63700fa0aa4763808d1d5e3a5c38e832325f6513a191d2851e7e38f2046c2a901190bc69068214847b096c16942378aba3aba0fec06500fa054a062c4b908ae4cea027ceaf01aa3a8c0278ea1046e3adc722816d1bcd013e14a806729e612d406a806500fa443c75b84d709ba3ac475a809d07e2013c0629291118621fc91387c724be10e4a5d83210646375c6f340c580ca01f40cb8e9f1d36170c0628de704a6220c44292270fa207f419142378576039c03e938b1bce144474f421b9d6e135c75884dd1d6a013c1f8809d0382019ca7984b500ca01f46c38d8903f607340ea8ea11d4a0a4c12d820f252221fc49a882d24be404c21c843b0d1e52ec2a0853d0a86203474d836f0695083e21a820b832e0664a6141ffa9e60ad415782b71d563a9475b819501360cea0fec32102a107b61108295295a018431b84b3118612f43278eb683af182c31a41cb80760a64a568e7f010a3a8c3e3806d250201f414c90131cfe3a9451e8ea28393054c0a885530abe50b20a6c14d1d3d06360a98e9a82e30adc3288ec6829b042438a84d129ad03be1fb895e8197120428140c580ca01f4061c53b02a502fea3f8e9e811f195c046c1d7042901e619c8ea880cb00bc0478eaf00f23a74093812900ca12d426384c5097e3adc75a8eb10b3e170425140658042009c03e80bf1d6a02340a68eb709ba03a44158e9f011e3abc3ea814d1d6e02fc75a80c50b86379c0328e9b0186018c0b8808d019603bc0c69224818b053475b80c51d4602fc75a8021004e3a7c2e1947d1bce0884753414d9d3e072404680bf1d6a008403c8e9d029a3a9c9898eb302e2019474d80c51d46032c061808f1d5e18f48588eab004e170c8d783dd020e1f546f384d5289e0bbc782821f1d621c0c4418ea111de09cc97e86de8393023405f8eb5004201e474e814d1d4e4c4c759808f1d5e031475180cb01863a7c2e18372829b023c75780c51d4602fc75a808d0042009c74f85c30f76379c7228eb2811b05c40628ea3011e3abc0328e9b0186072404681cb1d6e18f48588eab05560ac47538ea527aa23ac7338eb310362214929932b1d624604756408d81ce05c40628ea3017e3ad40478eaf00ca3a6c08780bb29e652b47598ea7085e0ab4153814d1d6e3a943f4863d0119072e0b880c51d46019474d80c3021e0ae41598eab1d4a065419492f6839305c40628ea3017e3ad403c8e9d00ca3a6c061810f0b3e3ac404e81c903963adc15c8eab032a4b620e5c1c900f23a7405f8eb50b3e3ac42c18171018a3a8c0478eaf00ca3a6c061863d2162499c755868d05623a920e4c0e702e202fc75a80651d36043c05d94f3295a3acc753842f055a0a9c0a68eb71d4a1f8c44581ca82e3031475180bf1d6a023c757807d0a7605c4a7994ad01963acc75380e70bde10bc15682a70bb63adc752863d0e664d640e54171811e3abc0328e9b018a3a8c05f8eb500f23a74010802702e2065474f8eab0b8617c43cf8de71d6e07243dd8eb31c8a3a9c8d783dd1ddd07262f880d3077a3d0a0b8c0c51d46023c75781711d56072415582b105723a9c7528eb70136071c31e93d51eed07260e480ef03da3ada0e4c0651d36031475181c91d520c840b88eab011e3abc05f8eb500f23a7403180c300fa1f74956886324c6082c10781fd03fe3a9c3cf83d91d6e3f1c1e58ea506ce4a943718259296907fe196822103fd083e0628ea300f23a740328e9b00c6030c0168e85237e3a940e1838305e23f1c750919904b20f3490e8ea6841718f41d641c982e23aac05f8eb504160eb20b8c08f1d5e019474d80c51d46018c061810f065207241058eb701de21fc956888124ee49e41078431086e05c46fe832303ff3c6c7504171818a3a8c0328e9b00c6043c00d81ff0f5e01cc0b8420f80ca3a6c061810f1102018c43f927924be0314751808f1d5e464c1078013038610ec750807f1e35082e0e480c51d4602fc75a80791d3a023c75780651d36018c06180210c7a07b443f919324be49e49ea820f1d4e004c0e1931308763a84759845b23a6379a0f6c08f1d5e0314751863d0daa02fc75a80791d3a00bc04d809d04de3a9475884d50b3e128c3528eea8393031475180bf1d6a01e474e808f1d5e00bc07381c9013602747528eb10566167c2518eb70d4a18f4775826e8393072475380d3018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd475194f11bce01e41108e451d6e1094027808f1d560ae4065814b1d3640540508e9d032652fa0a5c197297d032e01a8ea3038e026c25c94f11bce116c03c8295044252b4030806500fa230c43f92250f8e49e429d8089040e050c0c6408f806a3a8c0e3809b097253c46f3845b00f20a5411094ad00c2019403e808f10fe489493c853b06de081a047c4b929e2379c22d8079006a3a8c14a822100ca01f40ca8e9b011a081c40d92390f8e1cec00381530a7608ea046c19502e100d603c94ad29e2379c0478291056e0abc15a8eb71d4a3aac0e58eb3097a1c140658eaf08b602347508871006a18dc371403580f2023c15b81cb057600d475487830d061a143668722819700d40e58eb3011e039c52e86571d5a29e49d14035811e0adc75b807903963acc1578ea501360ad47558291295a53c46f38455011a3a840a594e108aa12f4a5694f11bce00d431b8e3b02fe53c46f3803d29d100d638280cb0069052ea788de700f252b40478291056e3adc1578ea5056a3aac22a808d1d42073406c806d00ca3aa42388eaf0392082c32a814a83933ab4a788de700f23aa4a56808f05220adc75b82af1d4a0ad47558455011a3a840e58eb307d6072471d83430f450726a788de700c2019403e86370c96241c0e4925f03fe3a6a0e5c481039507162368eae811b026c030803b0446096c0e280850f8e1f3c940883f20264a9404682d107421b64461420b80da53c46f3806504463a8475481cd1c760d0c0a541cb811e039c6fb8e9e82ff52a43eb414b861e4102047c06d00f252b4a788de700c201f40478eb3249e3ac404e817f1d5e052c25f83f1044605347508ea91d6e49a49208e5f06820ce41a182990c6e192c7558e9b0e9e065443f925f08761164a6a417f811e3acc036807d099a03a4015865708da469a0a5c08f1d6601b403c94f11bce01f4244814b1d6a133c51e80e91d4a053475b868d02fe082c22a81cb1d4249a477089868417133ca788de70a0e52cc4bc417f829a1c6c35589868297023c759807900ca01f40bf8455029a3adc0a58299295a53c46f3806110ca20e403e8e9f053217ec93883cd05ae1c0c27f417f897e02740478eb300f252b4a788de7029a3adc14c820f0f661f5c31b803b24d23a820a5c20b032e525205fc29d1d51023e03c94f11bce023c75784b9017e18dc3288eb705321c14065803504463a8443886e2806b52b4a788de7064600d4003803d0076241c7568ea1110618cc0e6883f03f2096416940cb8e0a12e4a788de708b652b43e387d110f6227c12e40bf811e3abc03c82bb29e2379c03e92691d4200ec11183230f9e20fca52821504363b1a046c293047901e67538079011a3a8c154808e811b02fc7598ea700f201bc03e814b011a12f425b8eb71d620ab405280e8811b05fc0a580cb1d4a0a6c04d94f11bce3aa405f8eb329e63a9c03c806f011a018403e887f24f21ccc19082391d6e0ab416c80e908660f6498442399d4e02340658ea5053602fc75994f329e2379c030817f013621fc93c87330642052c03c806f00ca01f411c8eb1014a03a415582dd9d560a8e194949484733a9c04680cb1d4a0a6c05f8eb329e653c46f3806102fe026c3ee88631d9d05fe0a580cb1d4a071c7548ea700f201bc046807d019205fc15583d901d20b6417782e7014a3adc38182591d621a3411c414b81963a940e3829b29e2379c75480bf1d6653cc7538079011a018407384b509b2134c26d8eb51d623adc0a5829da63e065c74d414b8d1a026c3ee929110c620b436f8ec30e06096417540cba9e2379c0658ea9043e3a84753814b0659032e05f8eb329e63a9c03c806f011a01f4754829d25d2032c25a84d909a6136c7508eb51d623adc0e1809d1e420a8c9138345237d0a7675480bf1d6653cc753807900de0234a788de700c201f4752809b0536399c93c922705ba0a7407484b509b24a4475a8345a63e292474d429d9d4a02944c2829d1d610b76752809b29e653c46f38061055a0aac75b8eab02fe0cea14ec6490c9e1abc75b868d130d032e05f8eb31d4e01e4037807d25d237e426994ee817f3a9c4e7807980f202fc39080ca82df11dc28140bf80f23abc04694f11bce01f475980bf1d6205bc75280a325d24b7c751829d06da1c5c75b912f05460d646fc821f1d410a760358e9b29e2379c14e87b705420b7214ec19505b905be757808d29e2379c75980bf1d624b3c4419227053a05bc751829b0e660d343db817186421ff474d416f853a08ac757808d29e2379c75980bf1d624b3c43e888b00f201f403682c305523b540b892df0d5e3edc75b80a1053e1a344958e9d0f6e05bc4f6429d845602fc7588eaf29e2379c759845b00f201f414e8ea305860aa4763817125be1abc177867114563ada14ec22b011a53c46f392cf10fa498c0e3829b0f6e0b647548eb702fe3b0c15592ba817f3abc75984b929e2379c22d94f300f20234030806500fa029496f8ea3068a02fc1b68ea505de0b6475482ab1d6e3aac0bf829d24be49e421f89270a760dbe190832929390db603e8e5d25d10d3625c94f11bce53cc030822b1d520f64755817f06520a7493c873286970a9ca67434580f201f405292df1d463acc757808d29e2379c38b8eb705460d6410f8ea11d520d1417091eb07b2008c00b806b1d5607e474d83290cd2) (q (ReplayFast.packedGroup 6 0xd4a788de70442506a000c03528360004a788de7001e088c11080bf1d420734751400f806a03aca788de700c2001c74d8eab032a01e443f9279249a230c3e380d501223ab40278ea3065247748c9832b0196020431b8075001e0c8c1648eaf0a761f6a027c001000e3a6c755819529e2379c030803501d601e446187c701223ab40698e9f1cbe013c750407980023aac0038e9b006a034c0678065013602740058ea51d6201e475081cf1e323ab405f80910f8e48e40658e5f1d45032e1948206817f00d406994f11bce08841098ea2812300d4a788de7019220aa03cc001000e3a6c75594f11bce088c03c8ea3065225ba03cd4d100033aac00080791d45023e2f88124809f00d406a804e80f301e404c8e9d013a3ac404d8ea5006a035494b8ea90c961dcc19c874f0b42510203cc0071d36065401a80eb01a653c46f38061118621fc3e3925f0102004c03c8ea71d5a03241118ea11de249a4757863701890206415803480f3001c74d819529e2379c030803501d6230c3e380d5019e033403284df00263a9c0868ea906720d0c01e8ea1009f528452e8eae807b07348204013a97a00d2000c321000e3a6c7558195006a03ac06a94f11bce3a7c19b81071d4e0884009803d1d5a2104757845b0296000400587ab0e7500f601e80c908ba1f5c3e3800b2472081a009c00703f61dd417e835a800f00d4a5e81fd046e3a9c03c8ea3052a53c46f3822103fa14ec00387c710f648e4027808101960824009843c810307f429d80070f8e21ec0278ea700f23a8c14a94f11bce00d4110923900ca3acc08684b90872004c103832124a9013e00387c700f23a8c0fe853b29e2379c22d8eb3019615640278eb4800f019403e81511d4e01e475181fd0a760c84242829529e2379c1108035098a3a7c19b87d506460cac003823b103501e6032807d07d20542027c4c510f600d4a788de7087e116c4154035809e3abc040803509b202fc75a40358102023c759804f1d5e01bc01a8ea300f253c46f3807d029a3a6c0ca818f032e3aac74e8eb51d3e427c05087b51d4a3adc3828091027e24bc2f8933c8123013c75794f11bce01e401a8ea3044202040a68e9b032a3aac03e806f213e3a9404881410f8e48e49078145151d053604881fc828302440478eb3009e3abca788de700f200d47518221295a03240448ead08aa0fdc22540918102013c75780911d36065c1fa4091809e08da040c08f1d6602040278eaf00de01e401a8ea3052a53c46f38221295a019403e814d1d4a0244756803d08ba03243eb87c7013a002c91c8eb1040e134c190909f05b902460a68ea50146023c7598081009e3abc0378079006a3a8c14a94f11bce0884a56806100fa0fdc048887f013a3ac4269909f01d23aac15981410c6e111c259845522b505060278eaf013a3ac4269901c8123053475280a3011e3acc0278eaf00de01e403e81410122113484f80e908963aac1598446812305040478eb30102013c75794f11bce01e401a8ea3044252b426d84d31d6e3ac4382809d02de113c31b809111223aaa0b7c079006a3a8c14a94ad29e2379c0308081009e3abc2698eb1013a1f744318221011e3acc26d8eb70e0a486c12c80e7029a3a9437086890aa2156c4e3414d811e3acc040804f1d5e01e401a8ea3052a53c46f38221295a018404d8e8524d621fc31b88ef24ee032475683f7028229e477e8eb11d6e1a3438286e0828353c46f38079006a3a8c110808f1d6649dc0648ead009e119475740c9807a1174870408f811e013c75784cd0a0643ec38d91871d3d02460408079006a3a8c14a94f11bce0884a56806500fa464c19082a2811f013c0e24081896a013c757806f00fa536c75b80811d6a12ec2608eb31d6211ac9278a790de24c6c74f4081a9b63adc0278eaf1cee155475680811d6611ac046c64f23510206a788de7007a03240278eaf00f200d47518221096e11748708eb10f8e07b4891404f80ca01f402780c9011d013e032807d01020c84a4a80910102023475594f11bce01e401a8ea304420a540278eb3019652b43d6807d032e3ad474f8ea929664cd209fc32100ca01f409f9494810302440278eb329e2379c03c94ad006a3a8c14a82210196053475b87ad08b23ab4106881b10c6020406185f51d62132c930816f0d124daa061c06500fa14ec0a0818c810300d4751804f1d66032ca788de700f2088414a820d24721f1c40d8863110a0244a56814d1d6e1eb422a806500fa020400384411d3e14ec0a98e9b032e3ad484d91908123019403e808f811e030c04840cb8c7a032a048c091098a05c475a4091809e3acc03c80351d460a54a568091019505c60278eb3099e53c46f3817108aa52cc2804171809e3acc03c80351d460a54a788de7044252b473f80ca811f013c759808f0197053475b408f811e18dca788de700f200d47518e9b009e3acc14a8221295a01f473f84c7012211540208e850a863a9475a85ef099e465484f884a811f3a6c03c80351d460a54a788de7044252b4030808f1d6e18f4263809104de46fc8c988c3000a050c397408f809e0534759404f884a01e401a8ea3052a53c46f38221295a01f4722804f08b612e475b808f1d4a028c15980e900d63a6c065893302970184461887f0fae48943e39279000a02240a18206819706540a58eaa811f) (ReplayFast.packedGroup 6 0xfa47aa8bd887d32e6c3378b2117aa297c4e843ada1321ac40ea83990af62f441d686c717ae1e146f043b9a6fe48b21d6cbd9079a15ec0dc8573073242643588b2105d20b341d6835f20850eb655182cd07ae21bc5cd81d5179a42e40a18d990f250ea60b58395073e3c4c395925a874314b43cb41d78b66255a0eac7510ea62f6c5e981d503ae0ea409a83a10daa24fc49c90dc87531d445ed93851736075c0b1875317a60754364875117b615cc2bd8bcd15462f448a88e2d179d075e3a98bd303aa1b244cb899506e60ea41d681d70a6e1e5a1d6c1d50ea62f4c305875117b60c4c1d643a9932a265c3a98bd303aa0dcc305875117b60ea41d6875317a626544cb875117b60bfc1818bab22f2517c33a85af0b622f3c5e884ff02d647d46d443a98d9201e43cb43a18ea62f4c0ea86c9132e265409b83a1062650ac20c81d687432a8c09a8995132e1d4c5e981d506e6182c3a88bdb0e9e2c843b487670eca2e6c0aa8bcd17aa050c1018da1211e365a1b9c6c90e9a145c28c917903ae14bc18e41d58ea62f4c3a88bdb0f1e1ca43938bd707420ea45e7848f071e058c0b58bab05fe476c473838d06e646ec18e803103aa2c841b1852d009612846e68e4b14e20ba21d6c7630e9d0eae0a18d92875316bc3a98bd3075229c45ec43a98ea62f4c3a88bdb0b5e0ea43358bd4871f123c1c743a997ae1c0c1d486370ea22f6c1d5837909e22ac21d5cbd70e061d445ed83a10f1e1c9c2e48bd109fe47d40cc88f91642235c1c28b9b06be376a1d4c3a10ea22f6c394872721ba16cc7f08bcf0b922f4427f91f51bc90e863a98bd30ea22f6c33a866b278a2f621c7d3fb0d210dce3a88bdb05fe1d8c93d436f82d6496a0a2c3bb02890db616487a486b30bf49d3434da4020cc21a2c3b705924a321a1c6c903ad0d063c482f512090ce647c88d707090cde24084fe865b1c4c3cb432b8ab2491a16ed47b29323c7216bc651211d0b463b585cd0dfa1e82164c3e307c251f43d142c387360e545dd42b980de3fea154c17702fa069c2d142a39e7a3a0a134c22d1f95029e053825f1f2a09a47d5429d9b0a112a14dc2b526650a3625684a9222909c607d80b484df1ba4721425d8ed61e9212dc8190f4908f6265849a847711b487d41bb833e06ec06983ca8473033406b81ba846f08d4032411f823e3fc210dc2cb10160e12107c69326020dd2106c2fd28c24fca105c6cf1c5908262c8820783ea00d2102c11b02f1066e08d819b02f107fe0fa80798f2a01e4530831c83fb1ba420041ed9cca441c22e91008397072c0f68e37043e40ba0f6c223043a38ca0e5d0231c62088480f41c9805a006c0fc404d809a48420e2c2710c41070e3658247051906662758708831b1ad46bf418b8dd21e8a0bfc73522d905c6308801f003a199c109916701ce43d20b7d11b1e7d05363bf815d0fe624620a5d3af0e15051617e8f3f06ba3dec1f083e306a6015c94a414197f613ac5f5413f814a13548d541258b6a49ba065c1a72779030ea1386a8818308d421890e6817f038c10a409185c20f82044c6110c1619f2042c769221a0d541f082c3283e44f2040cd8d1b1e062a01ec06d007901f614d8e8480f31064210853728410196359931c809f1b5c38440358da218d2009c6cb0d4d003e09b91411411002e0f9813706390026163904920961a3481d40078d7e1b5c3038830800b12ec0cc88c280070ae48dc40019d3e000401a810727523a9a000c0350002000c7578e9f066e52bc25d83f4800700d425c882a8003000c7518001006a034c03e8ea91d3e0cf49208e0480070004754855729e2379c03e80031d42070c01a80eb01a6000400780050f8e48e4103832100124a040098ea725de3a9410480071d36013c7e38205031e3a72004c0031d42070c00780050f8e48e41038ea9000200d407594f11bce018409f8e9f11860f6c005400580063a840e194f11bce00ec0078001000e3a6c01a80eb01aa021422a8ea91d3e0cdc08380c906463a9c7568eaf010221041fb901d0a76154431b91571eee1f940044003801e00d406794f11bce01940018e9f066e01e43e380c91d5a001440d9279244e2214044809b013a3a942ca8eb0811353c46f38035000e3a6c74f833701923ab4075806110fe29240618eb51cee3abc22d8f1f06450016007803529e2379c74f833700f21f1c0648ead00b600140008ea907b6081c19092ae800b53c46f380c91d5a00d406780cd00ca0704002803306460fdc7574079800253c46f380071d36000c7548e9f07b6003c01a80eb00c2019491c800b118604fc0c7920f1d3a48a4752400b813602640058ea51d3a203c10340038002000c74f83db1d51000e0098ea7001e00040038e9b006a53c46f3804f0006065c75a8e9f066e01e43e3923901123abc72283ac811300d40038e9b1d3e0cdc0cb8eb5031e3a7400780d5019e033403287cb01120fb4756408980b60fdc01981c1236208242b286370fb5020601a80071d363a7c19b81971d6a53c46f3845d1cee3ab203cc035000e3a6c74f8337032e3ad407594f11bce172c0448ead0faa39dc757400380263a9c00780071d3600d407580d529e2379c03088c310fe490c00187c724f2001429d808904121154218863708a23aba027c0071d3600d407594f11bce026c04c80c11d4a3a74407922e801f))) (q (ReplayFast.packedGroup 6 0xafe035805f1f0e404403690310afe0afc40d8779123223044da85430bc115fe19483991eb50b3e192811300da01ac020903f1c1a0e648188f87059e26cc1948f5a859f0104036806b06a20e743988791072e265416785ed03ea288c0f090f1143d0c9689980df019e0c9433782ef0afa03742bf8575037a18144bb457f81be033c192866f05de15f4089806b129601044bb93991366285416681431f650c962bf857b04fe16cc86e8711064915fe3b1857f0f4216cc2bd827e8aff15f434080df01c215fc38046058226416c9cc457f8d9215ec192c76301ba09fc2d9825b05b34264a264113822627e215fc76f1fc9044e16c8a07064a28443ab82bf0cfe283c4ba80df019e0bbc089806f00da01a472381f513261afc1629103216a18f42424325819e25d416c8a070226037403691331362080c2bf81bd20610b6616c82bf141e044c339866d1422281435d82cf13621d6c8b686031056282a16cc2bf0226037c067806d00d207843028974857f0afc503867113f10afe15f82d90226037c06e91bb0bda0c5c1e587470f450afe4fc8677140a0afc0f0875706490b6616c89b1022601ac03683510f363f9216cc6e91416181c36a89f90226033c00b802312ea080c1c2867705b21c4480088d5140a1cf40fc42bf903a27e2089c9f9057e283c3388a070226207633d8a10822720bc4ff877d1222232415f8a0f13f225d433b8a050c0239044c982bf141e1b3c502882f13fe1d643bb811303c21e5c2999422809f1acc02742bf903a209c508882f13fe1d643bc891911820afc736805e905f15c44fc4827857e27e440fc57f04fd0afe4fc82bf142225d440f86791409207e4138a070c0216cc4fc82bf142215dc4ff90dd0daa3d1c1ce835f136225240a183850406207a413c9f9057e19cc50842bf8b66209c503882b14160afc36a8dce905701bc03686110dee3baa15fc827140e27e43368a0512ea180c15f857113fd0afe35d806d00d601a43ac916d090a088c10e82bf0a86385a413c9f9104e15e402f48278eae1de4410c9191182438a40ec57913f1143e036806b06ca0bf42874345876e4c241a2481b8eb21d6c4da48198b6a1dea40ac5d312ad204ea3d836c901f143461c42b38d4e1ab4159940890170ac4351480989ce13ac63e47ff865642047a347fda2b624fa3fdc8b70e1512ae36b84ab0e111fe61e4949885bb0b74a3d84008fef27bc53b8c548fd306b46e747e781423d9a135c83704d51dee2868490801b4b34006877a8b37166c26a94408fcb44b489084a91e1d1f8e16082cd17f51f6e8b085388fb34e3c7c647d58eb244fa290c74f0a46148401947d198be33ac1cf8cb0880b1014a304269845a09a476584ad1fa91f2e5ca8b29058e2d7a277c4bd0e0a13ba133c6bd04cd1f2630386d71fc11ee6072849a8f6f13f439142458d96186412286a88ad315a42fe47b581324b4a1c0c1a5070245aa3d9c7210216134428144ab89561a4625286908f6306a40a84087a0aa021c07d90fd063d049e3d1947d0f49021e7878f5920aa51340c0900f010e049c18c45078216141a164c9eb07760d7416447af90123ca20e2c3970d860b040f281c48f5b4f5c5f886b91ae50e3e286816b071d1eae14e8666869b0d341e8478f8d7624ea3b3c16b0e5d1cee3a986bb2911114e1cf845328ed113637392d128ed04a60be817b1f9a04a401780e5089a15b2399c7530a99162e833884f11520ddc39f858a8e5f0e7c42686e68e571d4c91647279e263cd44024719873a1cc2389c4ed25c51bc60cf825a8ddb1d2c3a4814f02551bae17782868dcf0e7c92d46e5a2d647b40bb46df8dbe2c2c35a8b148dc7174470d876d0dc31e940d2825a8dbf1aec3598b088dbb279c216c559085a3c5236cc51b0ba2256470d876d06f210b42b689e70dee4252352c6e912b11a8e3a3874d29bd175e2eb90e88d27048c9b6468f855216a2345c12702f9199627592328cc71afc47a44358c2210d232fc76f1fd109ae35c826a8403060c10045878d8e1baa2afc0e30b0d11ae235855e8cbb12e4a7245eb8bd645da32cc0ed2551195617090d08c7f1b1c4bf463b8d9e511a1bcc5af06f1151e3b685468beb1b1c373402b805627322f4c6c5112d172e3ab94128b8f1e1c73d4309861250ca2e2c6c7285d1706367946284c31e1413045a18ea222622cec7651ed116563c293fc8b0f0ef49d2456b8d7e4e322b4c5ad2239159e36386ec8acb1754884455f899a097a2abce872891151607d80548197167c065454180ae480a08ac18f022914f696191268a230ad410c45098a121782271c73f06ed137699b870089b71d4c166919a89931d343a2928d0b3a475a263c14302990b2e3af82ca89831bbc72144b7a5261df225ac5d31e0d12ce3c1905483331af40cc44a385ea3fba248c16b27051216892877888e718041c2446d87361afc481446987325232223c3991205110628a914124b110fe2e490dc887b174c9b744358dee16f435786cb1d1110be3b7943e884b46148bb828e87eb184430a825687e307d4a1143ed8d8a255212fc5fb24b9029e053825f1d81093610181430669077e12681de87d34ae47a342f186aa0d5c15a82f0875b0d7c2f641c7838e481a0eac1d51546426435883ad177a0d8c79f91bb062e15cc5cd90b90af614a45d58747179a050c5e88789072a) (q (ReplayFast.packedGroup 6 0x1774036878718e6033e2c085af0db101b63c483cd0f0e31cc560806d037236d41af8bff0dc631c40a18d95065640344ab406d8f121e1463d878718e616b40369315175501b63c4878718e6172421f878518f61ba463e8f47073a1b543c682c7079e21ac3df866280d71bdc6e7406987324e0a02fc5c915c101162e48cb6808304640a94025a862054a010c2a31be1005e089801706c6010400b8025004215cc50a4025802e44cc0108113002e15dc3398a43136a1d7c40f85b31e8e43741ce83b70daa19e44bd89df1482180410d40218226005c06e80cf0af600840db92c48043005c2bd805f04fe16d42be801704fe16cc06e802102ee01044ab8a168047181c3204017802e262c4a08023025a143c4b6916312321fcc012900302b9009600b88608047009400b89770ae2005c4a0805f02260374067897b1ef6400c01181b721bd008e00b89411316044c7bd896d22c6246446087f312ee1154499802300da01ac1ef83d90bc216e42dd8f230bce057c7c08f8902620a84a654025802e217a011c0230af2008c23d80230226009422a80170ae225ec070835d12da400c4a0877d12322304499805f01ba033c036806b00d206dc2f088271f0216e42dd85e7098e3e2c70a8295008a532a070c11301ba033c037c1b707cd009600b898a804725dc00bc023207e0104011850f13661d448b18911002e50340128e2d142e1e1c1f640178082008c28789b300de017c0708017145a187e4109162802f044c0678017016207d431d40e180de044c01180e120421a0c3778f3a80df008c2d88797004a35f48b78686804b1ac402080230a1e26cc3ad806f00da50340128a2d22c60b1448b848511b21b5407086c9144e4f0c7e88a2281c3008c343402580821b343638a1f27e2289a011c57900be008c01280e10efa2464460861f0b5e411c4a8461f81c200942bc805f0a1e1df448c88c10fe6008c192805f01ba033c0358021002e16bc05881b702f226e40a1815d1d76179c29884ad1dcd0c963be89191182411a070c0250a76143c011857900be044c07080dd00da01ac034896913aa050c2d78a590bb616d47118fc11f5208842998fb907be187a012c0250ae2292a012c0250ae2253a012c5790226038406e80cf00d601a40108017004a15c405881b702f228e42ed90ad13be1c9c0b58deb02b63dca06fce6d26be0662012c5af0047033c2bc80dd004606dc41c8069107a38e2011c023004a033c2bc80dd036e0c9406f806d00d245bc17581ca903720ec18e4025864a15c4011857908f60092322c14304d1009633f81130f2e20ac3b580e101ba033c01280170da6127432285db251a1e947b883d901620a1a322c76b0226008428a853906221a3c3268e54864b008c2bc87970e3a033c06e806d00d206dc0e54023804619dc445402388f615c42bc83150a72220406e80e10a2a176c3a2831502260d740f08017004607e433f8645111a25a44ae881b27ba0c92322c6450225223606e80e10a2a176c3a2811300da01a4946825d050a51941ec8edd111a37ec1108f2c911b01b403580691bd6056c1108f809117005c011884d9afa07e241cc11301be033c00b802310721e5a41ec06d204a087c818483987ce0a0441c82ea89230e54248483994e207e2287cf83022506f617f94068227044c42681bd0f0620f441c903f0ce22a14166866d14e61aec3a9850f073a0d94707807713e520e60de8783107220f4539875306ca0bf4089806d00d61dbc707835b13e60e743c483910d8248b2441c5b30bc120f60de878306ca0bf4089806d00d6220c41e873091070e6408948638b5e291241cc839037a21343c18041022619dc519877f123621bc43192a32819218e0de87830d9a42641f84839837a1e0c1b280df019e0bbc889867f1072218c44589a090c7044c41c81bd0f0629ec3bf891b10de21341b282fd00da01ac4314839909a06f43c1867f2226037c06782ef0226220c166888d111e0784318862d11220f54433886910d620cc48987bf241626ac479866304561b543548838912306f43c1806b06ca0bf4036883c911f037c06782ef037a444c3c1867f110622341b282fd01c201b403583430e0220f441cc0df00460944089884d059a06f43c183651c1e20e44d58a811dea27ca41cc113109a0b343bf883912362694437943c911b06f43c18365111707d436883431119220e06f80cf05de06f43c1836511060c541a1888b0da222361448e0f1ee1222e08981bd0f062a143bf891b10de21341b282fd00da01ac43189a89107044c0de8783150a1dfc48d886f109a0fc495189a8910318c43cb48718d9e3c92432c6c12761218e41e943c90c315c44bb485f8af225da426c9770ae2044c4bb857d037a01b4035897b13160d943be839905fa246c43783d1107b0e743b7835a90771d3429c48398eae1acc36b8484906f1e1c48148318c020e3a417c4810e45209e037806b13c520766d89320859f0e7499641bd859e15e40de4325905625820dec2cf0ae206f20dfc3910dcd06f619281bd12d2017c4a7877d123223043ac85e1037a044c037806d00d601a40df8f8720a240c471c83991d323f7a302c0f31fbd15fe194904c857f0e7c82641bd859e037406782bf0af206f215fc2cf064a044c036806b202215c42bc8f87057e292c0a1854313aa415c1a8879d1fc9) (ReplayFast.packedGroup 6 0x1d8c3cd82191a3a30b46918b6f06fa080c16682e91b9104e6089806d05fe0f041ce80890e721cb43c68139185a348c5b782cd079e21a4423833103f6080c68e82678dee18443a78eeb0d0e146c3fe4139822601b417f80890272099c14ac61104ff14543a7426796da01b41e08c2b02260e7439c872d1a36080c198884710d250f414a8bd882730224089806d07820e7439c872d0f1a04e45598a8d059a0f3c434886b108e1efc19882670406017c0358ae48273022403682ff07820e743c5878d04fe0b341e7886910d6211c3df82a30272308c8bf843e82730e7404487390e5a0cc41998fef040604e41a88cef19e61724a4d43518a3617444ac856d0e9e1be420142a38f1a0e7416683cf10d61efc133429581121b2c716427f802e0224036818305fe09fc15d82c716420ebc4c181f303de05d4997852084ff01b41e08b2f073a1ce43c683cf10d221ac42387bf1fde099c5b0857516c9092e37b8622822701b41e0839d011203743c287390f1a32f46148d1f0226256467a8b6b059a0f3c43488471fde2b9a0a5c5c90f41044e3c28d1f01ba32f41ce86d50f0a1e2c3c68b6b059a052a044c7870f0a34040448d030d8e044c1258cfb052a21a445e827f05761c8c26f82a3073a266c99642a3852a21a43c380dd196a1e341e842958f0e0224681811300da1ce43968913108e1de468291f90cde0e741e08b6319fe47ec610427f8f0e1e1468080891a061b1c089824b01ba32d4036878d079e0e74136c18b03fa4cb43a387430712032c35340898f0e037465a81130112437413687870f0a340413f806c84db1e1c089808923f20e74381824b19f6037465a878b0f1a0f3c43587bf242e1c3a044c70302261e1c1258cfb01ba32d43c28d0100da1cb46828779122e1efc044837d179e485c8af41138f0e037465a87851a0201b436a86f70dd233fc681826d1a0a044c1e0835084db1e1c3c2826d1a01044e08987870f0a34043748d030df6037465a806d05460a5406881a1034e0e2c1238bcf05da0b1c6d8438b871601b2151c7870f0a340403686a11e810a5612593cd02261e643c387851a021ba468186f719fe1b5406e8cb500da1cb439a82a3048e2f3c33188f911ae190c0fd829520ca158c1ad8350852b1e1c14a806c85471e1c3c28d010dd2340c37b8cff0daa037465a806d070e0a56182835082271e1c3c28d010dd2340c36a8f4702263412125c7870f0a340414a87631a0a092c136c6d50dd2044c681424b852a1d1c3c387851a0201b413683c304960e1a136c7870f0a340403682950e860df45e780dd196a1d8c682876b0e5a0a8c38182c70ef22444419826d0d9219f2136c78b0f1a1aa411580ad04d90a8e00b84970f0e286415187a70b9e03a414a876b0f0a3404036874306fa2f3c67f876f1842340c363863f0f6e1f4c07e8b63040602b46c842a3802e125c3c387851a0201b414a874306fa2f3c06e8cb50ec6341450c872d0f1a0e741e2843d01d2340c27e86c705461c8a24bc7870f0a340403682950e860df45e780dd196a1d8c68280d50b9a1e9c1ce843d1a060b9c2c3443d8e5a1e3497342958f0e1e14680806d087a0a542e6936e887b0f0c37d87a2852b1e1c14a857b1a090d466108b630f161cd416687fb07090a5600b878701ba32d43c28d01143201b4396878d052a340c37486c703160e741e280e90f6e0a8e15d87bc852b1e1c06e8cb50f0a3404036872d0f1a1de448d886f02261b543d087a3073a0f3c13fc2c7179e1b2c123837d0d56080630b8fa082271cb43c380dd196a1e2c24282cd16c5037600b806d0f0a1cb43c58787076e4c2406e81130b92173c2e68d010402341413f87a303161b5437d8d0301d212140d98e6284ff005c06e81130b9208043c387851a0217342e7806d076e4c243a3876b280e092c07481b307ca47ac34241138f0e044c1008d0519f603742d9872d1069080600b820100d9044e00b806d040203742e8858081c3005c10040dd81ba01b49a783b71e8e160206ec06d076e09743d38e69215a1e143c385b10f2e1a6c680859906f101b63c4806d18c2037463f80e102263d1c13f8c7509fe202414a83db1bb90a869c08198852b1e2427f88091b8109fe00b878900da318408989eb17fe27743c38c730f0a31ec06e8c7f0ec610f47f38f4703662b042ba8c71210209be0a18d9482271e243c38c730ba231c42e48c750b6603840368c610e6e044c7218bff1012178c45e91111581044e3c4878718e6174463885c918ea16cc0368c610f0a31ec06e8c7f0e6e1cb439a86d50dee1e7c63c8ac10bc222f445288d723ca15245ff813906c2228c1a840e1802e1e1c3c48c7300da31843c28c7b01ba31fc3b1843d13ba09bc37486c70cde062c5ff8b4321ba31e41de947b040608641728dad0f761c8a06ec0170f1201b4630878518f61e1c63989dd01c21a9413786e90d8e09fc3a1876b0c7e1a9c63c87d3092e456c06e932d28f60b9439187b724ba36e46e1863d1b59038608980e1231609fe39687890ef2245c46c806d18c21e1463d80dd13d62ffc39a87a10daa1bdc63c83851685044e3c487870b5e31ca070c7890f0a39f463d40dd8f0e1e24639872d0b66172441a8c7480db1e343c4806d18fe1e2c3c38c7301ba31d42d0886f0b921e1463d872d1fbe0f441ce932d18fa0b345a140dd8f12)))) (q (q (ReplayFast.packedGroup 6 0x23d61b2857b0ae623d43a98131127201b44a185b3121a24744a3839f18fa36ac63a494380da43747a386d5073a251c4a18cbe928f01b4916491d923a30aa486c06d1219250e65b84eb262d25060d692ab079524ee29c881b0a32145c0f981ef0065178e2e885e292730e641ca8c60926b17f494f825a926724bc34346478ca2191c08b492f8af606e23d4c76b0dee1ea2496c0d501ca06d2495d4df0515223e7628f9904c63eb2093c3dd024d0436086888e8fcb1f94494c929094e12947854929a23e12b478640218042384425284ad1be9249e38087a6924b173c3d244dda1ba13c426e8378923b01b47aa8c22922b2e6c5e689031545243665f8dab196d24261cf86e725a2128a483d3cb21c523d663b8cb911ea30946788ae312070e7c7ba84a291eb31dc1c88cb891e700941ad47ab8e921d343d548f181ca1c02475c5cf11d651e444648eb85ca23aa477c179040a072450442dd8a8e0b72476cd0719e2398467e48eb904e22349ff48e9876e4acc94645a3899235c42d1430d8b9e10ac0bc830d2541234607e80b4838b180405681c4913f1d8ca0086e91cb60df40c590dd078a1f6e2ed80d5289e227a3e0cd0719e233f41cc87c1208d005e00b87da8fcf005c3f34813802e204a1a2c01706891f6600b87d88a83005c2a04127802e049a1b9c01706e50db600b836c83ff005c0ff4209802e082209fc017027d047e00b811e919b005c4b248b7802e4fd203cc01700f1083600b820c85bb005c16e48b3802e4102451c0171e31000e00b8002913f005c9e04899802e50d22c8c0170b21225e00b8f9a9123005ca494277802e09da447c01728f50ece00b83b2911b005c78e488b802e512a435c01714a10d6600b835890c3005ca15485f802e44c242dc01728410c1e00b8306907b005c9fb483b802e291a20bc017082d00ae00b802a9073005c8d74833802e427a415c01710b5209e00b91ea9043005c8bc481f802e45f2074c01701d100ce00b8032901b005c8b047d38dd2091c3e948099c9e4274613437d8dd20df4123874b0e864d841c680cb0f411ff646a83848ff747f468247d384021e823e1c2ff0ec60f0474947bda89a282413d919d06c91eee17f83c528b63d1a3dbc2cd0e730e641eb47378c2e4e6a39ac7831f791b76036875b1eb64c941ce86631e9e1a6a36cc36528991a7e0368d151972341c1cc81311ea91a6e35a86bb1a3d19f61cc839b1779198e36186bb17b1190e3ac93868c8334646be8e4117ad18960f093b28a4706940bb85230dc9188e158818a8c0b456c33345f58dd24cb43d087450e861dbc2d28fc70c7d178e3b686dc82271ba42e4814b02264cb43a2876f0c7e3f1c85f45cb846a083a19fc33f210116ee1668b648b73005c3b582d11fcd161e21393b51c81158e30085628aef180417a875f040639cc9d5880c8acb1d9c613456385ea1d7c6dd86e68a9721147f74521839e18fa287c7470e960c040c591970c7d13f6377868289c7242c939816b1c9e212c2d9839d09c601a212bc25729020ac43d144c7920616cc4898e4f241632ea24bc6c30d6a2f5a21fc61128dd10f62aa905e83f707ec9b4442385ea01b430182351e4e0dec36a8851221623a43b08cb2875f30841cf922c82e71d6c0b941458ede05121d2c2cd16cd0e8e03693b087170b345b743518c0e0d42135ce4103ca0b040fdc26b11a1077615881dd03f64d521a8c2f50ebe23a47fa88e126e908069b082010c7d09be42586ef0ed6184413785f486670bd43ad88e885931b1c30885f5292e462424d8031223109be8c481fb068d099e00b876f05910626056818883f71d14a20859b26dd05ce036932482730e542e541318d7a1b0468a41138b5a17243a487430b461a7c0a540dd8d361e9a044c7630a2a43747a3895706f21a7c1c0874e80db02241338089022601b43c281fb04de0374690876302710376137878515ce037465e8a290112044c39c87370e5a1e2c3c685a10ef21fd43e1890f02e622843b7876d0ed630a467a8d1902863fbc1d2815d0a920cd42a5815f074604c426282030c0a1f5a137c7851a261e1457380890a2a16bc089853908160374036872d0f161cd450481e10c4a233448b87791a4215ec2b993850aca33d46148157037209ba0fdc0890b5e39f403680890a2a16bc089853908460fe41bc85c90ba216043b181fa84cf003c036417380da04e600b85150b5e14e453a945f0842492c96e80330e9e05d42034113811201b40078089022615ec2b9806d0b5e15943b18a750a2a0bfc3a7813501ba06e4036878502a60a545738cf51b2a050c61483c106be519a089c12d011214541338139217e058c08987850f161e340b94113811216bc3cb85c914fa1a6408987a6827304e42c04267827202241338378852b005c7b642678b9216020fdc2ff07f505ce6d28d2082730224036800f002e386c0b985af0ba2433c1bc876d14ea145417f93f512e2279c019923124fe4672089c0dd027207ec6608783027203740fd8cc10ec601b41e08c1102260bfc1e28089063248c456883511b3a050c65941fb8eee037409c806d0782304408982ff073a022439c872d16aa1de44878843066207ec1018cbb0ed6099a09cc11300da0bfc0448333052a04e43bb8684866704e43bb876b0d090a8e3648e2c8273044c03683c30782037409c87430ed6) (q (ReplayFast.packedGroup 6 0x1b40f1820d97b61b0c9cb8b6e83c704bc68b875318fe330449c805f00da35f42d78d0502d61b043d7890b025a49cc3738c2d03c60bf46908625063907ae38c818a83bb07743b686c10ea201b40f5412f825e1d4449c804500be01b41068cb70d82131c4db420d80be04bc3a88939008a01b40ee876d0d8207ae49188e3245a2304488839d2416212c3d288831a11078e137868283bb1b040ee412f9272011465c8d07074a30940978bd303c60b045b341e380be3f7c0f587570b66393c688412f85fa31dc510805f1afa002c2d78cfd0e4e05ac09688ed0a261fe4a1c817b0dda08343414113a7a20de2022c4230ade16c402f8d7d0cfa044c7928a7d0d82011451a8a3117b633e494e8d210c06089c28a90bf0b92003c0b1913d1c9e42741bc80b7030e3474616848922b6201440381430bd2232c3f888951d921a5c720815f02ba12c421b8233007203d409781e2844f348467c8d050a1a123c1178163234a089c0a18c2c845f229c2c7422785fe388447390810062128476582711f1d01162b785b11afa19f4360837714fa17740ee80ad044e145402290bf001e427489e80b7281e0d9476242278cfa1b041bb82270ede0f0484e91a5061a3b62113ccbd196a123c65989f713f601b4608940f03d232ec727924706ca4e547de41e98a1a123c30187590ea61de448889191192224c45488df120a1fcc9b49357096245a48fe869718aa0bdc17c81e9081e089c25e8193045e48d20eec75300da238c9168911073a1df4905884b19e5044e211864318fe15342b78cf917b619f402f81dd0226145485f85c90716393c616876f0a45077663f854d0ade33e45ed867d1a0a14340ee87071a4107762b78cf91a0a143463f8cc10ea6017c03681dd04de1dbc68e85631859148e29187a48c8715bc33e84230d82190c02f4707a7f6254a36ecf5d0e81190e3a9806d11c624443be920b196631c467984e30ed61bbc0a58cec86ef0ddc5e644238ade01b465c8d1719e20e643ac9482877316c445843a59972345c8228c76871724243a982f50bba32f43018423046a3c9c286837b0daa32d44288045108e1e9c1ce84a286ef01b49fc8bda83bb1ba4363811303161e84098c1dd040102260368cb91a2e33c43218bd280bf0e2c343805f15d213846868a2f07720c843b180e106c631f42b9836d0ffe33dc1ce869b1a0602242e9881302860bd41ca8fef1f0e211442480fb109e1fcc762925b0302057202fc13107720e2c343876300da03841b185730af60e943a986dd072a0ddc53a836d011216cc3838dab00bd1c1e1ca806d13960d8c3b1836d073a33bc39d884509450dde1ca87530af615cc036837715ba2b7c40c8ae086ef0bd41ca875306420d8c2b987ff0af60384036870714d6242c4e592730b663d1c1ce837702d6485a383c763143a33bc67d836d028605ac1df817b1ef91b76343838b06c60ee42b9857b01c21d8c56089dd18ea31c41b6839d0dba02242d985e1117a211c45291e50e7e3fba36ecc710d3e31cc2f0850d20fd0e96343838b06c615ec2b980e102620ee43b1806d14422b8c6838c7719e20db41ca869b19fa02242d985e1136e22f43949110811314543b190dd0112255c1d285228d3705ac8a843b987161a1c07081310af6169c3318bff072a30ac1dc8c228cc727ac76882668b4f28841338c248a9b058c0b589431a0912aea4787a28757231c4698ab88747144c45b438b87160e8c1d58cb887731d4c0368f5487570eac2bd892f196e32fc27f84eb09650eae65f8cc10efe246446083ab21c632da1d5ccc10efe1aec036856f19661d6499285b1122e1efc48888df11921aec4fe867d0f2e1b2c3de82ff197a14a409b81350c0627bc25584dd19750e8e1c583ab07461b042bd875300da0e641dc8de11a190ee61cc806d07721aec1cc875300da238c9168867073a38248fc8f4717a21b54a488d0b273a06321d1c39907560e2c2a685a71a460e8c331869b048e467436e8c2a8747348c1cc83a28b4f1aec1cc875300da3fdc7aa8d0e8a9b0e6403685b10a9a348c2d38a548a9b0eac35d856f0b620e643a9806d1fee248c471890b19f222bc43388f711a638241e88bdb073a1e5c3658d210c061c1c12e8d1d09561532383c5b30b921fea26ec76b119a1d3a1d5c38b09ba24bc098857b1a0e2b8c2b98cf1073201b46f08db30f760d7c0ab83ab1849137626e83990e0d137668b839900da15bc678875902624c921c5c06d12721a1c2b9857b071632e465f8cb3196e1d4c35d89b70b6616d486e8f47196a1454044895709ba0e961c0864c87171a1c1d2838a91eb307c2da8c208d3f31c42da8c72874b1d4c2bd893900da0e9468686c11bc10e963a9857b12721aec1d245bb95c233bc9ef8c2287731aec3a983b913950e2e343857b071624cc6d9869e871723d41af838a874b01b449188e3128e230447b839d23f23d1c36a85b30e1617842dd438b874a24e403687070ea624341c58cbf1fee33021c5c7070ea6247469186bb07162bda48ec13107451c1e0368d171a2a32e4683877f1232246c38393b0874b23d449c806d074a32e465f940519810e962b78939074a243436087530ade1dbc48e49438a2a42fa48ec06d2762238c67c886707a20e743d285b30b9234142868490921b1d4c0368c7d1fee31fa1d2cd171a2a33c43ac83a51fbd) (ReplayFast.packedGroup 6 0x17c0f48515045e1b8c22081570cde297c1368cbb16aa3044a078bbd040607947c9426d80be0114337826c84d72f44684826b1a1509b602f80450ec609bc0f4822f04da0b5436086e302ae12d42d785150ea624e403681b90dca16a42038e810e9e0c446f085ba84db096c37486c703160f2c06982ab041b50a439141e9808a09bc16a812500be24e417b82f904da07a465a820d18210be62b9804483d324e417b875304da07a417c849715ee0b0448a42f98ec61ba40c5894121b90bde3a9806d18c22ffc5a18bab0d860794160879322f6208c1ce9155109631e2098c6e90d8e04c40c541e996c605ac0f442d5824a017c49c8045197231dc5e98b67058209bc68382d5184a0f5c43688c106be06e42f090430b661c5c86e42d585820e7c1e787c510d208ac11a88471a2651dc6f78d1084df15ec022426d9c9e2504425412980da342467d8c2319de342c247850d06a1049602f8045024a082c094422f8baa3d1c0d28956841b05ac117820d03d108062ed825a825321c449c8d7d02520804299938484031d4c49c806d0cde1b0410083af19690806360822f0ae605ac3a981e9041a0802117c565197508360b5875300da11342bb850d196508060368c2311ea1dec60f41e98ea601b45aa8b2f16c22da4286856282531d4c0368c6118e62d0c33786c118f220dc30088cb11ae18840f08129075a2ffa094c38520e248b2092c2011a26017c0f48d07008a1b3c3378c770ec635f47168cfd268205ac24781b9024a3fac67891b30251080602f80450d9e1ba486e85b30ec6062c1ce8cb9127231dc7168cfd02d6162a0f4c87100bd033e37486c704d9011602f8045041a033a0c3c5af0b5105ce300875f022716d42868e72819f05cc0f48bdb015a044c6878c7f0726345c022805f028a2bac0678c2d1a0a05ac8a8818719f2201c10088dd12a634820f4c1730226343c63f8d170ea628dc022805f00da082c36782e1045e341461686c103d2369c132826f19f21db416e851301a603ec495426f872a2062132cda70dd207f499691371e7507a6036875318fe341436081e91a3a0e540b5839d077e496c0bd885110a6215446588dd115e09920f4c26f03d1099651b8d0523c233e416e80eb0eda1b0417086cf04b228c451a83cd0e0618041328d21286e123c62a86972012163414f86db0b6e0b52132c2e10d9e1ba479d87a104ca1092089c17318fe345c51b804500be16c417b8d7d185a2f6c17a854d072615bc67c85b114fa348411a808906f6341442985c911ba044a113c48f0286080c7d3417380be01140b9820d876e08320b9c2270d82011402f8173045f0eec106c84b0d0507a66be82e10d9e08320b9c05f045e07a41ca817305f10806374876d0a2607f43d0935504010be63a8806d1846521c4db89110b66482c7278c26841b1dac3778e4f1096083479d83bd0a1617ac495422f808a27741338bff03d231d402f9163123223042f085b31c9e1a0a0f4c227045e07a217bce4313d60eec475422f80be01142d88d7d072a15bc0a28a7d045e0bdc186833319da0be467a433385ea16c46be814514fa0bdc2b792a706ee08d419982f515be0df467f884b073a3fbc968837486fb1de448888c91c822d8a1bbc56f0b6235f40a292a714fa34042e48e4f0ef22444464864116d50cce28a85c9217e0de40b1848906f64c046ec430d8b6230a461082f9846a14542e490bf06f2058c24485e91bb10bde2b792a7179e2f5c5cd85150b9242fc1bc816309121de4488884f11be496c8698c54845f35f40a292a7072a08bc17b82f919ea05ac4a98707091e142c2f442f985ea1d44036850d02d6083417c8603046a1b7217cc75100da3464300934685ef307c614823382d61434383422f8ea201b45e68bd7173605ac28691690c060ccc45541e9808a089c02f85b11afa2eac1cd856f18e21d640a28a7d15822ffc63d80ad03d231cc28a90bf02c61de44888803030d07a60a1875913b2276c036850d091e07a463c8e4f0b663d242c4422798ee089c1dc8d070d621e4402285a71c5a33f48b1816b1222246440188c10bce12bc0c3422798ee01144b185a68113123c286816b206a163a022c089008a2baa044c089008a2b42097c4d905390226044812f03c71b0402f86b11c5a3c9436286b717a6344c1be876d0fa504be022812f0cfa1d4402f806d03c62a8a097c05f0d9e38b43a8805f15be0e6441b8913025d083672785b3092107ae0b58e608113017c49c8751008a01b45688ae31582022455186c303c72554488812f8ea201b4916920b073a212c572408995a21d4403686cf1c5a2b7c360948709c624449058ae4808b017c022812f0112345c660875300da0bfc0f5876d0a2641942ff81e317b61b0c89c839d27c5078e1cc875300da1b3c7168d050fa61b040f18d2083d71d4c036820d19f2343c367837d1c5a348468281dd891e0492044c12f008a017c0448cb9196e160436081dd0ea201b44db93250b661d5c3ad880883bb144c17f90650bfe1e4433e8d7d0a664fb45044089808a017c1cc81dd073204bc3a8804500be01b4683822717a602243b681eb1a261ae4916893d136d02266788089064a1ac47168cfc844f0e6417f875100be01b43678e2d19fa0c94678876d0a2641940f585ff1a261adc0f1c48f0f2627a411583d2825f04bc6608d170ea6))) (q (ReplayFast.packedGroup 6 0x316058875b0ef2244446489130f0a1ddc1b28751018a1b7c223878515aa4c949b48f170e5103163bb8365016203240dc83330e4e1a1c33f8487090211c423d84550c6e38e482a9051209e01cc06283eb10fa21d420947278eee0d943ad8779122223249b481e123761ad4064891b10de1e143db8c6d26850cce058875b0ef22464460833319be438c66843338eee0d94058875b0ef21e1435a891111924da40f091bb06661c9c35a87850ea2238a393c1e123761d6c3bc89191182438c393433398da4ec2064c1b90d0e19fc243848108f611c431b8e3920aa413c82880c925e60312058c0b10eb61de4199891081631ddc1b280b10f761ebc780875b0ef2246446087850f7a1ae41cd93b08f7b2f04a128bbc8baf1e143a885d7163d1eee33b80b08f5f384c1f8c1f507e21cb67f685778aee0c5a2b2c41910c10b8e17a824c816302c417185650d471e1435b934285c702c43ad87770ef224441b2875105c60b6636782d88d2748548b38f4085c7190453140b181621d6c3bc891111924da43bb836503c246ec3ad877912220ebc3a88a6281631d6c3bb83650ef22444464936903c2508c18b91bb0602170402880b10d9e034c17186a30511197ea0e8ca08baf1ae44aa43338ea20cca201c9af041200d43a5800a87070e0c20144ef8722240a226c391089903de07b84ee82ff1cb40bf45878e8e161a1c1c76d0bad0dfe17e865e86c30dfc405434986921a4a112c383044902161b0808484371d7c10d43b383060eca3c5c1cf149d06363c2818c82ff1e2c0bf477d8d9626721b9c9c506e507fe70981fe8413384c10440238eba008a3bdd0b9291605523abc39b072a2eda394c3990e511d061cd8b988e7f0e545fe4729872a2afa393c39518cd1c661cc839b178d1c1e1cc839518d51bd63a287aa8dc71dc43a586e310c10e2e1bb849d01ca3c441c545878e9a161c85f452fa7724ec21bac76b06e9107600593b6882b107420a89af0b4e216c297883a8de31bf440946e78a5e1d3a372c56326490dd646683748dc7112433343418a1a0d02370c5150b921b8485f46dd8ed63d04710825d044a1e8a36dc3c528b60972361c6f10f491a7e28b82d48cfb0e541cd8b1c8c870e541cd8bb28c830e541cc8c688c730e541cd8bb8899f133c2688dce8c4b10ac3a746218ed64d32302c7590eb630da2fcc6b71ab917ae2e987a68bd34b1483c822925c117767968aed1fb9172e3c48785169d16ee99285898eae16222b2c3990ac916de1cd8395176916a61c081a51e220c622d3c41d082a21822c7c2ff23763a541c3458b85ea172a2c4c7590eb630ca1e7c3cf0511161e2e483810f4915de20c830105a915961cd8bc28a3f147c41045638f121e14656454d87360e6458f408985ea0222291c0170a1716c42c044f38f121e145db44e3937a012437c849a84df1dbc1e0919d252e09ba263c27728f112c65a0816b16b112be3c4878518d5125e1e386f51db1124658a86b9155910de1ce943c884b046c8ed442381c60344175440797222c9a1ebd26523ee14121e9c2d50a71030e94b80c2879f43f414543bb904218341ac43b98ede0f2449243af87320e541cd8ba8874b00c400f81f883c71e240f143a18a2615b21c5c95709aa0dda1c2c4750a710df679f816f03f10dde28a85af0d1e046c2d44375901a1d3a1abc3a10e9d0d46294874e86670e64531432789e613ec074402b803e00aa186d13d1c410be673c88b285ab04dc16a42f7823605f216ac135006509be1828389227a0d6a0f1c7851941075608c835682530c24a1f41258d6a18e202fc6050b79011602281250cc6011409280e100bd022611a808880bf09bc02f8125110e01143b183630ae60db43ff83bf07de0b549108129096a1104413883d063e170c13881d5014e05cc7238a8d02862d820b9ce47165d04a6137805f008a04941b182d521ae15ec443876306da0efc33785730ffe4d0417b875305f21e5c299853106320bcc0f18129061a05cc18f8071009a014c19341738ea62b9456f817315b90c9e85991c50bf21f92186c75300da31c463d8c730d3e123c3b086030a1a3fd2094c12918e9078e61181e317350be6388871d21ba0f9c8e285da85ef31dc6128cfd15c6341c34d8cf085ab143c1938a7c84df017c09280450d9e3c946be82e106c643cc29991cf238a17e418f80fb1e7607bc14586e9290109b693f825483c72ffc6108c1f185223d44a98ecd23f90496022812503c607a684e83c10f86529c71041e380be049402281e90af616bc6be867d0ec60bfc007844103c60c740dc80b7025a0754040c0ad010107a6022857303d20494022876300be0bfc3dd826f11de09b48ed927b0a522822136c6c7113d07a6022857303d109ae6c2915683d3011409287bb008a1d8c02f8125280219bc10c8d7d0fa64d040f185b102ae4f341ce81e90ea609ac65a8cbb16aa304465e940f0406123c7d3426b80da08be1cc922c83d31f0465c412580be01143b181e904d61454117812508820d7c17e8573134619bc09a815305e109ae022805f03d209bc16a8125127215cc33782f704d631846598cb519762d5465b8587177909ae24b875300da09b417c8de104d50be60368b6516c641745b042f78ec61ba43638e5b031643741e483c70fb509b63a9806d16862eac361939683d30b5409280450ec6) (q (ReplayFast.packedGroup 6 0x1c1c340836d0cbe4884060420f86c60e9c331876301c2259c5828abb159a0db43b08395077e16a41f7820f0cd62c2c3a986030c26061c36a879f03fe044c57d41878ec64374775915b09b21eac0c385da8c271d2c30986150e0b0b5418c420f873a1a0432f9221041d030606081431f5a3eec21887048183303462b80c117491c1e7e791a921b91c166548bf2841f2bcc55d8acd155a2c4417a82350c0e10c410790e70daa3f3c86e46df82862dda272c14318a501f684092470f4901ee31b8e191f5a3df47df8fc100f601fc272845b032601f47dd86571f451b4616281e503f5086e5b08c71183e086c679462195ca2acc546821b1581162e3598af1154a2ad456186070dae0e6c2c54507809649f418f44cf960e050c62644b3899e141c7e283e6859747c422b8e6e8437181c36b821a855b12cc0c282ca84cf07bc18b41d7855a1c020c2c5710afa35ec133835d18ba15e4310867f162e35ac6a080c908362fe41cd8185025a218c6ab90e311724dea0c2c14302ba1fbc3f687f510062284462818526f617840b181d71aad18862be835d18ba19b43b58b171ad635040a18d7b1ae63cac3a9862102ba04b43688caf05fe0edc0de86db0dba2824474827b1c591b466b586a38f121a8a310c7ef0fea1cec4628caf0c421782133c57d150615e4133877b162e350462e81431b3a366c6b58d7b0bd20e9c65786a3872a3d522efc79f068d15de3198576859712cc1658b171a42177c5c9807f06ba31746bd8a830d0e1a1430486a30ade16c46a081431e4a18c431789af0616055409b804b202e37a436880ad17f11a8e6908b171ad613b42f388bd117e1fc43df9143025a05fc8f3939317f1177e248814509222fe458b8c5d0d4615bc2d88d410ef61e5c0a185de8d472fe41cd91711a4235ec6b585e909da32bc3518db314d5177e343854b8c6218bc314831723760c7c1808255026e405c44744918cbe1a1a165c2cb14fe152c79f8f7b02de0bf429481350a6612443cb86310d01152e1b185731a7e15ec6b48b150ef6152c62d42cb8596198c2bd8d0b15ce0d8c2b98cf50ef630a42a5c14313ca47147e292091f7d0b2e331836305960e9e703865f17ed0b2e3c082cb0af60d8c2f48573074e299c6ae8b031892326c697836d05ea1cec1ce854a874f15ec1b185e909da13dc2ef83a7072a2b2a1d3c07f0b860f9c1d383371ce9170e8e285c31f8a39d22efc395169d13de27683630bd21a8c1f383e3057616a438788f711fe23042ef85b321ba255c3d993b909ed1ae627686a307ce0aec175870f021623dc6ee84f68d4713b48e286a31f8a3772165c57b06c617a43c085730ef619ac32f848b06da0e741f785e90eae122c1658d9b08de2c0c62481431a5d11be39284ed0d46376c1f3846f11211a8e8e28fc509da376c7da465f9fda14d40bf443785fe46eca26862d06a10b2e3ab84371892358c64d8b8729122114165443789da29ac4a28b4f194e10dc60545d789da29aa2c7cfc31f7e1c147d9454d80fe495a259c4b319d10ce619c8198896715f42bd8ce709fe32f466a84ed037212ca0ffc37912ae122478881ff0fed12be0b58ccc8923406c4668898888f0e6439f44378406372a1f6c16b037d0f567348ef30f4d0a7e5298c551bb20a7c9ad430ba8be206c210885a85b310dc7a041ff8816218a0bfc1ff1c2607d42018a2528be1084430415f8616090c0a6c38d236a0812064c1f50836100a058c0b101922cec60d877f123621bc0a692a31745053605880c918361ddc1b2814d18161e241c887af10ca313a0a6c0b101922cec60d877f123621bc3bb83650e720b3416c8c5a819302c43bb83650eb61de448d886f01922b5c54c814d15560b04a1e839d073e2b2c8dd86930b1e3d0471082a702ca28ea0a6c0b101922b5c0a6941d159505363bb83652376078405880c903ea2c240bf8ad70732053436f93b081931d6c3bc891b10de02c406483ed290a0e7c0af83d525462eda1f8c0571be50fb63ad87790162057c25780c912222f1c194c75107d9057e05880c90e321d6c3bc891110061ddc1b282ff237651348ed812d02c60612064c75b0ef2246c43780b10eee0d940af80c907aa0fc43d783290cbd0fc6a0e87b719590f56a0e8b4e86531ddc1b2815f07321b3c79281b91b6a21920a6c36505b103263bb836502be513409691bb03ea1a4c06284470eb61de448d886f12321fcc3bb81b9019205340b0903104420ca41ea415f81621ddc1b2815f095e1c1c506877710ca0fc466e415f81621d6c3bc89110eee0d948dd81f519ba07cc0f781e1289a0bfc50688c9026a0314673914d06ea338a062c6cf213102c60af80b1018a1d043c28b990d724ec2062c0c502bf0e6435b878527610316058877706ca1d443bf8911119203148dd873f14c503160f081f526d23062058c785016203143e0815f0e4e124452b415f8eb61de448987850ea22b642368aa0818b1a8c06286b30f0a295a062c6a3018a1f043ad877912321fcc48889130f0a1d442eb85790a9a11b45de856f00fe2efc0a1815e8a9b153453145d78d661d6c3bc89191182245c46c891312221e143a885d727861f1423687bc8f8b19b44aa8bc48d4702c43e08bc90d451f0e30491448f8303143bb83650eee1eba3ddcb0109da2b92393c6b314ad031606280b1088f1ddc199c5790d0d) (ReplayFast.packedGroup 6 0x102424484ff1c5a10a43bd87810a661d3c21b868b06fa387c8d1808702e601ec2758b6519de31d467d8bd109670b140b58a0086fb13fc2ee90b302e62ba45708add0cca2b7a118c4290c2219ac2bd83a501561bdc2ce410b80e2006436581f50d0e1a04308876508521bdc02f4071803201c417e86870d0a0dcc80c407185fa3dec3b485330a521d3c8d893150c160df200cc071063e14d400c40918e224ce200cc01900e216c43cb810b07ce17c404883170e8e08c2048c0711e7e006408583e70be2024433181b30af616e4342410b803216c43cb871d0215049e24f87e4821700642d8809100e23cfc18b810b0e8e198c09385fd0b9a161c24f836d077a0bac07e87e4821712cc2fd810a88b738bc34e83e086a3116c72840718122162c00c85b106a229c403843518b16006404885b10cae0c4c09a868d0cc60d44780804486a30d44294857b0b6229c423786830ca605ca346cf7b0a6a162c00c85b114e200642c580911ef60d840b783a51be63edc1c584a10fca0d4625983508cc7060c02143b384a2095406980e301ce0eca085c3e302160aac175458b803216c444084e086c34a6c947401986c20c7c29a836100320c7c2c085330cde19d46de870702e601122a5caaf17ca2e9c5dd8beb0d362f821b0c3610b01124638d8721275a14f41f34361803219bc0488675074a113c00c80910cea0d84022867500e205ca1b0c7210a96387a038c05b0a6a01c2060c3e106c20f9a048c0910b1603042bd849086c349441b08286818302442c580198b021ddc1e68019055902460488871018102460f780c105c21b3c8798091033e0da48e281b710560424145923b0e45030606081f50d0118be4308704818307cc0f7862f01823ae436790f301222034792819f0d9e0da48e281b710560424145872306c2193232bc9bb0a71195679285808c5f0b84060c1f5268a01141e680c10559098e7c98f9f04c63afa314cdef137a1a0a2ebcdf30bad116e862845b219118868ad864f127d0c3619f830c8bbb041ca2a45d78d521aac05282948b87080c2ee45ab8dee26f22c7d1e321060f922c5c65501220d8418b45858cd246a22a6c71b0a79152e08491c50a0114f68c392ca89ef124c2d544b38e3e380a237c05723621d3c2a0860d03f110ce3ab852e8853484c90a83e0874f194c14e436981a6038c0db43518bf60f9a01ccded1c9a12b47244001807200dc00042cb80b2016c18f42a986ba060c21942778b622202060c0190181099e54e8b770c8a2cfa10dc2d10895030606086850d0e16040e386090b621e5c318881b06221dac1b441c78b624d22060c581018216c43cb86850d0e18c431485fb062e0f9c1f1874d0e8e1ecc4e78346818316042d885070f2e1a14343916f0c5e18c40b9831723760c7c8ad864f0602095409b80c1016e24a20c3cb191a862fec62f8143111d05ce29e82cb26a239d2070c35d10b6282421940c1a26a44b434690ea8157039c0b940198af600642bd836301c2198c02280ab0ef6197c335839d077a086403d81730e02030410d417381aa47144d340c18cc602ac1ce80e106c60114335877b077a086403d86210a0e197c86e80c107ba42cc82c85330dae1e5c6138bd50286152a060c3e7238a46448d1858f1c5a050c318817280f7346c5748c2b19ee4a0c5b6407585fe008ea26861306a100661b180e10cc60e9c0608023096619ac05583bd077e16a41f7807b00ea1b540e38267030e28fc00c84f6830f1bf43b183630de209dc1f380fb030d071e0e3820f990609845d641c7872a1ae46958b710da22f72055c36328063d1c1f08107173d01ee1b180230cd612cc10785070182198c3bd83a701c20ef41df85a907de01d436a879f0156099c03d81c700330e5400c4267a9020d84133407b86c612cc331807b0286071c27b89be838f1bf41b1827707ce20ac0c3c28703de07cc406864d062613a404340aba44201ec0a180ab02cf301c1308b96815702ac2768ddb0bad02ae59a8c450da22e8203ad0dd030e3b443094023841e0d8c28380c10cc61dec1d3876301c2122c383868106da197c1de85a907de488401180750dae02ac39240759a5a16dc64284ed08de29aa011d22100ea1b5c01184310b0a2354738814311be01fc58d8237165501d603a8c090a9a2d3203ac07502862ce4623807f09da360453540759f763df47d68e191f4610a40b3807500fe071a107c3630a0e0304070820f0966011c2768e75010e14a409a85330a6a448422c912722b619243278657055247e41df8186841f03041b183a70cc61d8c070878509161c1c340836d0cbe0e741de858b041e170c055c70101aa471405545c39bbe170a107c6d7041e2c042db846e8e4b43748768ddf0b661e143928c81175a13b41cd91fe8e4b08d42eb8bdc8b0b3eec7be8fc308621c043cf9337102a13447e087351f7e16142768d468e331d2c20445c3a1ba44ac2d9843116021eec2db91fe841f1e1436a86d721ba2c043dd85b703ff16cc8ff40c186c6141c0608d3115e62dd403f8e3909ce170a060c3630a0e198c3b180e1041e030433587190286274c6288b3d181a0db4309807f077e16a41f781871c521b543cf816b03fe310238cc3630966198c3bd876301c238647df807f08b626247dd836d0c26193c32b83bf0b52061a060c3630cc61dec3b180e10916))))) (q (q (q (ReplayFast.packedGroup 6 0x2002144c95b051110a63a18428886f13a421b449586861b2444582b28923317c0a18d4288b31164828443d8ea641a2214c6c70b8a1a9a1c4c16526620e221a2cb1715ea2bf45678b0d04662aba16ec36d102616a42e984f68027185c018881305ba1be424a801285bb0d141b68813232e0b721b5c49906ed0b7637c849505b90d762c483ef0ef20d74488878d0f0e1e241b58c8e87df0d8c03743e78f0e1e2464a43a38f0e1e2464743638f0e1e24649435d8ef24c9448888c90c8645342db42dd8c2e1aba147d3dd1f5e2c3a109c4450c2243d20b7c6bd0d821b145f740c19a862c6462f8cb11ada1a6c6ac405d8b7618e43ab89910b6d007602e801901820d741b1804d28e2024c025921101a60c7400e82130e9605bc14786cd0c690a3e34186ef087a393a0b7c0c100ba013402582a900f205ba143c287051e1b2ca6f416f86c61a1a060c50700b901ee36580c080bb01ec02e409188b64c9202ec0190ae60244342801900ba024417e83a280bb00642b9805c80df18e4992405d81221a1402e806f1c5e024416e8319063e0064343817f03ee4afc371816f2696041c1f142dd80de006404882dd06260e8e3e1868685bb01743438317026e00643b88e2f0cbe4afc1b6816f90c20c0c3d8857680df017403791c507cd01be048805d00de0c7c0b781f50d0d05be331868500ba0c64181831f00321a1c0fb882107c210a42bb925507cd01be02e806f02de0c4c180809100ba006416a86850e961d1c28984490a6a1a1c28e834307c2127c2ef838112ad05be09a813700ba006418b816f03ea14ac037c0cd01ae01ba0b7c05d062e04d400c85130cc61db42374091803215cc04882e1028a05ba15cc2cb057105be04882e500320b8433182dc812301741f083e7033e00640db80cd0a26024479f8f7b02de0bf43ba8da3236204d429986130b220a5430d8d7d0749024602e8019012214c429a8a711afa4fac18f409180ba0f841f7801900ba0f841d185a907ce067c1b48e1b0eda12440db80cd238a4974415809123121f92048c5130ada1e7c39186cd0122184c3414491a60e360a1d1c05d0bd10df62aa909506f10be6814802f094105e695c87a480bb0aa400c82f9061e05e402e42f980ba0be4154807885f300641b182a900ba0c443e1837c80bb01741ec83630d06212c343428b826e0e8a0bcc62d20ca4e6c28f405d803215bc02e40ff8cfa4ec202ec05d01fe471492e830f0032144c0bc862d20c905e600c8513062a0c3c1b186830d0e1dc40bc93eb083a14e20bcc7950c9a1c8a07fc05d01fe18b41879305003103fe00c83630d061dc402e830f055203fc8e382f881ff0064289805d06c61a1c34180ff062a0c3c43185390f2a451432686490e464eb4145801b00a605e411d804485171a1c28985390f2a1a0c32687230ee246c41f281f91bc60a2c1db9444847729bc71284591dce08ea07fc05d061e006428980ff0c164192185cf6b1ec23d7a11dcf3708b23ce207fc05d00320c3c07083630d050386308914480bb017403dc56f00310176154836306ba0064285831d0e9a1d1c3a5830100f201748e2825f00f61a1c07f853101c21e5a07fc5390f2a13f4391405d8a160aa402e807980f20c2a02ec36300ba1a1c00c850b06c60d7418e830100f614c43cb874b0e8e038604887110aaa1e8202ec3630a160c743a685390f2a0d741f2830325120c0403d874b0e8e006434180e100ba1a1c07f87230c9e153207fc49101fe08ea070c31d06064a2415480e10aef1d1c37184490a9b1e7c1d0452b87461a0a291cd7d0d0d142e1b18137135e00642898311055222dc1bec6850d0629c429b837c886f348c2758d0e867f13646e741c7867e04aa03dc58f06d2084a00cc01905520d8c0e3831500f607c431981f70a4501ee00c81c7061e01ec1548363086e142c6be81c727d210da285c05b0d0614ac8e3883a886f00640e3831506c61a0c03d84370a721d142c087970e22212c98c92410f55116e3ab93dd0c8510de00c83630a150df622d837c838f10dc00c807b06c6160429a8527038e0c743a3874b258e153498c88408a9b1c4434183471095124638a93ad0cce15342c7443780f610dc0188019003a03841b1830108b612443414567953a1b7c59f445b8d9a183c31a443780320d8c2c0801906c60aa403d837d0d0626bc21b437d8d9a18d43a5860d08b501ee00c807b00320d8c1be801d0d0a00c40708301092314a4526441995d213ac570437d80320df415483630d0e1084319841905aa038221bc5b1086e206a22dc2d506390df61be89af00320aa41b186870d0a4d943ca830b086f04dc188837486fb006403dc3630d0e09dc2c040198a0e0062038c4e709d22c1200cc01900e20c7c03d82318a6629f203dc07100320c7c03d8687138a15dc1a1407b863e04dc18b83010e961d1c3a691bb1e7e116c2bd85350a660d0c98a87970d02198c317807b22b6193c357824f26aa0da4a01407b8e961d34204869920c501c603880190d8e3c942c0801900e21b1c79284910cea01ec1d286c71c5a29f43c085250a66513418c874b0ace0acca048f91093501ee3748f3a80e301c400c807b0c661a1c34082310a624c5203dc01900f61a1c36486548217459c16b89bc80f70064038810b04621a04305866303e207dc31783730d921e5c2d880ab08a2) (q (ReplayFast.packedGroup 6 0x4f0c607456b8ace2e545c58b29015a362c7aa404f8b1215ac31c85b70eae19f43bc86d7122e093446c87bf2786013c2758ba08ad71b8c9d885638f121e1427985630ad6326a37cc14304c7080c13146e38b964ec2362c6a706c9022616180888d4f15e400e408981122ca2167c5e10b660b3c1e8444d989a359c2268c9e8b9b1b34716448597d631342428d6689d30ebc12780b127721eb437884e90b861d4c8728088849f1b1c37485950e8618fc35385cd265a13547d085db0062038c127408997022e4c5bb8b3f01122d4a34dccaf1aae0c646bb45d79956303c64a8caf0406123c05690bb11a23bea2e1cb29174e2fd45dd831917c9121610180ad1ded0c660b5844c800f001c18c43738392175a126c2c50909001e1268373000d14868c79199077a1062271cb19153a2c4c55e8b07093f1b5c3038338821b04341f2441986d20f921b9c365003a11ec431424d8142027c06680d7091606d41b28f32847b35ac1b98b1684670e940f0823d02dd012636286bd17f5001e18c8365003a0c740f085790092001c33b816f82de0b0c2a583450df608cc1ae8373049a231c9b4424d908610646218d55192a34a417a875f0499106646988a112a6303c9bd8c8a86e732bc6a08c5d0d36355a119cd33193e352c1198d6a82df435c9dc858908b616ea095cd2b1aba35141b98c96800f012418c836517ee0c740f0800702de4ee400e82c3030a1bec072c6030879001e18c8365009210645fb801d0af20c740f0801701ca01bc2a580c1030a1c1c003812b058a0d7220cd081248e1b8a095c1f103ee2034095841881cb05ec8d980e301ca0efc4934419883607c40fb880d1042164424384710812127c96a91c508310d765c08b77167e1a6c5a940079716359c64f82c5000d01be9dc858906ba01ba1b9c16b0a1a45a21aec589277216ec21985b70dae1c22024c31d06320d9400e85790a42012437c85948093012433f416f82de0d72024c31d06320d94964801d0af2148471d86c906e6182c2718049137a1d3c01791230daa1e643aa815502fa1ce406084b305422e2c62685c31acd12ce060854b0bba12cc150c2a121c512ce5c58d33193e12cc6a5473f8d7a1b145ef8be322b22fa239cc73907df0fbc384c779122e1efc24287090e7e0b14275874190ba2ec239fc67d0b761e1c3c48b468e731af43628bdf17c60c945f445218abe463a00bc1f103ee005c20d8580847b165411e87430a411cd66e883928e4f0b347ef43c5878a4bc21d4c48f20a506c665781b10752355a392c399072a31ba20aca7510c610542c045a98b52325a35acf2b0d6a3d4238fc4cf1a65188e17f8e21040a0394a2d89268ba734f46aa84271acd0dbe65887d118be0dbc6ac45778aee2f2a2d6c68d0c46126a278c4f10e010fa6998811907d116966558d3d1aaa31640448bf489371ba424d818a817317242d680b90b4a1d142e945c7a1ae0ebc6b98ca51aa6142c0b5848f0b8d142e2858d728df735cc6528c531aa62fc40448d3889d332946298d5317e202b427446ad8d5a1a9c37d918e8dbf0e2c47e83768bc706e436f451f8aca1b0434c85e30a3d174e2d685c90ba51b463b7835529461e92361ca8313ea26b47698a5a8bc715941d786d10bc5174e361893487270e4c91685d30fa10bb606680d905da002238cc32b04b51c1e58c8b1315ea2bf45838b170a1a16d43e4426989ca09a2382d2c710c515a61c3885f0ad11bf60dc8bcb183a3324056914a8aef15dc5d340818372020237cc7430c7d1bc62a68bcb183a33246378ccf011233a2361c5f10d851b8e0ab87a701c623c236fc081155d178e2f18b188c3706e42a6861a89cb139469c46d18ea6174a35ccd7b18be350c5fd8d59011232c2357ce130b211aae6748cc919b2077466746a59aa634e46b981dd1ac11a663c48785195d147e28f8cea8283479c5fc8141228e2faa28fcce10a3e3392346d17324421e8a345cd53194a1d9c6294665879612aa331cacf16322abc55e8adb1fe62c5a004c0d901b6284c4d68a83150e1c04004465f90c6195e23d85808acb159467045e38bc632c230dc0811795183e27587de8bfb35846a98d39161a454462945e999622c6467585e398be13bc6a145dfa32e3a2c3d145d38f2648b44378e0917760e7c5d341a797962eec5d383a917c906960bd81a5034e1e922e6d19705620f2c01887b88387506401940518efa01440e1449ba6661e8220ccf311c6e056c7c243238d82357a038c071083100ee01d83228853108498242b38e9a1d1c15983f90b0e126c9e480e504b508f636386e9047a1654391874328a618fa11ec595047a10a2206cfa109361e9c072840c86d70dac16a45c58dee1dac035829b0f4516e661e842718610d8e3c4878706c62ebc7048c648b530e7c622459d8bc2325a27cc5af0ae2178a05ccf1101724a7c27c41318dd21db435281308b2b1ba4098c1310f41163e17a860126ed037606e83868b172bfc5778e6115f115de5dd8aaf09de2f822b2cb0d18a632942778d388a9b0e6c1cc8bca8a73239c102852b81c609448da451f99d216545e544fd9c120b1c40e430b8b4e206a010c30b0042056c134449189222c621c9c39309f9108621085648a3b059419589568a17329411a8bf088b338e422c904e87270e4c1cb8c6e89fb2eec1c88bca89ef1d3438c44e982d6) (ReplayFast.packedGroup 6 0xef41df83271e7501be1d187510efe244448788a9114201740378079084e34dc35e948880f3353409c8d5080df323c641937b158d01766ad8c970272357a027c5890c82013c02e807900de0bd47ad8c6880f301e4622406f8c821de448788430662080c7ad8cda80bb162402e806f00f330f41928c3080df1de4487884300de01e4662839f190501e648c88c1122222a42da91e10b3a0e7c257406f9a9a323ca3b8ccc80bb16a4668404f96f62d2c5b981eb1705010e06481f500320d9402783168027004c61c875d18b1004e3af87611a79001e003830100ba03fc12a8013011201bc021801d0e9a1d1c52f8303088216bc71685a702aa206c34786d306224bfc1c5849306da0b741df82e5107a04047238b290ace029a02ec08900f20174009816e8113001c3a6874714be004c037808901fe010c00e83030e8e1d3422085af1c5a169c40d868f0da60c441c5849306da204c1df82e5107a11f472386e281ff01bc021801d0026001c055c3010e8e11042d7836b06150226003805d0026435c2c480790e8e03fc3bc8911121e246446f884311820f6422d82e3086644a421186030bce16cc3d086d50d2101e6353806f800e1d1c037805d00f2022425a80b106061d342d7868f1d020c44124408980f201bc00984e880f3017405880130a3d01be00980070b0e017405882630de202242e181a7058207940fd81c480bb001c009850f0cfd012602d90a4802701bc0e5801300ba4b24003830f062602ac3a3804306da0d24181801d0602105c33b869905862fdc431823d009215aa037c0ab000e0074021867706060c0420b805d0626004c0e58bf710c601ba009c05d2592001c187831301561d1c021836d0f160e041a483031042007433b874b0d921ab400989bd0912448c24c86d50f3e01e408684b31e6504362c483ef1c7e1cfa03cd2c903663cca02ec1cb000e0c0c055801d0602010c20b874b0c6a1ac408682550cee1d3403c90b906224bfc16a8471066e1024244805d0d320b0c2b5801d030a061c2d284e280bb1624093856300b9072e35380ab800e02ac11982b30162072c36683030e8e38b433b86c321aa208421084f70b0a3f3c3d042b3800e1d2c364823306061ab44e28821093205f405592c906260c3c0dc8f32846702ac003810d01621d2c0e586cd0c6a108453a86c283971d3411985af28da10844318311039508ce05880890092069a086c30306021d2c3a3874d0a1e0d0c24a841f0d0902ae00383030b0e02ac189810d01621b0c41080b98b62517a055c0070b0e1d2c05580b101021b0c36684210c6902ae3a586c905660d0a040c5790d09013e4e284210685001e0278081062e00740038057015619dc1d280b90a4207e40e9863f071608ca024c0490671049e33e85cb264902ae33f80810172013c05583d7000e0c5c290813506c2015c021801d03e2164420d880d08de0b1c09386311c590b1e36489bd0f360f842ee83e2810302e4027800701020922127c1b90ace3e1a124c57703724bfc0568ee28103001c02780b90102093c2e68a750b5e04dc09a83af0162162437486c70bea0dac14a863f0b020dcc2d985d504920c9c39182bb066a0b1c99287891b8a2d0463481e517510b1e2c482c6866b0b1c3608cd1096e3312163c3af1fbd093e33f81cb85d2072c058869922e217a42bb812d25fe186c1c982c71ba1072e53a836b03e20d0c20d8684834f02c462e869b19d102060e580b9000e0ebc09692ff049e02c40d391e70101072e33f80070a66013c09692ff1cfa0aa205cc0b9036315e434140b98d4e013c003812d25fe043405c86cd0d2a02c43788089034e43540d882c1039638f4a2b8335046a175a19ac0ad1dfd02e697f812d055215e405c42a985d202c41d786f10d7202240d382cd039702b4781410d8d923c92027c007009e1b141b282190df6072c383810d21ae4bfc18a90b9025a0ddc1c586df091200c43aa825505520f6c2858ba717ea2eec5f08aaf05ea080c0a1833502ba1fcc424450b83ca13cc301850b046a1a5c47088cb26d1142e6558c0f159e1be464544f39a82317458b80ad02863af21edcd6f1a72314c586850b0406050c7cf42a98ace2e4c5948b53014e02b411a83df1dbd04361b282a9003a072c383858921ae4bfc1bb8e2d0716122424987791222243c48c88df10862304371864308b613cc17193250eae315436a83db09021c74243810c87b70f6c9f785e085c72aa45f38bdd17420b8c5d8445b83ca116c8034643a1ae190c0f1c1e327611b8e86b867d0dc51c1e3638e2c86bb17f46a9816b194908c61ae8a9c8397072c118816f8a96098c04481e502dd03fe86b80fe83970d9410c801d062a14cc3cb8a7d0d62072c07f44238bc21d020e5c71d090e1c440e5841987b647148d187a687b34ee432193b081ff4ee407f435d86ba2e2a15ad2d507b2075c21193a0843338f410c82b508311bee027867e8b6f422483b82211c91071665581c518dd098e16186fa809f001c18a8365003a1b1485c867708364bfc1a18bf7009e0b0c0c2869909c615ac19c838b00623e7410b82550b4a35e462f8bfb0922098a2d2c5a5093f2e9c5fa849f17d516962db8cab1a7a31646b38235028613ac7d8433985861ae42d286070dae16dc5d3833917d5169616185a48b6f0b1436b870b11ee23e446f88d7046e))) (q (ReplayFast.packedGroup 6 0x356411a816b05823ffa00fc007003e0174338801c80bb024400f8007109619a472781ad0ed60a6c1e580e7055601742ed844106ca491c1278e470cbe19c4025405d803e001c3b58e4f0b9206942d8884b035a0f2c15580e701a60a6c53686690dde02441b2807d0af21eac049805d1c8e0e940e491b10a824f84019405d96a62e042b3816b1ef9007e048805d0d320b0c0039171003e02541e6801d0cda049c1ae82310a960ab430181e50879025600f805d01220ba41b281b90bd215dc3318095058a410a04acb3f16a62ddc2778b5e80d313fc21b8dd4803f1a9c19980070ed61b84168805d0c1201a46e7939f0b9e0a6c33683cb0cce034c225829d003e02e4057812d06220aa2034c6d501220174003876b0d1a1b840d2806905d20d9405591710d320b0c04a8bcb059a1cd2055c2c30d710256162870b1ba24ad2034c2e916522e4c5a987cb170208d40b58ffe80bb001c3b5806900b9024600380ab01620074338800701fe02ac058801d0cda1dac0898127012a1b543d085b30122142461740918ef22464460813917da4ee404881e50845025609c8bed0276052c42e87590c0a2e7461a8095046a06320a5cc0d02ce302a09dc75b02722fb43bc890f1142258c3ad93b917da4c9404884330c7207941078a9f0e824dec5d7413997da0f62093c6d31c59044e00380ff015602c400e866d17da1d443b5867d0b96044c36a87a10b664d0c4db8b348227001c05580b1003a19b45f6867d0b96044c0938b1b1676098459e4127800e02ac058801d0cda2fb433e85cb2685044e9fc8b728157001c07f876b00bb184437b8ee100ba044c00e87a10f460efc05585db088a135421a8eea815702ac13f4113800e1dac08985ad1bdd044e00386f70ed618442e2866700ba11c434340ff80d2022635380b080d31dac37b806b273e173c02e86a7079601a433882b10c5101a603585cf0ed61bdc0a5939f0c2217141e586870cce0ac4221821280bb1b2449f843f0cda456a021c16f1891004e8b190f72785001e0218007003203fc0448d7d0d9e3c942d7801309160b8403c835d0daa1b0402e8069022630e462c8c5d188643e41c7411380d208f409d8125115a174a034ccab181e04ec657405d9716049c5a94013800e02246be85af0d9e3c9407f801300861a6400c872500ba04e40d386b7021a1d4c034860305e605540898c392126310a0aaccab181e322c64a850d131d04360868ca482732d4c0938b8c8257085c71d859281ff001c00c80430162162424586a704320224367820b05c250dc07f80790daa04e40aa812a82df30fc1928c348277180c39e87fc825716243a88779122222a409594890d6e34d42138d4e827303240538139180a30041928c02827304e48b18917121e04944508c91190e4dec56540798d9e007479d807909f6369c8c187a68273323464d8ac51932089c64040ffa102055c0ce8da6814f029c5a440c9992e320c1928c8e8113001c33f80199c2605fc06481f500320d94396407980f20072037c39f08d1013e20b86848087001c3658043009e00742458e2d0111013e07f8301000e1b2c0278a7506d61c12027c0ff0e8e0bcc00380430d963c9402783e700261c9402e806f021a1d4c0898c391886316428684270c0247ba089c0130466004c089412780262cfc1248b80821b354c5c68d6f18a60c64670406f8e4a004c1f38cab16a6303c64a8c6f19163294101850d069a1e3c1ce818b196101760e58c9e809f001c3658f25009e0174086806f024e04e2037c06f02dd043609c8127014d01762c4805d021a111c09d405d8b12017459a40ff800e1b2c71680fe838b002c18b81ef0c5d03fe00380430d963c9407f835d00d200742458089811219fa034c75307ce07140e582551872310c60e850d0b6a05ac360806884ab004c39281cb0466044e3a9816b0e5e33940898cc884931d4c5c78b7702271804089423385ea35546678b8104060e7c1a641cb99b2352c5c5816b089907166558b53181e080c1b281b9062e38ec81840ff800e010c3658f250ea2162402780ff003a122c3cb8089038a061c0fd81cb102d07ee6018c0d180213ac8ef4187987630140c38c4a838b16243a88f25038a1de448889191182072c0f5c1eb208e438c64441eba1c6324a0e5c6c1291107162c481b30b12002c3bc89111192213c0e282f50f0e0e540b5940506f60c8c6b2822b1f5e078414441c59ef20784299831c836732346a483950f123d8a0c3c787072a501207fc5890d963c9407f8447027604e622385890ef2244448c891b1152230443781870f0e16ec35d81391826109c5fe41398272109c1678c36830f111c60a8c03059e1cec620416f8b122ccc59885b5106904ee61d8787027503fe2c480ff024f049c2c481558d822172093c589021a1de448d886f123223040938155208e318a0aac5890ef2246c4378919118204e63c38399059e50141928c88824f31941cc82cf0e4e324a086c5890ea21de4488890f109e210c086812707da334c66186010681049e66594771a8d04363a88c8d18ce1e1c1cc86c111c503fe02e806f014f2d1c1928b4480df01bca0e84b11cc22d5a037d41d16b101763a88b7916922dc45c2920b0f0e14342c7404f8b12001c02186cb1e4a0e8c027801d0916022402e8779122222a403785b9180d022613286e900f3) (q (ReplayFast.packedGroup 6 0x3fc33f40b1800e02541e280b701be07240ac92c9074a1a4c08980b10f5a153417f800f08820d946f9876b289a0e1c09683c30f3a38b41bc86d325d6513c4968569049e178c81886fd229e0322028c0511411044e09d86c7000e025405b80df0d260bfc28a81130cfd02de00382ff0306025406f81f5024e476c0ba8821201a02c48f3813902761b3405b413b9c5a025205bc1f505d207dc05b85af28be04b418a861b0372093c3f190428273037c04a86310d29049e151809480bf2e545af8b8b0f96183a027c3430216077c02f804e8227184437b91bd1dd5017e30586c90ed61bdc336805e821b2c9c0cc8b2281cb1afc12640af96fe2dd47308b88812b001c0728095015e057c07fc2ff0306002c09a837481cb1b6400340b987564da204ac0af000e0bfc05c814d012a0fc406fd3d3000d02560038669012a4f4a05cc0af0ed6001c50480df0cd2212c72786ef280202e416491d881bf001c04a80b9039e37cc06f80e50d0d037e17f80df11cd03963b586f708e205c204ac0070ed60bfc30481f10e9e0394336809481cb239c295916481bf14ac47740c997ea080c5d340c18d9a1c8c31683b481730bfc1c691b511dd02be0038365289a02bc062800705fe0d948dd944d029a015c6f986cd0cee1952057c00706ca46ec05781f50cfd02be003836523760bfca26814d039e015c6f985390d924262053d1b11ec902262718b1680ef2fec24f8bf880d31adc534401f8d8e4ac2003c01f000e15bc03b80690ba2393c27c407781ae036472d8887047202c41b283cb142627d415f89d680d3007c003876d0a2615bc0348e4f10961bbc2ec869d006a0d941e5857101a60aac03b820c80f71c949168c6e80ef144c3ca8613228a417c18082b908920f4a034c007006a001c2b781b906ca144c3b68a5f003e069403480b127720be439280770112043436080a700f602ae93f8256814f32541d48cae81133fb4315842880ef02c439293b906ca06942d691e700ee01ee0dc8fe3207a36cc0b58371245a333a03bc0b118de2eec5a982c10bad01a63b68595093601ec0fe401f803e001c01ac5710039007e00f8089000e00d405c8cea806b007c6368089000e01a401a80b10d321ad43e8872b1ae901a600f8c6d0112001c03480b118be32c4397816302d6386c6ac40698c1202ba00fc0070112007c01a80c10e4a01a46748ce10e6610440554069800e0224060801f0ade00d43b680690ba20df42d7842d074101a639280690ea61a2a034c7250d321af40538069059a238c47b870f0ae210da034c6bd167e2e341cf872a806b184437b85c508c1007e00f80c1006a284c06480890c12001c214820716be01a41628bca806b01dc06080c901121824003801f01be07d401a8e130851037e166806985d251d434c87250cda01a203bc0c1131a02243048007003e01dc0fa8429006903260448609000e02be3b686f70b8a24fc05786668183022400380b98eda02c430886f70b8a199c230893f015f112437b8fc8815715c4660407785d22ca459f8b530f962d7c35f839f00ee36bc0dd8dd28113001c037c5710d09007e2b78007800e007c0378e4f10961bbc0d6807b0796221c03c407b8d9e034c16d82b1079d01be03780b90112007c0038019015614542d786b5015e0e64392801d00f60784156851d01820e5464f8cb1120e4da2057c089003e006400380ab0d6a1a6403785af0a2a02e405783cd003a01ec0f082ad0a3a0394060cca51ac235d458684eb09ca29ac6cf8d9b062a0e12057c089003e006400380ab0d6a1a640608753015e33ac3e8922c815f001c3b5801f011202e403780ab00321a6435a80a701821d4c53a85af0a2a02bc9d9873303c2102c4d788630d1e04dc24483650b02233476b83170daa218422183470f45030600c8564814f2d4c6588ca509b631ba037c0b90112007c00380ab00de0e6415683951916327c0ee8c9480df0224003801f0156006435a80b90ed6029c1ae806f079a0ab43a980c10192123c1f3816b0ea6242c76b91f30daa4d4c2c640c98d46352a037c01906ba1d4c35a83e70f26242c42b91f300de0dba057c0c919d101be3a980af019201bc0b59169037e203a037cb8100de310a064cb9300de3172053c089000e007c05580190d6a0f9c12c8b53191632bc4f88c95014e3292057c0af183902e600f8019066502be17a8753199233a466787610c0605ac286935c814f1434247875312164ecc399915311a6079c2078169053d025637b809502163f42044c01f000e006404480ab0162029c03d80ab03c2381c04480af017218141ca8ca327ba32b205cc1e1015602e41ca80c90c3e302c3ea8c00819330bc9ee8c9a81730e5464b861f180d02be05786050dc902be80581e280f738b453a85150ed6105436f838b062201ec16f82dc814f02ac70380890a5e029c30287791232230406483951939029e29780a70ed602bc07f91630172245c48c87bf1182037c1ca8c8081ff061c1ca81fa81731d643bc8919118202e4064c39503d502e63ac8779121e228442189170f7e011c0d981430a1a15242d98dcf04ba1b541ce870b09460cbc64d821d27b902be1ca80c8814f0e5405340ab8ed6184436586f70d52459c055805e81133c943658088815711c433340958c421a1a048c3af27621684437836280bb2fec6588d7b19d6) (ReplayFast.packedGroup 6 0x1c3b781e11ef6010c17e874f0bfe003c33f8497012a47a403b80af073a01a2057c76f02f20d6a034d3b9015e01a421e86a4815f4ee49d887310d8217e466683251989025630b86e9081a4d82044c00700f2218c3b7801503c201242c0804305fa1d3c2ff8f7b0112184433893b921ae0ebc048843d0b8d0226003876f074a0bf400980a680f3012432b40778f221c949f286408093010c003876f05fa53741fd8049002901ce76c804f8cc2509a021c00705fa1dbc3a7862d063900d6361899f2761003e003800f234a0f043b7803508561e9201ac00705fa003c1e0876f240a0c341ad826f0cc21e8a007c00705fa0c740e7876f04ae001c17e800f063a073c0f980a3101a003c00382fd063a1dbc3a7824107ea1a8413d8273144a00d201cc7a3034a071a01ac67f105e1a0a007c0070ede0bf4007826f0782469489e835b1022006630886250f51003e74480070ede0bf40078749002a073c8c7919701c623ca00ac0071ef6508a009c0070ede165433f400f8ede1d3c93f85de800f003c3b6800705fe004c28d85d1251a00541c6817505fe060c1b28165237651342b68d850a810056003800f0eda004c2e8928d0a36006412182ff03060d94a2683890ada361416a4013800e0bfc00981bd0029004e01a8019018a001c01a80190486004c1b291bb03ea032201ac007289a003c01a8364806315847754019801e1db400382ff030600640de838d06ca46eca26814d023614542374019801e1db400382ff00320d948eb83b7269e0894200401985fe060c8dd944d00ae073c08f8df30e9e11bc3058424802b053436c400f800e060c04a800f002a07d417f940704f609cc83c83b707ca4c0c00c822900f2223437984c70a7a475c00e86710b321b5418a879704f20784123900d02c608ac10588e90eaa14c401885fd004202e458b40318ef2245c46c80210b16049454c804308e62c3a00cc2ff280e08fc12382291e4a38b48e2841911d21dac3804015801e001c04a83b7141200546d392510c75005604a8007001e282417f940704860064064401385fe501c11f8247076e475c10286db0c45003e003809505fe475ca038013039e003c02b83151be64b141d986c91c5a066a007c015000e0bfc04a940700260edc95b8039019e0d2c06892d524ca474c96481cf23ae40340b1801d001e1b2420d8e2d0bb600c46b8802116322bf457a8b0711b611fa007c1f9001e23ba018c007012a0edc17f94070026005495b8039019e1b742c4834b01a24b5493292c923ae40340b1801d0d92106c71685db274235c436a803080731a9c04a4015800e02541db83e5000e02540098015238a08a417f91d7280e060c01c85db0b2e003c00b8df28073001c04a8013260600541db82ff280e073c1b48251019e08a40db81092592475c8068163251a1e9c6b880dd0eaa1b541bc87970a6200c40108b1905422c1a018c77f1222245c48c89130f7e23040188039009e01cc0728aa9208e2a92039cb05208e2bca027c04f00e6411c2f384eb17bd01ce5d0864517b9013e3c38328807300e457d80e5154d00e601c81991a4e191462040399876191469240318ea202bc08680310f0e11b2018c19916f100561db82ff0bee17c43cb80dd07a9004e003809500260edc504818300720f142d78015104e0cb42f54015800e282429a80950026005401c84c9076e0bfc00e8579019e1c0c97f812d0dba475c8068163280e459c11583e5238a0da423e87e7021209440758e6b006249fc1bc91cd0eaa16cc3cc807304ce01dc04481e50b6e13cc9b488c7119e234c3f988c11bb2013c58384a50bc9013e027828d1dd902261348b0c80ef2e9c5f08645155d01ce70e90d70ef2244448c88c910061fcc05b807700e63e5c843908b2122423483982a5032a18f44e4407381fe01cc0f28835155101de06f85b7009e0a3c039c83515fd013e0b0822120f6129483e4039876e0bfc8eb82050336516c1f287a70a660cb200ac6770039004e00382ff012a00745048579076e1b74a03804f00261b4c716855f0c45004e0278007141204dc17f8095003a15e497f91d7023604b48dd83b70dba40340b1940722ce060c2c8841b0c6a1e5400a92d507be0a9c93282b509560bac2d187551cd616cc009808904ce01dc01c87ef117605742488e6d0e3d00e640180b080271dfc488891910061fcc05b8013204e40b4252902a8027004c0b0821f206640dc2529038802b001c0c182ff012a475c504811b026e164400e841b0c6a1e5430e804f17ee15e497f812d076e1b748068163280e459c115845506ce0f948e28369033611f43f381090e02094425585a31cd607043aa84710b66387400a81850112099c0898039214616dc039870d07d6104c439887b087610e409388e111ca1fc4460815d099e39b424841278c0e019434b84910459044e06f80ff0fea23142f08484802b1dfc488891910061fcc05b801302ba0584039870d01fe428c2db83eb082621dc439887910f610ec21c853f028604f417d8015106a3f4c53240ff81be03fa009c83516062c045828013156d03fe0b0821f216e42ec25290bc81bf08741118e571ca6129472c40b7906a02da027c007141204dc17f809523ae046c1db86dd03060a54027867e816f2c8c058c39b0311025605880950b5e35f406f81ef016e001c1b2944d0193)))) (q (q (ReplayFast.packedGroup 6 0x28606882ee813f0a04174409585ae47e414d90dc8123039c96b408984161102042cb3502862dc2040ceef1f8901ee06883fc80f3144484791f880ef00749574073965a050c5ab406f9f9e46a43d040318e8a00c2007d20500ae07c4007835880d707d42f640438ed20bf4902804303e217b2034c2fd0ed2481409a804f0bd9017e27890dc80bb50eca1391f8801f1d243068775060e003c01940538d7e4ad49c8402d8ed200b406183088053101c35f86b3164900863b98020804f15ec53a857300520bf406d80d901ae009c3b4943f0bb64df486e404fa87e23ec934835501c6054a024ca9b15121e243894043808650ec0ea943e80870d541a980bf008100d618283b1010a436a018c7490e9a04a2010d0ef023250fa00cc6cb080a16f200bc1e9000d00563b98646801f053c178400b8eee001a004c1970aad001e00580070306469400482fd002a046c145919d234a0f043b782fd252e003c1ad4015800e002c0c180091412467417e876f234a0f0400a835b252e00640e782af04a207cc9ec8021112d00568d2800f9f9a174484e400b8062005c06280070012003c00a8017006a4c3c00540218cb63b6200bc015000e0bf4004800f240a0cf43b787a30f4a153c33040158012001c17e800f0016005c7278015062a156487740158016010c0fa8009001e005c3778671008a01347278d7d2366001c00a85d109824f1c0f981ef05fa4f643b78021013e06e420e86490475005e004800b008607d400b404380160024003800f0ede051401887f9278e393c37785d1002a19c40bd87490c12013492c805300ae016c02281b9070608ea018c00f0012001c17e87c3002f15c43434015806250e2005c0071e7e003c00482fd1b46038430a8015001626bc1ba809f0b82010a00ac0071e7e002400782fd1b461854070804927b2005416a92992292005a024c00f0012001c01ac2fd0f85003e0078009000e1dbc17e8da30a260764027943b0f45003e004800705fa003c02e80351b4603140e980570c5a07e201ac05f00ba003c00480070ede144c09b80ab006a1b3c1444035801201240038f3f075e002402f84f92772003c09b813505fa368c01a859080bf001c004805d001e0bf439b8e5b05fa368c30c82d480bb01bc0044021806600843ec400f8012001c17e800f144a01262b8868280431dbc376814f02f60f241ad400f8012144c27c800705fa368c3b7800f0ff205ec376801500420e9409880a68043151c2b78513000e0bf47bd8571077602bc06694590a020302007c0150cfe002400382fd0c5a368a004c0070ede0bf4004800f030609bc1e091a5005644f41ad801384220b52007c009000e003c009831500ae125c3b782fd026a50fc368805d24d207341e486df1c9e00ac8db85db0b6219a44264013800e003c17e8013109648f4003800f0026212c33482fd00121dbc02e86df277204dc09a8f3f004223340358017875e435c03440138012001c3b7800f092e004c10a85292419004e003876f0012003c17e805d026a0124035839d00be1b7c17b8f3f0026005a035c1371afa1b3c144852d24fe511200bd3b921ae005c03585c680931dbc024909680d71d4c1d781b9245a01ec5e58b5f199e07940b58fda8027001c17e876f00ba1b7c09b81351e7e29c429685370e9e100c2c883af0025017e0078f250d9a06c202ec137026a396c363829506ad010e051809f019a0364375400f808600240078137026a001c3b782fd0a521d3c26e809f019a035c06c815306fe0bbc14383150c9610ba021c009001e19fc09b8135000e1dbc17e86af0dce082201cc9c510420d0a007c007028a002409b81350ede0bf4294874f001e00e43088a4d20320dd41368a7501420ebc02e40398cfe001c0a2800f03720bf43b780090a521d3c09b81350c16164413680a514ea267c04882ec801f001c17e80090a5215e404090190d0d0026003800f233a0022010c6ef1c9e3bac338812e802f0ebc03b4013933e01ca004c0390e92001c7bd876f05fa005400480130b02145c28a85250a4e14643388017144a07cc0f7893b236e027c05280cd01ae27844b98505233e009402193b1004225aa021c0210e51005e00480130b0219c401c80130a2a003c0048043002e001c7bd83af0a3205f402e404380d6166c4e040178072004c29285150b02002400a800f000e3dec00b86770b56267c04886c28027001c00982fd144a00e429285790a45004e00a92c9000e0ee400981c902ee1dbc01c800905a20bf42938579009a0a7402286871c9e17c411d401384ee0052004c039000e0bf42928009144a35f433f40098072017c28c85270a4a145428b8581002a003c0038f7b0012004c25083af0085004e0038f7b0072003c00a805f0b021454292801300130ebc0dc80170cee02944f09459133e27149d8800880bf00542bc82770d0501765f682e9037201e402f85c70d5601743a984fd028101e65f680908087435c2c0876f0902121c03b85c7068a010c84b87a1073a1b5403c4043a572010c05a802080f31d4c9dc807b245a33246728ce91062333a03bd3b921ae4ec2039d3b900d34ec43614049a9460d6a01cc0070ede0bf401c920d240a0cf4039404381a24bb201cc049000e1dbc17e8015236201e443192050112002c021901b0c9a1dbc6e787a300720f248db85da8087) (q (ReplayFast.packedGroup 6 0x25c86680dd21820a9400240dd9ea618ac02240c9805e3ba48e0811502663fe406490ca81ab00348ae40cd89be11e41a84009819a432c22a84d322b600348c48583001243242b78500801314ec01d8f45005e12ec2ae8fa309ce0022066c45528d5031e86184ad2192030e265848104bd02f600690fb28520af205dc0bb07ee119c10d940a8177430c86484a5218e0166238915a807700ec864805901c100ee01d85fb206102d68668299216900ee29a90c30076432402cc00d095a4ca477c403b801a120427f8501285213442a38033a1ba1602018c57d000d00be01790c9090240c401790c90bf600c2017c02f206200340198e26805f01648188271001a40c401981b5016a02ec06383cd00b2118c01790c504b21e5c1428283216a391c960803a806701642318033206102d602c903104e201642318e5101ea0f3401790c50972019c142879720ea09f414180b4806706747d180591ca2056c01940b5a16a391c85490ae805f01642318059206200bc019d2511e8900c600e81b8805f394405a90c32062056c7d1819d0aba00cc748802f08e2055c018845d089e406402240b580b240c49288f4502b63e8c0ce855d006611940ab8031237a502a049c1811ff1016600691a1218606bc728805908f640c4006819d003a06d2046ce911f45016e23c90c300b6120c86484ad00f7118c77c405b801a024a01bc4a52191007e2b98006801b40c406880d301aa20ac77c800d01be432425684a721863b6c863400d803e00344ab401f80f6007a019c1230aba3a42006c00d206100960058a9c801b003400f874b0e8e03440808e51006e430c019802500b302347d14033806e430c06680d501a620e485a80d110563be40808e51003e1d1c3a680b501be432432c87c72502129c86383f901924d9c7fc868903023d1408e8059006615040ed9075202642ba01bc0d501a60344415805b1df1003600690c301be432406a80d101a640c441591a0801b037c864800d097a12e407190cc801b14ec00f80df2192034400685550ab243147d180bd0186394477491c1006d030e0809030817b11e4728808d82b6037201bc11520de3fe2006d0c1019a03540699031107242d414b80f91df20404728803700c2025c29d801f016a03ac2aa8559218a3e8c0ca800d0fba1f5c0ad88851c8e3d1412981d1023a228c863406388f2394200fc0f91df2007c861805b81be12b4864401f88f2033406a805b01a6018c86280f9206220e477c80df2192129c25690c721860fe400f9277017a00ea00fc05b01f23be406f90c9094e431c25690c321fe033406a80d3206220e485a80b5113a0234275801f08f6010a046c0f91df2037c864805b094e431c2cd80b501ee433437f845e80c7016c06a855508e20e9c7e7405b81aa018c02d90c508e202b404684510dea46f2056c4710ab61544135405b81a2034c06a80df2192432c818882b1df204047288037020e42d405a80c3218e13ac256805b218643341fc8299015a41ac05e8e468187037c864903101a2034c06a882b01f9018e06f90c92196018c86280f91df240c407280e700b7041c85a8101012e019c06f90c9097603ac06a80d1019a12b407d86ff218642bc1fc8edb0526127434480ff1052498c4169277255a292401d81931f46016c7fc8121018503fe1fc9013017a41d207dc4ad12620fe486140e7a19a042404b806701be432425d80b501d6035406882bb053203dc44e889b206249dc46180050f6a040401d819721823fe40738fa3218e04842568151227a430c1a790ab2362228a01dce511c8e00ec83a406380c603ec86380ff021342d4083903081ff0ffc14c8293219a24c485740fd894e3be207dc0df2192129c2528ef9218603f485a829901fd018e0318ef901f303ec818406381be432486584bb01d6035404b80f91f46018c0cb87dd116a12b425390c3218e46242c185bf0a76210207cc0df2192432c25d80eb01aa034c0669031020225f472890b500c203e43da8e8f1ff103fe07790cc81f302d406f90c9113603dc25690cd01de430a073c0df094e4322072c4a7218d02d6072845501be432406a80e701de193c05a8a7901f224a2073c0e501aa039c07f90c3203a194c3d040ff81be432422e8e5101f24682073c0df2192039422a8e7728d6430c25290c681cb115406f90c906a2431422b94712185038e07790c481c314d486140df821240c206ec5351e8902d672890c906a2117480e90c281531d8c86e93330f45006600387630d96526c05486f70496525c3d180190fd202d441940db8ce6007206cc39d03fe1e9206bc57d0039033e32882b724d103262cf8fa08137026c42c406b8d7e4e42021c007008631f417f8763008a28bc06291bb289a07c4316869f0e9d010e00e8cbf008630ac1cf8b6d072201141e88869108e19aca3b8d1a8087010c0228b6d003a0d7c65f81b900d62f64174914e808701141af866b0aea010a062c35f00ed010e021800680af19ac022401986be18443b99205048a00641d680570385000600080828187054c435815081631d8c19580b11e8d03062be8076817f0e5c89d40b99112001a05bc35f134502d606980d1079502c60d4871881571f8443d8543098a49b409940a7814e02ac55040af833e06847a340a181c60282055c2cd05822ab2053c2c505822b62051d0d90556) (ReplayFast.packedGroup 6 0x15cc03740358e2e47e415580a8805b00b4003871521ba19bc3b1803505fa00ec2a7855905e1010600082211cdd00d6003866f00f200b40828721006a002c72380070e2a43748fc81ad0cea1d8c2b9808907e500d6003871521ba0cac3378105004a47e40d692710bde19ec7eb802f008242ca016c0070cde19ec017802d006a3f5c0268086806b00b4003866f0cf600bc7bf803505fa021c021804d809605ca01ac0071efe00b4337867b005e00d417f80430a0e05ca021c0070ec602b40374035800e1d8c012825b015e4152018c2ff05964eda016c535010d006600e804b002306e471c400d800e004400680428023001c00e802d154600445598049008900460088ae700322b0402281f500a10066568800b059a0044573839108a60064572402d95a2002c1668397006a2b040168ab308a600c2016c70300222b9c4a6876906be0bf402b86810c161b243a7802d05fa0d7c3b483ad103e013a01ac035002e2aca01ac70304b20ba456880350daa015c19086bf00160b340368ae5040647e403c839d1b8e02fa01ac321072e002c166801115ce01b4022866b15ca042c1018dc700a5004601a8ab300aa002c0088043009a2a8c003806b11f2235c9e180318062011201ac03500ab01540224035800e0114018804d1546002c008804300d6240443788f711be001c11b8065158208ac01a82d915a1013600e804c80ab004402180070dae00c2026c0450022010c0058ad1059a1acc003866b15ca1b5c38588f911ae4f0c559804983ea0eb2018c66b15c9009633d801c8017002c54e803300620074545801b004a2a543a9804d000a1aec3b1857b0d02015454987870f0a01245488a992376092c2204055804a2a5400286bb00361d4c389857b152501360198031003a006c2b9866f151e2a5c21887630af601bc0dc9050806700c40624025804a15ec01287630afa006c5498573151e00cc35e801d151606e43358a9700de10c46db8db90e2501060dc853508b100fe337803b86be01a2019c675000b002c5ca857300162e5401d8033167a2a6c3b18005037200fc5ba807700fa4f7a01fc00b0afa2e5201dc00b01ae2e5201bc679003900ce0058b9501ae002c5ca8b5d006615cc5ba400f801e18241ac4033800a2e241cc853b00162e541af803316fe00dc1e8886d118217842d98f47213a0f249028f1112ad00de0058b950ed20d7c17e839d06a60d5476c8f47019e06ac02089a2806700145c48399208e22ec46288a910de478421383d102c64e245a840199e9a0062017c67b0019006e00e800516aa06e4008804316ca0e64003876300da13fc27586bd1b7e03641174011808a19d4003400d8cea0112001c12b00050026003857d000e00445a4801d001219bc0064011803a2d2463a835f158a06e403f8e39009a012c05b400980122d22006c007193a319c16680c1158a30142b9857d190231d40a1807f016238640818fb28013301464c820300f2030400040058af6001a001c2030003001400090c9000611ac81840018002431c4cc800307ee002429d844b2386502c19f8002801300ec7a2805b1ca2018400190310002431c04e802f001a03bc86684c30012432407a801b1cee15748658fa3002204440cb924d214e0cec04d82910532430485790b507ba0b9c13a80fc8037006c00180ef07ee112c26c80328037002400180bb01de442a004c05b0006003426690fb00aa140a001c003007e4322001d0310bf640c4001819d001a06da001c03b1e8a3e8c0888001218e431425f9031005e003401f90c90012430c2548ef90036247c00190cb090200da00dce0b206100267d1803f21924314004801b1df100de2f99428803740c401b80ed00763d140888001218e12fc818809d005e003423a85fb09fe50a405e90cb032e006c830403f8002431c81884a7094a3be42a290c2806f2094728401b8e421c5405a400588f612048618001006e431a000d03101864324033800100b24312000c02f0002430c01f8e510c4e49dc07a806100ce001477c800d00f63e8c7488063033a055c00d8ff90132020c0c98191219643041e3813e810712e4052800d10fe0a4407484d7219a026c14c90af245642d203dc4b900ce01ec0178001218600fc72886270f8e1f8493b80f500c2003409990cb0be2032c09f8ff9052202640c7887e80f700ec7a2810f02220232033c001218600bc03387c70c4e00fc72840678a760004861887b0fc2197486285550022432a01fc07b000b000406340038266150c3f588852209000601d8f45005e002477c8003007e431400290c901e206048188ff9104a39441a880010f8e018c7d180ab011e432a031c1211d210016265847500090156728805520ea00bc00687030e421c5485a8e47219a03cc14c92bd0f9e20fc92282d31df20964059405588ee003402a84f50e36051a02ac63308ee138201fc46522b5004601d8f45005e14ec2ae81491f4500260068054800711ec29d803b1e8a00bc001800928d615748658fa3032e51248e087cd0cb2018a001c0032192132c002c25f2061000e00180d51ca1000e01d8f452062024c29d83f9218a0334078802f00763d1401f808309721f1c43d8439002203247d181a30ab2432c2a98067012e0294006816501ba135c07480030522001486040dda18a00bc01d8f45007e03c404187c700ce))) (q (ReplayFast.packedGroup 5 0x1a008c0070ce649f402580b8801b00fc00b8025000e002403c86790022141c001802f002600540fa81b9062642cc053800d05d218cc19b92c900e205cc0168f0914f20a3200ace4705d23fb429a831e8027141c17f81b9000a002c00d84ed21660c4c29a8fed06860ebc01485cb066e36fc7da4011800e19e400b800900f200943b1801105d2007c03780130636012c29a83371c8e05cc00d4013804a001c3b1863303e207dc316874f0a2e146440691b700723b4402f401183ea0c5a004c00706be0064003802500420bf41af8573004e004c00382fd06be1d8c0128021002a47e41e48027004643742b98673001201141d281c90882022c217803d07e605ca004d27d0096268a001c025000e0024001801101ae0d7c66b8a0319a22b4c5ad80210ce6011403f802305d22f049b881e51cca49f4842402385fa00ac0e24021926e00ea008c00701ae001c010807900120042010c0070066002400180470042001c06d8b5b182e009401780010ce6011403f8023017246ec0258e471c322484051857e8047002400380db16b6011c0018673008a01fc60b802f24fa38640a185731985008600380db006a007604a86932375005e01b800680232d6c60b8cd304061e0c0004003800e19ac01080070f0600240038679003a2d6c60b800319a500260128007079a005c008800905d2024402481f522de028c33591f903ae14c41a140098022001c004802186be00662f6800706be19ac17e876303e218b402e811680130084003801900f20f3400b8011001200943b1802308f205b493e80d301a20d0c33240238f06391c0fa8023208500861e681b88033001c3358011800e00cc0084013934600ac009802080230044004803f008e001c339804500fe006405c4011801200fc02380070ce6011403f927d002100c601280070122028404f8e2d006100461e68010807f001c012848c802f00940038017006a51348dd848d0c62426201ac033000d008e16682c117d1005e0038763002e003e0c182ff0afa01dc0114009806a2cd40078b851302001c3b185730afa2dc403b803f00ea002201fc4ef001500d60078b85004a0014003835f05fa005c004866b0f120e445c187530d7600548fc839d2459003e4c08025000e18dc01a8b3506be00ec49b800f0bd900d60058321079a001c3b181b90ae601f404289e480631d8c1004025800e15f401280c5000d0096003867b0a0e0092017c00701620fa4a26402d808207b2012c0070cde007c01f80790af6001c3b1867b0cea00b40188025006a14c42938535016206e46be90b300164f6c723402d805a137c003802f02e6001c337867b0ec6) (q (ReplayFast.packedGroup 2 0xe0018007001a19ac3398045004a0014276800b0012036c01787630ae6003c00b801902862dcc00a8b448033001c3b18009001a003c3358b37002a2caa00bcfbf0102279200ac025000a1aec3a980030016001c004800d01b619ac339802f008a13b400a878907224de200ac57300e60cdc7df4013803a) (ReplayFast.packedGroup 1 0x70af6001c01980030012001c006801101b61d8c2b9800f0372004c0008e39043e088481280312085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41736 : (runProg 6 (evenMask 217) (s41736,get4 s41736 0) p41736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h28 h38 h52 h64 h76 h84 h90 h94 h106 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41736 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z7334,(R u1 Z4 1)⟩,⟨Z922,Z4442,Z922,Z922⟩,⟨(R u65 Z1700 65),Z5422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z162,Z3647,Z7503,Z162⟩,⟨Z1115,Z4714,Z1115,Z1115⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5552,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6857,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3832,(R Z7689 u28 28),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4884 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2078 u102 102),Z5683,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2874,Z6976,Z2874,Z2874⟩⟩,⟨⟨(R u14 Z657 14),(R Z4164 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1485,(R Z5170 u84 84),Z1485,Z1485⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5989 u28 28),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7189 u16 16),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,(R Z7399 u16 16),(R u65 Z25 65)⟩,⟨Z976,Z4492,Z976,Z976⟩,⟨(R u106 Z1758 106),Z5446,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2582 u52 52),Z6759,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3716,Z7546,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4771 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1922 u102 102),Z5573,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R Z7743 u28 28),(R u65 Z424 65)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5703,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2923 116),Z7026,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z740 71),Z4234,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,Z5215,Z1556,Z1556⟩,⟨Z2339,Z6229,Z2339,Z2339⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7216,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R Z7428 u16 16),(R u1 Z41 1)⟩,⟨Z1053,Z4598,Z1053,Z1053⟩,⟨Z1791,Z5485,Z1791,Z1791⟩,⟨(R Z2634 u52 52),(R Z6788 u16 16),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3762,(R Z7588 u28 28),(R u7 Z308 7)⟩,⟨Z1193,(R Z4814 u76 76),Z1193,Z1193⟩,⟨(R u7 Z1992 7),Z5596,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6905,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z500,(R (R Z3978 u76 76) u84 84),Z7797,Z500⟩,⟨Z1375,(R Z5102 u84 84),Z1375,Z1375⟩,⟨Z2206,Z5812,Z2206,Z2206⟩,⟨(R u57 Z2948 57),Z7089,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z811,Z4348,Z811,Z811⟩,⟨(R u127 Z1592 127),Z5240,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2425 u63 63),(R Z6331 u16 16),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R Z7462 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1081,Z4655,Z1081,Z1081⟩,⟨(R (R Z1843 u44 44) u52 52),Z5509,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2657,Z6823,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3805,Z7637,(R u71 Z329 71)⟩,⟨Z1223,(R Z4842 u76 76),Z1223,Z1223⟩,⟨(R u38 Z2031 38),Z5641,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2849 u63 63),(R Z6935 u16 16),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4034 u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1427,(R Z5129 u84 84),Z1427,Z1427⟩,⟨Z2226,Z5841,Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7147,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z864,Z4392,Z864,Z864⟩,⟨(R (R Z1654 u94 94) u128 128),Z5283,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6653,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3422,(R Z7296 u16 16),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7347,(R u1 Z12 1)⟩,⟨Z940,Z4451,Z940,Z940⟩,⟨Z1706,Z5426,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z166,Z3658,Z7514,Z166⟩,⟨(R Z1124 u94 94),(R (R Z4754 u76 76) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1871,Z5556,Z1871,Z1871⟩,⟨Z2719,Z6863,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z369 71),Z3839,Z7698,(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z4890 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u102 102),Z5688,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6987,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4180 u84 84),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5175 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z6031,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7193 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R Z7404 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4499,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1767,Z5450,Z1767,Z1767⟩,⟨(R u116 Z2587 116),(R Z6769 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u14 Z261 14),Z3735,Z7556,(R u14 Z261 14)⟩,⟨(R u71 Z1161 71),(R Z4777 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u38 Z1931 38),Z5578,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2767 u125 125),(R Z6891 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R Z7751 u28 28),(R u65 Z431 65)⟩,⟨Z1358,(R Z5071 u84 84),Z1358,Z1358⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5794,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u57 Z2936 57),(R Z7053 u16 16),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4242,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,Z5222,Z1574,Z1574⟩,⟨(R Z2346 u125 125),Z6273,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7224,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7438 u16 16),(R u65 Z62 65)⟩,⟨Z1062,Z4612,Z1062,Z1062⟩,⟨Z1805,Z5490,Z1805,Z1805⟩,⟨(R u116 Z2642 116),Z6798,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3776,(R Z7592 u28 28),(R u7 Z315 7)⟩,⟨Z1198,(R Z4821 u76 76),Z1198,Z1198⟩,⟨(R u7 Z1997 7),Z5623,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z6910,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z515,(R Z3998 u76 76),Z7809,Z515⟩,⟨Z1379,(R Z5108 u84 84),Z1379,Z1379⟩,⟨(R Z2212 u44 44),Z5820,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2961 121),Z7101,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4353,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1598 127),Z5244,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2430 127),Z6407,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3616,(R Z7469 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z4662,Z1088,Z1088⟩,⟨Z1848,Z5515,Z1848,Z1848⟩,⟨(R u116 Z2693 116),Z6832,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3818,(R Z7646 u28 28),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z4846 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u38 Z2042 38),Z5648,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2853 127),(R Z6939 u16 16),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4042 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1450,(R Z5133 u84 84),Z1450,Z1450⟩,⟨Z2234,Z5847,Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z883,Z4403,Z883,Z883⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨(R u108 Z2481 108),Z6714,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3428,(R Z7300 u16 16),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7359 u28 28),(R u1 Z16 1)⟩,⟨Z958,Z4462,Z958,Z958⟩,⟨(R u38 Z1724 38),Z5431,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2544 121),Z6747,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3671,Z7521,(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R (R Z4760 u76 76) u84 84),Z1129,Z1129⟩,⟨Z1897,Z5562,Z1897,Z1897⟩,⟨Z2740,Z6869,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7713,(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),(R Z4895 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2099 57),Z5693,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2905 116),Z7003,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4200,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1504 62),(R Z5187 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2321,Z6051,Z2321,Z2321⟩,⟨(R u62 Z3192 62),(R Z7199 u16 16),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,(R (R Z7413 u16 16) u28 28),(R u65 Z33 65)⟩,⟨Z1028,Z4505,Z1028,Z1028⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨(R u116 Z2599 116),(R Z6779 u16 16),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3741,Z7572,(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1169 71),(R Z4800 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5584,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2772,Z6895,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z451 14),(R Z3895 u76 76),(R Z7758 u28 28),(R u14 Z451 14)⟩,⟨(R Z1363 u28 28),(R Z5093 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5799,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u57 Z2940 57),(R Z7071 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z794,Z4318,Z794,Z794⟩,⟨Z1580,Z5228,Z1580,Z1580⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6307 u16 16),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3321,Z7233,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R (R Z7446 u16 16) u28 28),(R u65 Z66 65)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨Z1816,Z5496,Z1816,Z1816⟩,⟨(R u116 Z2646 116),(R Z6808 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3783,Z7599,(R u71 Z320 71)⟩,⟨Z1203,(R Z4826 u76 76),Z1203,Z1203⟩,⟨(R u71 Z2013 71),Z5632,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),Z6919,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4018 u76 76),Z7826,(R Z540 u76 76)⟩,⟨Z1388,(R Z5112 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2217 108),Z5825,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7121,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z845 65),Z4358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5251,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u127 Z2439 127),(R Z6493 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3359,Z7273,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3620,Z7489,Z152⟩,⟨Z1102,Z4684,Z1102,Z1102⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5523,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2698 116),(R Z6841 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3824,Z7660,(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),(R Z4871 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2061,Z5674,Z2061,Z2061⟩,⟨Z2858,Z6950,Z2858,Z2858⟩⟩,⟨⟨Z625,(R Z4132 u84 84),Z625,Z625⟩,⟨Z1461,(R Z5158 u84 84),Z1461,Z1461⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5857,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u121 Z3058 121),Z7164,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z899 90),Z4413,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2487 108),Z6723,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3434,(R Z7310 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7383,(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z4484,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u106 Z1746 106),Z5437,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2551 121),(R Z6754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3679,(R Z7530 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4764 u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1914,Z5567,Z1914,Z1914⟩,⟨Z2748,Z6877,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R Z7734 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4901 u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5698,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2914,Z7016,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z725 7),Z4220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5209,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2330,Z6191,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7205 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R Z7418 u16 16),(R u1 Z37 1)⟩,⟨Z1046,Z4590,Z1046,Z1046⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨Z2625,(R (R Z6783 u16 16) u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z302 7),Z3758,Z7581,(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z4809 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5592,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z6901,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z493,Z3939,Z7776,Z493⟩,⟨Z1369,(R Z5097 u84 84),Z1369,Z1369⟩,⟨(R (R u106 Z2187 106) u122 122),Z5805,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2944 57),(R Z7075 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4338,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1584,Z5232,Z1584,Z1584⟩,⟨Z2406,(R Z6323 u16 16),Z2406,Z2406⟩,⟨Z3327,Z7245,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,(R (R Z7452 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1076,Z4642,Z1076,Z1076⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨Z2651,Z6813,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3789,Z7618,(R u71 Z325 71)⟩,⟨Z1210,(R Z4835 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z5636,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2828,Z6923,Z2828,Z2828⟩⟩,⟨⟨Z545,(R Z4023 u76 76),Z545,Z545⟩,⟨Z1392,(R Z5119 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2222 108),Z5835,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3021 57),(R Z7132 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z853 65),Z4373,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1637,Z5255,Z1637,Z1637⟩,⟨(R u127 Z2446 127),(R Z6547 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3386,Z7282,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z158,Z3641,Z7494,Z158⟩,⟨Z1108,Z4699,Z1108,Z1108⟩,⟨Z1857,Z5527,Z1857,Z1857⟩,⟨(R u116 Z2706 116),(R Z6847 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3828,Z7673,(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R Z4877 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2074,Z5678,Z2074,Z2074⟩,⟨(R u127 Z2865 127),(R Z6961 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4144 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1471,(R Z5165 u84 84),Z1471,Z1471⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5866,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7176,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z913 u84 84),Z4422,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1692 65),Z5308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6731,Z2495,Z2495⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7337,(R u1 Z5 1)⟩,⟨Z926,Z4444,Z926,Z926⟩,⟨(R u65 Z1701 65),Z5423,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z6738 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z163,Z3649,Z7506,Z163⟩,⟨Z1118,Z4716,Z1118,Z1118⟩,⟨(R u108 Z1862 108),Z5553,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6858,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3833,(R Z7690 u28 28),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4885 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2079 u102 102),Z5684,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2878,(R Z6982 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z660 14),(R Z4171 u84 84),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1487,(R Z5172 u84 84),Z1487,Z1487⟩,⟨Z2295,Z6005,Z2295,Z2295⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7190 u16 16),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3515,(R Z7400 u16 16),(R u65 Z26 65)⟩,⟨Z982,Z4494,Z982,Z982⟩,⟨(R Z1761 u102 102),Z5447,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2584 u52 52),Z6761,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3718,Z7547,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4772 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨Z2761,Z6888,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R Z7747 u28 28),(R u65 Z427 65)⟩,⟨Z1352,(R Z5066 u84 84),Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z5705,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2928 u128 128),(R Z7038 u16 16),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4235,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,Z5218,Z1558,Z1558⟩,⟨(R Z2342 u125 125),(R Z6255 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7217 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7434 u16 16) u28 28),(R u1 Z43 1)⟩,⟨Z1054,Z4602,Z1054,Z1054⟩,⟨Z1794,Z5486,Z1794,Z1794⟩,⟨(R Z2635 u52 52),(R Z6790 u16 16),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3763,(R Z7589 u28 28),(R u7 Z309 7)⟩,⟨Z1194,(R Z4817 u76 76),Z1194,Z1194⟩,⟨(R u7 Z1993 7),Z5618,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6906,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z503,(R Z3984 u76 76),Z7798,Z503⟩,⟨Z1376,(R Z5103 u84 84),Z1376,Z1376⟩,⟨Z2207,Z5814,Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z7090,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),Z5241,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2426 u63 63),(R Z6347 u16 16),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3339,(R Z7256 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R Z7463 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z4658,Z1082,Z1082⟩,⟨Z1845,Z5512,Z1845,Z1845⟩,⟨Z2658,Z6824,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3806,Z7642,(R u71 Z330 71)⟩,⟨Z1224,(R Z4843 u76 76),Z1224,Z1224⟩,⟨(R u38 Z2033 38),Z5643,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2850 u63 63),(R (R Z6936 u16 16) u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z599,(R Z4036 u76 76),Z599,Z599⟩,⟨(R u90 Z1433 90),(R Z5130 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2228,Z5843,Z2228,Z2228⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7149,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z868,Z4394,Z868,Z868⟩,⟨(R (R Z1655 u94 94) u128 128),Z5289,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6655,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3424,(R (R Z7297 u16 16) u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3458,Z7350,(R u1 Z13 1)⟩,⟨Z941,Z4454,Z941,Z941⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6742,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3663,Z7515,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z4755 u76 76) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z1874 38),Z5557,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2729,Z6864,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z370 71),Z3841,Z7699,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z4891 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6993 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R Z4182 u84 84),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5176 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),Z6033,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u62 Z3181 62),(R Z7194 u16 16),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R Z7405 u16 16),(R u65 Z30 65)⟩,⟨Z1023,Z4500,Z1023,Z1023⟩,⟨Z1768,Z5451,Z1768,Z1768⟩,⟨(R u116 Z2589 116),Z6772,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u14 Z264 14),Z3737,Z7560,(R u14 Z264 14)⟩,⟨(R u71 Z1163 71),(R Z4780 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u38 Z1936 38),Z5579,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2769 u125 125),Z6892,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z436,Z3878,(R Z7753 u28 28),Z436⟩,⟨Z1359,(R Z5088 u84 84),Z1359,Z1359⟩,⟨(R u106 Z2167 106),Z5796,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2937 57),Z7062,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4246,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u63 63),Z5223,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2347 u125 125),Z6281,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7443 u16 16),(R u65 Z63 65)⟩,⟨Z1064,Z4614,Z1064,Z1064⟩,⟨Z1813,Z5491,Z1813,Z1813⟩,⟨(R u116 Z2643 116),Z6800,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨Z1199,(R Z4822 u76 76),Z1199,Z1199⟩,⟨(R u71 Z2007 71),Z5625,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2807 126),Z6911,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z518,(R Z4002 u76 76),Z7818,Z518⟩,⟨Z1384,(R Z5109 u84 84),Z1384,Z1384⟩,⟨(R Z2213 u44 44),Z5821,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2962 121),Z7102,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z827 1),Z4354,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1600,Z5245,Z1600,Z1600⟩,⟨(R u127 Z2433 127),(R Z6411 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3617,(R Z7474 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,Z4666,Z1098,Z1098⟩,⟨(R u108 Z1849 108),Z5517,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2694 116),Z6833,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z334,Z3821,(R Z7647 u28 28),Z334⟩,⟨(R Z1231 u84 84),(R Z4847 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u38 Z2044 38),Z5650,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2854,(R Z6940 u16 16),Z2854,Z2854⟩⟩,⟨⟨(R u14 Z609 14),(R Z4044 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1453,(R Z5134 u84 84),Z1453,Z1453⟩,⟨Z2235,Z5848,Z2235,Z2235⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7158,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4404,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6716 u16 16),Z2482,Z2482⟩,⟨Z3430,(R Z7301 u16 16),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,Z7364,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z4464,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1736 u42 42),Z5434,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3672,(R Z7523 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z4761 u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z5563,Z1908,Z1908⟩,⟨Z2741,Z6871,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7715,(R u1 Z392 1)⟩,⟨(R u90 Z1322 90),(R Z4896 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5694,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2908,Z7009,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z720 7),Z4202,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),(R Z5188 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2322,(R Z6173 u16 16),Z2322,Z2322⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7202,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7415 u16 16),(R u65 Z34 65)⟩,⟨Z1030,Z4506,Z1030,Z1030⟩,⟨Z1776,Z5476,Z1776,Z1776⟩,⟨(R u116 Z2602 116),(R Z6780 u16 16),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z296 u102 102),Z3754,Z7573,(R Z296 u102 102)⟩,⟨(R u71 Z1171 71),(R Z4801 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5589,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 Z2774 62),Z6896,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z3903 u84 84),(R Z7760 u28 28),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1364 u28 28),(R Z5094 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5800,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u57 Z2941 57),(R (R Z7072 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z804,Z4322,Z804,Z804⟩,⟨Z1581,Z5229,Z1581,Z1581⟩,⟨Z2401,(R (R Z6309 u16 16) u28 28),Z2401,Z2401⟩,⟨Z3322,(R Z7238 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R Z7447 u16 16) u28 28),(R u65 Z67 65)⟩,⟨Z1073,Z4631,Z1073,Z1073⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨(R u116 Z2647 116),Z6810,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3784,Z7605,(R u71 Z321 71)⟩,⟨Z1205,(R Z4831 u76 76),Z1205,Z1205⟩,⟨(R u71 Z2016 71),Z5633,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2821 u102 102),Z6920,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4020 u76 76),Z7834,(R Z541 u76 76)⟩,⟨Z1389,(R Z5113 u84 84),Z1389,Z1389⟩,⟨(R u108 Z2219 108),Z5826,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7122,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z847 65),Z4360,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5252,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u127 Z2441 127),Z6497,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z155,Z3632,Z7490,Z155⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨(R u116 Z1854 116),Z5524,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2700 116),(R Z6842 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3825,Z7661,(R u7 Z340 7)⟩,⟨Z1235,(R Z4873 u76 76),Z1235,Z1235⟩,⟨Z2062,Z5675,Z2062,Z2062⟩,⟨(R u127 Z2859 127),Z6953,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z641,(R Z4136 u84 84),Z641,Z641⟩,⟨Z1464,(R Z5159 u84 84),Z1464,Z1464⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5858,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u121 Z3059 121),(R Z7173 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z907 90),Z4414,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u1 Z1674 1),Z5304,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2489,Z6724,Z2489,Z2489⟩,⟨Z3437,Z7311,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7385,(R u65 Z21 65)⟩,⟨Z969,Z4486,Z969,Z969⟩,⟨(R u106 Z1752 106),Z5439,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2556,Z6756,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,Z7533,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4765 u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1919 u102 102),Z5568,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2749,Z6884,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R Z7735 u28 28),(R u65 Z418 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5058 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2121 121),Z5699,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z2916 116),Z7017,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z733 71),Z4224,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5210,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2332,(R Z6193 u28 28),Z2332,Z2332⟩,⟨(R u127 Z3255 127),Z7208,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7423 u16 16),(R u1 Z38 1)⟩,⟨Z1047,Z4592,Z1047,Z1047⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨Z2629,(R Z6785 u16 16),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z3759,Z7582,(R u7 Z304 7)⟩,⟨Z1182,(R Z4810 u76 76),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5593,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2783 62),(R Z6902 u16 16),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z496,Z3942,Z7782,Z496⟩,⟨Z1370,(R Z5098 u84 84),Z1370,Z1370⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨(R u57 Z2945 57),(R Z7076 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z808 u78 78),Z4340,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u127 Z1586 127),Z5233,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2408,(R Z6325 u16 16),Z2408,Z2408⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,(R Z7454 u16 16),(R u65 Z71 65)⟩,⟨Z1077,Z4644,Z1077,Z1077⟩,⟨Z1825,Z5503,Z1825,Z1825⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3792,Z7620,(R u71 Z326 71)⟩,⟨Z1212,(R Z4836 u76 76),Z1212,Z1212⟩,⟨(R u71 Z2022 71),Z5638,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2837,Z6926,Z2837,Z2837⟩⟩,⟨⟨Z548,(R Z4024 u76 76),Z548,Z548⟩,⟨Z1393,(R Z5120 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2223 108),Z5838,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3022 57),Z7139,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1638,Z5256,Z1638,Z1638⟩,⟨Z2449,(R Z6549 u28 28),Z2449,Z2449⟩,⟨Z3388,(R Z7293 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z7495,Z159⟩,⟨Z1109,Z4702,Z1109,Z1109⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5528,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2709 116),Z6849,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3829,Z7675,(R u71 Z362 71)⟩,⟨(R Z1256 u26 26),(R Z4880 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2075,Z5680,Z2075,Z2075⟩,⟨(R u127 Z2866 127),Z6965,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4154 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1472,(R Z5166 u84 84),Z1472,Z1472⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5869,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7177,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z917,Z4423,Z917,Z917⟩,⟨(R u65 Z1694 65),Z5310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),(R Z6733 u16 16),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3445,Z7324,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7338,(R u1 Z6 1)⟩,⟨Z935,Z4446,Z935,Z935⟩,⟨(R u65 Z1703 65),Z5424,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6739,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z164,Z3651,(R Z7512 u28 28),Z164⟩,⟨Z1121,Z4722,Z1121,Z1121⟩,⟨(R u116 Z1863 116),Z5554,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6860,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3835,(R Z7691 u28 28),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z4886 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u102 102),Z5685,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2888,Z6983,Z2888,Z2888⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u46 46),(R Z4172 u84 84),(R (R (R u14 Z675 14) u16 16) u46 46),(R (R (R u14 Z675 14) u16 16) u46 46)⟩,⟨Z1490,(R Z5173 u84 84),Z1490,Z1490⟩,⟨Z2310,Z6007,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7191 u16 16),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R (R Z7401 u16 16) u28 28),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4495,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨Z2585,(R Z6764 u16 16),Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,Z7551,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4775 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z1925 38),Z5575,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R Z7748 u28 28),(R u65 Z428 65)⟩,⟨Z1353,(R Z5069 u84 84),Z1353,Z1353⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5789,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u57 Z2934 57),Z7047,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4238,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,Z5219,Z1559,Z1559⟩,⟨(R Z2344 u125 125),Z6269,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7220,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7436 u16 16),(R u1 Z44 1)⟩,⟨Z1056,Z4603,Z1056,Z1056⟩,⟨Z1797,Z5488,Z1797,Z1797⟩,⟨(R Z2637 u52 52),Z6794,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3764,(R Z7590 u28 28),(R u7 Z312 7)⟩,⟨Z1195,(R Z4819 u76 76),Z1195,Z1195⟩,⟨(R u7 Z1995 7),Z5619,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6907 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z512,(R Z3994 u76 76),Z7800,Z512⟩,⟨Z1377,(R Z5106 u84 84),Z1377,Z1377⟩,⟨Z2209,Z5817,Z2209,Z2209⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4351,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),Z5242,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2427 u63 63),(R Z6363 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3341,Z7258,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3614,(R Z7465 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,Z4659,Z1084,Z1084⟩,⟨(R u108 Z1846 108),Z5513,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2659,(R Z6829 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3808,(R Z7644 u28 28),(R u71 Z331 71)⟩,⟨Z1228,(R Z4844 u76 76),Z1228,Z1228⟩,⟨Z2036,Z5645,Z2036,Z2036⟩,⟨(R Z2851 u63 63),(R Z6937 u16 16),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4038 u76 76),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5131 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z7152,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z877,Z4396,Z877,Z877⟩,⟨(R (R Z1656 u94 94) u128 128),Z5290,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6685,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3425,(R Z7298 u16 16),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z7356 u28 28),(R u1 Z14 1)⟩,⟨Z942,Z4456,Z942,Z942⟩,⟨(R u38 Z1713 38),Z5428,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3666,Z7516,(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),(R (R Z4756 u76 76) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z1877 38),Z5559,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2735,Z6866,Z2735,Z2735⟩⟩,⟨⟨Z386,Z3854,Z7705,Z386⟩,⟨(R u121 Z1280 121),(R Z4892 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5690,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6995 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4184 u84 84),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5181 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2319 u46 46),(R Z6041 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u62 Z3183 62),(R Z7195 u16 16),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R Z7406 u16 16),(R u65 Z31 65)⟩,⟨Z1025,Z4502,Z1025,Z1025⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨(R u116 Z2590 116),Z6773,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3738,Z7567,(R u38 (R u14 Z267 14) 38)⟩,⟨(R u71 Z1165 71),(R Z4781 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u38 Z1937 38),Z5581,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2770 u125 125),Z6893,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z440,Z3879,(R Z7754 u28 28),Z440⟩,⟨Z1361,(R Z5089 u84 84),Z1361,Z1361⟩,⟨(R u106 Z2169 106),Z5797,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2938 57),(R Z7069 u16 16),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4248,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),Z5226,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2377 126),(R Z6299 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,(R Z7228 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7444 u16 16) u28 28),(R u65 Z64 65)⟩,⟨Z1067,Z4616,Z1067,Z1067⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u116 Z2644 116),Z6801,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3780,(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨Z1200,(R Z4823 u76 76),Z1200,Z1200⟩,⟨(R u71 Z2010 71),Z5626,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2809 126),Z6912,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z519,(R Z4004 u76 76),Z7820,Z519⟩,⟨Z1385,(R Z5110 u84 84),Z1385,Z1385⟩,⟨(R Z2214 u44 44),Z5823,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z2963 121),Z7107,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4355,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R u127 Z2435 127),Z6425,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3618,(R Z7476 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,Z4675,Z1100,Z1100⟩,⟨(R u116 Z1850 116),Z5518,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),Z6834,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3822,(R Z7651 u28 28),(R u7 Z335 7)⟩,⟨Z1232,(R Z4869 u76 76),Z1232,Z1232⟩,⟨Z2047,Z5672,Z2047,Z2047⟩,⟨Z2855,Z6948,Z2855,Z2855⟩⟩,⟨⟨Z611,(R Z4130 u84 84),Z611,Z611⟩,⟨Z1455,(R Z5135 u84 84),Z1455,Z1455⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7160,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z887,Z4408,Z887,Z887⟩,⟨(R u1 Z1666 1),Z5299,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6717,Z2484,Z2484⟩,⟨Z3432,Z7308,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7371,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4478,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z1740 106),Z5435,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2548 121),(R Z6749 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,Z3675,(R Z7525 u28 28),Z194⟩,⟨(R u7 Z1135 7),(R (R Z4762 u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,Z5564,Z1909,Z1909⟩,⟨Z2743,Z6873,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7718,(R u1 Z398 1)⟩,⟨(R u90 Z1328 90),(R Z4898 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5695,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u116 Z2910 116),Z7010,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4206,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5190 u84 84),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2323,(R Z6175 u16 16),Z2323,Z2323⟩,⟨(R u126 Z3207 126),Z7203,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R Z7416 u16 16),Z35⟩,⟨Z1032,Z4507,Z1032,Z1032⟩,⟨Z1777,Z5477,Z1777,Z1777⟩,⟨(R Z2611 u122 122),(R Z6781 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3756,(R Z7578 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1172 71),(R Z4804 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5590,Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z3915,(R Z7762 u28 28),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1365 u28 28),(R Z5095 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5803,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u57 Z2942 57),(R Z7073 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4334,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1582,Z5230,Z1582,Z1582⟩,⟨Z2402,(R (R Z6311 u16 16) u28 28),Z2402,Z2402⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R Z7448 u16 16) u28 28),(R u65 Z68 65)⟩,⟨Z1074,Z4636,Z1074,Z1074⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u116 Z2648 116),Z6811,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,Z7613,(R u71 Z322 71)⟩,⟨Z1206,(R Z4832 u76 76),Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z5634,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z6921,Z2825,Z2825⟩⟩,⟨⟨(R Z543 u76 76),(R Z4021 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1390,(R Z5115 u84 84),Z1390,Z1390⟩,⟨(R u108 Z2220 108),Z5830,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z849 65),Z4362,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5253,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u127 Z2443 127),Z6513,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z156,Z3633,(R Z7491 u28 28),Z156⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨(R u108 Z1855 108),Z5525,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2703 116),(R Z6843 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3826,Z7667,(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4874 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2064,Z5676,Z2064,Z2064⟩,⟨(R u127 Z2860 127),Z6959,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z644,(R Z4138 u84 84),Z644,Z644⟩,⟨Z1469,(R Z5162 u84 84),Z1469,Z1469⟩,⟨(R u108 Z2274 108),Z5860,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3060 121),Z7174,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z908 90),Z4416,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u1 Z1675 1),Z5305,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2491 108),Z6725,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3439,Z7314,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7387,(R u65 Z22 65)⟩,⟨Z971,Z4488,Z971,Z971⟩,⟨(R u106 Z1753 106),Z5441,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2560,Z6757,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,Z7539,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4766 u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1920 u102 102),Z5569,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R Z7741 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5059 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5700,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z2917 116),Z7022,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4226,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨Z2334,(R Z6195 u28 28),Z2334,Z2334⟩,⟨(R u127 Z3256 127),Z7209,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R (R Z7424 u16 16) u28 28),(R u1 Z39 1)⟩,⟨Z1049,Z4594,Z1049,Z1049⟩,⟨Z1789,Z5482,Z1789,Z1789⟩,⟨Z2632,(R Z6786 u16 16),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3760,Z7583,(R u7 Z305 7)⟩,⟨Z1187,(R Z4811 u76 76),Z1187,Z1187⟩,⟨(R u7 Z1987 7),Z5594,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6903,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨Z497,Z3947,Z7784,Z497⟩,⟨Z1372,(R Z5099 u84 84),Z1372,Z1372⟩,⟨Z2200,Z5809,Z2200,Z2200⟩,⟨(R u57 Z2946 57),(R Z7077 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z809 u76 76),Z4342,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u127 Z1588 127),Z5235,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2412,(R Z6327 u16 16),Z2412,Z2412⟩,⟨Z3333,(R Z7251 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3609,(R Z7455 u16 16),Z87⟩,⟨Z1078,Z4650,Z1078,Z1078⟩,⟨Z1831,Z5504,Z1831,Z1831⟩,⟨Z2655,Z6821,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3801,Z7622,(R u71 Z327 71)⟩,⟨Z1217,(R Z4840 u76 76),Z1217,Z1217⟩,⟨(R u71 Z2023 71),Z5639,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2847 u63 63),(R Z6933 u16 16),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4026 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1421 90),(R Z5124 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2224 108),Z5839,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3032 57),Z7145,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z856 65),Z4376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z5278,Z1640,Z1640⟩,⟨Z2454,(R Z6551 u28 28),Z2454,Z2454⟩,⟨Z3390,(R Z7294 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3644,Z7496,Z160⟩,⟨Z1112,Z4703,Z1112,Z1112⟩,⟨(R u108 Z1859 108),Z5529,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2713 116),Z6850,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3830,Z7677,(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4881 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2076,Z5681,Z2076,Z2076⟩,⟨(R u127 Z2868 127),Z6971,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4160 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1473,(R Z5168 u84 84),Z1473,Z1473⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5957,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7178 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z919,Z4424,Z919,Z919⟩,⟨(R u65 Z1695 65),Z5418,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u128 128),Z6734,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z7346,(R u1 Z7 1)⟩,⟨Z938,Z4450,Z938,Z938⟩,⟨(R u65 Z1704 65),Z5425,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6740,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z165,Z3656,Z7513,Z165⟩,⟨(R Z1123 u94 94),Z4724,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5555,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6862,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3837,(R Z7692 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z4887 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2081,Z5687,Z2081,Z2081⟩,⟨Z2894,Z6986,Z2894,Z2894⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u46 46),(R Z4176 u84 84),(R (R (R u14 Z676 14) u16 16) u46 46),(R (R (R u14 Z676 14) u16 16) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5174 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,Z6029,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7192 u16 16) u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R Z7403 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4498,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1766,Z5449,Z1766,Z1766⟩,⟨(R Z2586 u52 52),Z6767,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z247,Z3733,Z7552,Z247⟩,⟨(R u71 Z1158 71),(R Z4776 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z1928 38),Z5577,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2766 u125 125),Z6890,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R Z7749 u28 28),(R u65 Z430 65)⟩,⟨Z1355,(R Z5070 u84 84),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5793,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u57 Z2935 57),Z7050,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4240,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,Z5220,Z1565,Z1565⟩,⟨(R Z2345 u125 125),Z6271,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7221,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7437 u16 16),(R u1 Z45 1)⟩,⟨Z1058,Z4610,Z1058,Z1058⟩,⟨Z1799,Z5489,Z1799,Z1799⟩,⟨(R u116 Z2640 116),(R Z6796 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3775,(R Z7591 u28 28),(R u7 Z314 7)⟩,⟨Z1197,(R Z4820 u76 76),Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z5622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),Z6909,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z514,(R Z3996 u76 76),Z7802,Z514⟩,⟨Z1378,(R Z5107 u84 84),Z1378,Z1378⟩,⟨(R Z2210 u44 44),Z5818,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2957 121),Z7100,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4352,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),Z5243,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2428,Z6405,Z2428,Z2428⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3615,(R Z7468 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,Z4660,Z1087,Z1087⟩,⟨(R u116 Z1847 116),Z5514,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2665,Z6831,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z3809,(R Z7645 u28 28),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z4845 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u38 Z2041 38),Z5647,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2852,(R Z6938 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z605 14),(R Z4040 u76 76),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1447,(R Z5132 u84 84),Z1447,Z1447⟩,⟨Z2233,Z5845,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7153,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z880,Z4400,Z880,Z880⟩,⟨(R (R Z1658 u94 94) u128 128),Z5293,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6713,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3427,(R Z7299 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7357 u28 28),(R u1 Z15 1)⟩,⟨Z943,Z4458,Z943,Z943⟩,⟨(R u38 Z1718 38),Z5429,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3670,Z7517,(R Z190 u84 84)⟩,⟨(R Z1128 u94 94),(R (R Z4759 u76 76) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z1879 38),Z5560,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2738,Z6868,Z2738,Z2738⟩⟩,⟨⟨Z387,Z3858,Z7712,Z387⟩,⟨(R u90 Z1316 90),(R Z4894 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2097 57),Z5691,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6996 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4196,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R Z5185 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2320 u46 46),(R Z6043 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u62 Z3188 62),(R Z7196 u16 16),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R Z7412 u16 16),(R u65 Z32 65)⟩,⟨Z1027,Z4504,Z1027,Z1027⟩,⟨Z1771,Z5474,Z1771,Z1771⟩,⟨(R u116 Z2598 116),Z6774,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3739,(R Z7568 u28 28),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R Z4782 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u38 Z1940 38),Z5582,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2771 u125 125),Z6894,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u14 Z441 14),Z3881,(R Z7756 u28 28),(R u14 Z441 14)⟩,⟨(R Z1362 u28 28),(R Z5090 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u106 Z2171 106),Z5798,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2939 57),(R Z7070 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z754,Z4316,Z754,Z754⟩,⟨(R Z1579 u63 63),Z5227,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6305 u16 16),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R Z7445 u16 16) u28 28),(R u65 Z65 65)⟩,⟨Z1070,Z4622,Z1070,Z1070⟩,⟨Z1815,Z5495,Z1815,Z1815⟩,⟨(R u116 Z2645 116),Z6806,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3782,Z7598,(R u71 Z319 71)⟩,⟨Z1201,(R Z4824 u76 76),Z1201,Z1201⟩,⟨(R u71 Z2012 71),Z5630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2813 126),Z6918,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z535,(R Z4014 u76 76),Z7824,Z535⟩,⟨Z1386,(R Z5111 u84 84),Z1386,Z1386⟩,⟨(R u108 Z2216 108),Z5824,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7112,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z843 65),Z4356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5250,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u127 Z2437 127),(R Z6455 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R Z7478 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,Z4680,Z1101,Z1101⟩,⟨Z1851,Z5519,Z1851,Z1851⟩,⟨(R u116 Z2697 116),(R Z6840 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3823,Z7654,(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R Z4870 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2055,Z5673,Z2055,Z2055⟩,⟨(R u127 Z2856 127),(R Z6949 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z615,(R Z4131 u84 84),Z615,Z615⟩,⟨Z1458,(R Z5136 u84 84),Z1458,Z1458⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5855,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7162,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u90 Z895 90),Z4412,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u1 Z1668 1),Z5300,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2485 108),Z6719,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3433,Z7309,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7377,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4482,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,(R Z7526 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4763 u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨Z2744,Z6875,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z405 1),Z3862,Z7720,(R u1 Z405 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4899 u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5696,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u116 Z2911 116),Z7011,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4208,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1515 62),Z5208,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2325,Z6181,Z2325,Z2325⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7204,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R Z7417 u16 16),(R u1 Z36 1)⟩,⟨Z1044,Z4508,Z1044,Z1044⟩,⟨Z1779,Z5478,Z1779,Z1779⟩,⟨Z2613,(R Z6782 u16 16),Z2613,Z2613⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3757,Z7580,(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1174 71),(R Z4806 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5591,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6900,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z3918,Z7770,(R u106 (R u90 Z486 90) 106)⟩,⟨(R Z1366 u28 28),(R Z5096 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2180 106),Z5804,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2943 57),(R Z7074 u16 16),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4336,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u127 Z1583 127),Z5231,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2405,(R Z6321 u16 16),Z2405,Z2405⟩,⟨Z3326,Z7242,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R (R Z7450 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z1075,Z4640,Z1075,Z1075⟩,⟨Z1819,Z5500,Z1819,Z1819⟩,⟨(R u116 Z2649 116),Z6812,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3787,Z7615,(R u71 Z324 71)⟩,⟨Z1207,(R Z4834 u76 76),Z1207,Z1207⟩,⟨(R u71 Z2019 71),Z5635,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,(R Z6922 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R Z544 u76 76),(R Z4022 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1391,(R Z5118 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2221 108),Z5833,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3020 57),(R Z7131 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4364,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5254,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u127 Z2444 127),(R Z6545 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z157,Z3639,Z7493,Z157⟩,⟨Z1106,Z4695,Z1106,Z1106⟩,⟨(R u116 Z1856 116),Z5526,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2704 116),(R Z6845 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3827,Z7668,(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R Z4876 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2073,Z5677,Z2073,Z2073⟩,⟨(R u127 Z2862 127),Z6960,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4142 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1470,(R Z5163 u84 84),Z1470,Z1470⟩,⟨(R u108 Z2276 108),Z5864,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3071,Z7175,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z910 90),Z4421,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u65 Z1689 65),Z5307,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2493 108),Z6726,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3441,Z7320,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,(R Z7398 u16 16),(R u65 Z23 65)⟩,⟨Z973,Z4490,Z973,Z973⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R Z2581 u52 52),Z6758,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3696,Z7540,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4770 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1921 u102 102),Z5570,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2757,(R Z6886 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R Z7742 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5060 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5702,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2920,Z7024,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z739 71),Z4232,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5214,Z1554,Z1554⟩,⟨Z2336,Z6213,Z2336,Z2336⟩,⟨(R u127 Z3257 127),Z7215,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R Z7427 u16 16),(R u1 Z40 1)⟩,⟨Z1051,Z4596,Z1051,Z1051⟩,⟨Z1790,Z5484,Z1790,Z1790⟩,⟨Z2633,(R Z6787 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z306 7),Z3761,Z7587,(R u7 Z306 7)⟩,⟨Z1189,(R Z4813 u76 76),Z1189,Z1189⟩,⟨(R u7 Z1990 7),Z5595,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),Z6904,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z499,Z3955,Z7786,Z499⟩,⟨Z1373,(R Z5100 u84 84),Z1373,Z1373⟩,⟨Z2204,Z5811,Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R Z7079 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4344,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u127 Z1589 127),Z5238,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2423,(R Z6329 u16 16),Z2423,Z2423⟩,⟨Z3335,(R Z7252 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3610,(R Z7461 u16 16),Z88⟩,⟨Z1079,Z4654,Z1079,Z1079⟩,⟨(R (R Z1839 u44 44) u52 52),Z5506,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2656,Z6822,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R Z7633 u28 28),(R u71 Z328 71)⟩,⟨Z1222,(R Z4841 u76 76),Z1222,Z1222⟩,⟨Z2030,Z5640,Z2030,Z2030⟩,⟨Z2848,(R Z6934 u16 16),Z2848,Z2848⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4030 u76 76),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1424 90),(R Z5125 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2225 108),Z5840,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3033 57),Z7146,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z859,Z4386,Z859,Z859⟩,⟨Z1649,Z5282,Z1649,Z1649⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6565 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3412,(R Z7295 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3645,Z7501,Z161⟩,⟨Z1114,Z4712,Z1114,Z1114⟩,⟨(R u116 Z1860 116),Z5530,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6856,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3831,(R Z7688 u28 28),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4883 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2077 u102 102),Z5682,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z2869 127),(R Z6972 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z651,(R Z4162 u84 84),Z651,Z651⟩,⟨Z1484,(R Z5169 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2285 108),Z5959,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7182,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z921,Z4434,Z921,Z921⟩,⟨(R u65 Z1698 65),Z5419,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6735,Z2507,Z2507⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41736 ok41736)
