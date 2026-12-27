import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s27342 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15435874315) (lf 90117) (lf 90117)) (node (lf 3154468903) (lf 1144019866924957760) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 765688908372852748) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 81000833945388945089052676) (lf 1144040757645852696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 8560081973902582349860) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 85231410240267290920763402) (lf 15435874332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1103475378200330276) (lf 46734412161093) (lf 46734412161093)) (lf 130307497435301) (lf 3244363)) (node (node (lf 56627600613411) (lf 116559775957036) (lf 56627600613411) (lf 56627600613411)) (node (lf 128106595147973) (lf 7231790284410349322248) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301) (lf 3539325))) (node (node (node (lf 1089541) (lf 3489988632) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 123158724870216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085524113) (lf 828750302298767380) (lf 123709085524113) (lf 123709085524113)) (lf 140754602934462)) (node (node (lf 1433745) (lf 954857684640038940) (lf 1433745) (lf 1433745)) (node (lf 96114251527134608856825886) (lf 1103463281693196296) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1576329145188204574) (lf 1044936279760633894) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3457321)) (node (node (lf 6375596059) (lf 1144016568389681192) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 134701315194918) (lf 112713432342661) (lf 112713432342661)) (lf 128108608413863) (lf 3342681)) (node (node (lf 26940786647049) (lf 954873077803057204) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 7231889363602151653384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1144045712428351662) (lf 139646432641035))) (node (node (node (lf 11074117765) (lf 123151745187864) (lf 11074117765) (lf 11074117765)) (node (lf 105564995944592) (lf 1008918473831350348) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974708232082422267924) (lf 828759098391920660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3514795)) (node (node (lf 5436219409) (lf 12482723868) (lf 5436219409) (lf 5436219409)) (node (lf 175926222913568) (lf 666609718516678668) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 1044936280431722544) (lf 123710025212113) (lf 123710025212113)) (lf 3424565)) (node (node (lf 15033958561) (lf 14227767336) (lf 15033958561) (lf 15033958561)) (node (lf 12027736546106405347334) (lf 134703463465030) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 57731273269289) (lf 3539301)) (node (node (lf 837765199679471754) (lf 15033172020) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 7674728314962298044424) (lf 121509793849485) (lf 121509793849485)) (lf 16376414386) (lf 126453166161960))) (node (node (node (lf 109960827576452) (lf 13690830872) (lf 109960827576452) (lf 109960827576452)) (node (lf 1515687) (lf 123159530176596) (lf 1515687) (lf 1515687)) (node (lf 66526963769417) (lf 828750302701420570) (lf 66526963769417) (lf 66526963769417)) (lf 3293455)) (node (node (lf 46732801155093) (lf 1144026463994478620) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595480224) (lf 792714906532446228) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 1044949475108126800) (lf 15369789603) (lf 15369789603)) (lf 3506497)) (node (node (lf 8338730055520019054755) (lf 94565113954348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1103509465611436106) (lf 44535120453641) (lf 44535120453641)) (lf 61030211084331) (lf 3252619)) (node (node (lf 130303739125925) (lf 123157785346106) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 828743704692031500) (lf 5436465227) (lf 5436465227)) (lf 141303956185273) (lf 102261695397899)))) (node (node (node (node (lf 286731) (lf 16643981323) (lf 286731) (lf 286731)) (node (lf 7449468967) (lf 8265060189303468556360) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8560081960708442816524) (lf 1712209) (lf 1712209)) (lf 1941693)) (node (node (lf 112711552868493) (lf 17046683672) (lf 112711552868493) (lf 112711552868493)) (node (lf 855787295844221098) (lf 136354743648356) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 1044925280483475492) (lf 6241755165) (lf 6241755165)) (lf 3211553)) (node (node (lf 18143888236557) (lf 16643981340) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 1103489671851704356) (lf 55531042021381) (lf 55531042021381)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 10847144907794660253702) (lf 9371954890327439704108) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128106595147913) (lf 6493992579054663139336) (lf 128106595147913) (lf 128106595147913)) (lf 69826438324271) (lf 3441023))) (node (node (node (lf 4630585349) (lf 7113867288) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 9150611991234194735176) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 6125057704176870785044) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249067201)) (node (node (lf 1695919) (lf 112155286732828) (lf 1695919) (lf 1695919)) (node (lf 140200686117051) (lf 1103473177297993736) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321423) (lf 8781695105466144456742) (lf 15101321423) (lf 15101321423)) (lf 3309867)) (node (node (lf 35736342732825) (lf 954873077803057192) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 1103490771766001706) (lf 125908377247941) (lf 125908377247941)) (lf 131407143297191) (lf 3277151)) (node (node (lf 10920940892388331913224) (lf 1008918473160097844) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13758980291) (lf 8560081958509419560968) (lf 13758980291) (lf 13758980291)) (lf 974931) (lf 105557411463179))) (node (node (node (lf 13221798021) (lf 136347495333912) (lf 13221798021) (lf 13221798021)) (node (lf 1532083) (lf 125358016593996) (lf 1532083) (lf 1532083)) (node (lf 134155184283844) (lf 1044936278552674324) (lf 134155184283844) (lf 134155184283844)) (lf 3227913)) (node (node (lf 14026940557) (lf 105560230330396) (lf 14026940557) (lf 14026940557)) (node (lf 106115691389089) (lf 1103473177566429196) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564942032) (lf 1071953475720118320) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035)) (node (node (lf 2617548835) (lf 15033172008) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 134706147819630) (lf 127007486189767) (lf 127007486189767)) (lf 66527500509225) (lf 3342697)) (node (node (lf 24741897609229) (lf 1144040757645852724) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 891787498916200456) (lf 114912724033677) (lf 114912724033677)) (lf 958517) (lf 11543085067))) (node (node (node (lf 1138699) (lf 116555346771992) (lf 1138699) (lf 1138699)) (node (lf 104465954128038) (lf 126458065109076) (lf 104465954128038) (lf 104465954128038)) (node (lf 12691792317210304249880) (lf 828753601639006240) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227925)) (node (node (lf 1220740) (lf 14227767324) (lf 1220740) (lf 1220740)) (node (lf 4765294659) (lf 1103509461987557396) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7674737355146901635140) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 55528894308389) (lf 837764095804915756) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 134705073340504) (lf 48933703852101) (lf 48933703852101)) (lf 109412288176133265261609002) (lf 3449251)) (node (node (lf 130304007577741) (lf 1144016568390074426) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (lf 1153058410180968632) (lf 1008911876090232843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3489890328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 1044936278015803404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438225983)) (node (node (lf 7527046280383705464964) (lf 112155286634524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559227) (lf 136354877866086) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 8560081975002093977638) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 10478164982626875818004) (lf 1026915279751708712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926681115943860034904068) (lf 134701180977188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 61029942616103) (lf 3391829)) (node (node (lf 15503581351) (lf 11543593004) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 8781388844198808289288) (lf 128107132035209) (lf 128107132035209)) (lf 13503584176538181550126) (lf 9328361496))) (node (node (node (lf 2483200005) (lf 900814488306286616) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681310224) (lf 139651399532616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 738671708655091732) (lf 1744981) (lf 1744981)) (lf 1157564758855778496)) (node (node (lf 2214731789) (lf 7113965596) (lf 2214731789) (lf 2214731789)) (node (lf 17114325179) (lf 1103489669972656136) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 891813892698193962) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 53330676293657) (lf 1117002666804314152) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 1103489672657010736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071984270166769830) (lf 3490145)) (node (node (lf 90067113590792198824411146) (lf 1117004865827602484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 909828288926007304) (lf 44535388921869) (lf 44535388921869)) (lf 1007667) (lf 116557561364508))) (node (node (node (lf 40134926082057) (lf 1026926274868150296) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460461703204) (lf 9371981929517390020684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827015) (lf 8560172037099036901396) (lf 1827015) (lf 1827015)) (lf 3178765)) (node (node (lf 11879587985) (lf 1026930672914726940) (lf 11879587985) (lf 11879587985)) (node (lf 106115557171377) (lf 1103490769752735756) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564843680) (lf 909834889216999492) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506491)) (node (node (lf 11476967587) (lf 126450951569448) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278210) (lf 1103490773510832196) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 128108608659657) (lf 3457387)) (node (node (lf 59926403915789) (lf 17046683700) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1071931485487562760) (lf 130305886822541) (lf 130305886822541)) (lf 8523817079) (lf 116557561364532))) (node (node (node (lf 614411) (lf 1026943867054456856) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 1144030862041235540) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832722075) (lf 8560036937906308562980) (lf 14832722075) (lf 14832722075)) (lf 3490073)) (node (node (lf 14228299908) (lf 1035951066443415580) (lf 14228299908) (lf 14228299908)) (node (lf 13624713411) (lf 134702523744288) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 936856480538820676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1103512766159634536) (lf 48933166948361) (lf 48933166948361)) (lf 7315742821) (lf 3187075)) (node (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 8559955859918876213260) (lf 7449731143) (lf 7449731143)) (lf 1007725) (lf 13422911560)))) (node (node (node (node (lf 1335435) (lf 229400) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 9150539933640156676168) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 8781343814799604269076) (lf 123709085573321) (lf 123709085573321)) (lf 14093884496544365527102)) (node (node (lf 385055) (lf 7113867292) (lf 385055) (lf 385055)) (node (lf 1564735) (lf 1144050653250650218) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 909828290939273254) (lf 69825498701855) (lf 69825498701855)) (lf 3260711)) (node (node (lf 2214846491) (lf 426024) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1103489671985922086) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118798886) (lf 3178841)) (node (node (lf 57727112241189) (lf 102261695397940) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044945627757707400) (lf 747672310840082440) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139654017630382) (lf 116557561364504))) (node (node (node (lf 10000343173) (lf 11543085080) (lf 10000343173) (lf 10000343173)) (node (lf 105564995961004) (lf 116561923440716) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133264076869) (lf 8560036929110215540756) (lf 51133264076869) (lf 51133264076869)) (lf 3252619)) (node (node (lf 3288473609) (lf 918836583665713180) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 134699301928968) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 882798991359115306) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 87046201075363972919787536) (lf 1117004865827602472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 134701986283568) (lf 1630279) (lf 1630279)) (lf 57731273498697) (lf 3391845)) (node (node (lf 6862972516324592599178) (lf 116555346772020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 1071957875511640072) (lf 121510062301387) (lf 121510062301387)) (lf 111830139851395718072385586) (lf 1138716))) (node (node (node (lf 79791760605869319544422404) (lf 1008916274136809496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416606375) (lf 139651667968076) (lf 12416606375) (lf 12416606375)) (node (lf 53332287332377) (lf 936830092259754004) (lf 53332287332377) (lf 53332287332377)) (lf 3162383)) (node (node (lf 1220629) (lf 1026932871938015260) (lf 1220629) (lf 1220629)) (node (lf 141300197630113) (lf 720657312494387220) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1044943977549987910) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 134703462678598) (lf 57729259987013) (lf 57729259987013)) (lf 136355080093924) (lf 3342703)) (node (node (lf 97318390292645) (lf 8265060181606887161914) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 6051198665889813790732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13872496543863466164312) (lf 139646432870411))) (node (node (node (lf 1663115) (lf 1117015860944044056) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957843482) (lf 9371972933313251541088) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060556288154) (lf 828759099465662500) (lf 122060556288154) (lf 122060556288154)) (lf 3277083)) (node (node (lf 48930482233353) (lf 1144037459110920220) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 1103503965234642976) (lf 15235375299) (lf 15235375299)) (lf 107598678076773038304034852) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 6051198663690790535176) (lf 57729796874249) (lf 57729796874249)) (lf 7315693613) (lf 3416479)) (node (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 738667310608580620) (lf 14966989007) (lf 14966989007)) (lf 2105589) (lf 1144030862041055243))))) (node (node (node (node (node (lf 286725) (lf 868363) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 136352327729216) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 8560054939110678544396) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 81000834017446539126980612) (lf 868376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 8781442902787499622436) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 10404098780955983101962) (lf 1144040757645852700) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505183301) (lf 1103478676735262756) (lf 55530505183301) (lf 55530505183301)) (lf 9003074085041039229124) (lf 3342667)) (node (node (lf 10846892702916925472774) (lf 9150539918246993887276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 110514274869385) (lf 666607517547266056) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 3359103))) (node (node (node (lf 872488965) (lf 105557411561496) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 9150593976835685220424) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 720657310145576980) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 140203706269886)) (node (node (lf 1695889) (lf 1026915279751708700) (lf 1695889) (lf 1695889)) (node (lf 11732696719620923834398) (lf 1103466580228128776) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843423) (lf 1071957877524906022) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 6375858207) (lf 1008911876090232872) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 1103509463195516966) (lf 125908377215173) (lf 125908377215173)) (lf 131407143526599) (lf 3162463)) (node (node (lf 57727649128485) (lf 1026930672914726964) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094859710474) (lf 828759097586614280) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 958563) (lf 3489890315))) (node (node (node (lf 13221601413) (lf 125351036878872) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 792714904183635988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3383707)) (node (node (lf 9731940489) (lf 918839882200645660) (lf 9731940489) (lf 9731940489)) (node (lf 106115691421873) (lf 1103463281961631756) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 1071957878195994672) (lf 123710025113761) (lf 123710025113761)) (lf 3473717)) (node (node (lf 123158188531856) (lf 1117009263874179112) (lf 123158188531856) (lf 123158188531856)) (node (lf 12027736546106338197510) (lf 134704134553680) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66527500738633) (lf 3408231)) (node (node (lf 1417261) (lf 15301640244) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 882780299661443080) (lf 130305886871693) (lf 130305886871693)) (lf 991349) (lf 9329000488))) (node (node (node (lf 109960827576452) (lf 1008922871206674456) (lf 109960827576452) (lf 109960827576452)) (node (lf 1564851) (lf 9150593983432754987092) (lf 1564851) (lf 1564851)) (node (lf 53332287234073) (lf 828753601236353050) (lf 53332287234073) (lf 53332287234073)) (lf 3326223)) (node (node (lf 46732801187861) (lf 1008922871206674460) (lf 46732801187861) (lf 46732801187861)) (node (lf 9445602264933327044768) (lf 134702523645972) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 127555697705048) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 1351717) (lf 11543150636) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 134704133767248) (lf 57730333745223) (lf 57730333745223)) (lf 61030076801067) (lf 3375481)) (node (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (lf 140754200461544) (lf 12482723851)))) (node (node (node (node (lf 548875) (lf 16644137080) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 8412634141893413404744) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 882806691430170636) (lf 53331750395977) (lf 53331750395977)) (lf 1810621)) (node (node (lf 112711552835717) (lf 94560953106460) (lf 112711552835717) (lf 112711552835717)) (node (lf 855787295844221082) (lf 139653278580836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843421) (lf 8781695104366632828964) (lf 1843421) (lf 1843421)) (lf 3244321)) (node (node (lf 15944730714125) (lf 17046683676) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1103490771363348516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074085041038983332) (lf 3260753)) (node (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 828752500516749320) (lf 128107132035269) (lf 128107132035269)) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 1409392645) (lf 327704) (lf 1409392645) (lf 1409392645)) (node (lf 91880723694654925561987088) (lf 126457259802696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322158224) (lf 6272631656766815633428) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249018081)) (node (node (lf 113261375783050) (lf 116553870114844) (lf 113261375783050) (lf 113261375783050)) (node (lf 17114341567) (lf 1103478674856214536) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 828759099868315690) (lf 17114603743) (lf 17114603743)) (lf 3326251)) (node (node (lf 53328528777241) (lf 1008916274136809512) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 134701583630378) (lf 125907840311429) (lf 125907840311429)) (lf 1071984270166999238) (lf 3318163)) (node (node (lf 1400875) (lf 1035940071326974004) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 8781442887394336833544) (lf 927853687049044106) (lf 927853687049044106)) (lf 974899) (lf 112155286536203))) (node (node (node (lf 73735) (lf 139646432870424) (lf 73735) (lf 73735)) (node (lf 1466531) (lf 9150611993433217990732) (lf 1466531) (lf 1466531)) (node (lf 134155184283796) (lf 1071957876316946452) (lf 134155184283796) (lf 134155184283796)) (lf 3260681)) (node (node (lf 10805715081) (lf 12885426204) (lf 10805715081) (lf 10805715081)) (node (lf 106115691323553) (lf 1103475376589717516) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 8781695110963702595632) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391803)) (node (node (lf 2885984291) (lf 1035953265466703912) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 1103490773108179006) (lf 15503794375) (lf 15503794375)) (lf 13282128667113555558440) (lf 3359083)) (node (node (lf 26941055082509) (lf 868404) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 936823495189987336) (lf 121510062301325) (lf 121510062301325)) (lf 2040053) (lf 1116987274916986924))) (node (node (node (lf 106507) (lf 14227767320) (lf 106507) (lf 106507)) (node (lf 16711688377) (lf 9371981933915436531796) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601361141784) (lf 828755800662294560) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326229)) (node (node (lf 14228299908) (lf 1117009263874179100) (lf 14228299908) (lf 14228299908)) (node (lf 5033730115) (lf 1103509462390210586) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 891820484265033796) (lf 59930430971973) (lf 59930430971973)) (lf 3227973)) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 134705744511064) (lf 57729796874309) (lf 57729796874309)) (lf 109412288167125515646877738) (lf 3473785)) (node (node (lf 6936768500368374268044) (lf 136351925076026) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (lf 1040507) (lf 12885426187)))) (node (node (node (node (lf 1138821) (lf 116553869918232) (lf 1138821) (lf 1138821)) (node (lf 16040468655) (lf 8412670170690432434248) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 7674737324360576057356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14093884496544902529118)) (node (node (lf 918828891648401546) (lf 116553870016540) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685107373) (lf 139653412798566) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 855785095410728998) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 10478164982626875817996) (lf 11543085096) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 117111478853827) (lf 1103509463061299236) (lf 117111478853827) (lf 117111478853827)) (lf 57731273252903) (lf 3424597)) (node (node (lf 126455515504802) (lf 1144008871808679980) (lf 126455515504802) (lf 126455515504802)) (node (lf 1044949476249747652) (lf 6494001586253917896712) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 140203773452495) (lf 2684551179))) (node (node (node (lf 4630683653) (lf 954857684640038936) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783085) (lf 8265096220299510841420) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369477) (lf 6494001592850987663380) (lf 48933972369477) (lf 48933972369477)) (lf 3187075)) (node (node (lf 3288473613) (lf 426012) (lf 3288473613) (lf 3288473613)) (node (lf 140200551866543) (lf 1103490769484300296) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 1044936280029069354) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 87045020344130017658339344) (lf 954875276826345512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670170696942895236) (lf 1103490772168654896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622) (lf 3514795)) (node (node (lf 90068884478223274941366282) (lf 1008922871206674484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 936849886690279432) (lf 42336231399437) (lf 42336231399437)) (lf 811091) (lf 123151744991239))) (node (node (node (lf 79790579942186610048679940) (lf 105560230330392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1387172460461703188) (lf 13691076684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1818822) (lf 891794095985967124) (lf 1818822) (lf 1818822)) (lf 3195149)) (node (node (lf 14027071633) (lf 13422362652) (lf 14027071633) (lf 14027071633)) (node (lf 106115557105825) (lf 1103492968776024076) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214430625952) (lf 936856486981271620) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162431)) (node (node (lf 12013838499) (lf 15435874344) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 134703328460868) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3244399)) (node (node (lf 11068262641749675245580) (lf 105565599039546) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 8781695088973470040072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147495) (lf 425991))) (node (node (node (lf 1155211) (lf 1035951066443415576) (lf 1155211) (lf 1155211)) (node (lf 32439015923739) (lf 136353669906516) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966939803) (lf 8781397866791225835556) (lf 14966939803) (lf 14966939803)) (lf 3162395)) (node (node (lf 18143619751945) (lf 123152416636956) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1103490771094913056) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 8781587035567761784900) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975)) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (lf 7315742797) (lf 3219847)) (node (node (lf 8707709974640019669132) (lf 9371900858127027437632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 1007709) (lf 13690830859)))) (node (node (node (node (lf 1597579) (lf 136347495137304) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 9371900862525073948744) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 6051252713483388846100) (lf 123709085556937) (lf 123709085556937)) (lf 140203773386943)) (node (node (lf 647215) (lf 327708) (lf 647215) (lf 647215)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (node (lf 1576312652513787934) (lf 936849888703545382) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3309863)) (node (node (lf 4228128799) (lf 136347495333928) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1103490771497566246) (lf 125908377182403) (lf 125908377182403)) (lf 128108608643271) (lf 3211609)) (node (node (lf 26940786663433) (lf 12482723892) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 8560036922513145774088) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407076245678) (lf 9329000472))) (node (node (node (lf 11074084997) (lf 1116987273641295896) (lf 11074084997) (lf 11074084997)) (node (lf 97318457409680) (lf 9150539935839179931724) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 6494019607249497178132) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 5435957257) (lf 954865381221548060) (lf 5435957257) (lf 5435957257)) (node (lf 35738356162593) (lf 1103503963624030216) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517664) (lf 1044928579018358826) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326257)) (node (node (lf 123708011454609) (lf 1008922871206674472) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027628456416746422278) (lf 1103509463866605616) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 57731273498665) (lf 3424613)) (node (node (lf 783720904639398026) (lf 14227767348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 855758701897170952) (lf 130306155323595) (lf 130306155323595)) (lf 2007267) (lf 139646432673803))) (node (node (node (lf 79791760605869320014209030) (lf 1026930672914726936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1515699) (lf 8412724220483030745172) (lf 1515699) (lf 1515699)) (node (lf 66526426865737) (lf 8560226080294565445652) (lf 66526426865737) (lf 66526426865737)) (lf 3211535)) (node (node (lf 29139004465171) (lf 112157300195356) (lf 29139004465171) (lf 29139004465171)) (node (lf 7121298999747529801888) (lf 1103472078591655956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 1071965575314260038) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 15235080355) (lf 17046683688) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1103503967784779846) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 3482023)) (node (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 6124985642184786214924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264583272) (lf 864793387331960843))) (node (node (node (lf 1155085) (lf 15301640216) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 126458870415456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14765605018) (lf 7231916400593078714404) (lf 14765605018) (lf 14765605018)) (lf 3375389)) (node (node (lf 1261056276323049492) (lf 15301640220) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1017924579749298371) (lf 1103509462792863776) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 128108474425541) (lf 3408201)) (node (node (lf 125355399856260) (lf 9371864818334892130348) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 6124985639985762959368) (lf 57730333745161) (lf 57730333745161)) (lf 7315497005) (lf 3441021)) (node (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 8560027917512914272268) (lf 16040730831) (lf 16040730831)) (lf 2105581) (lf 15033171979))))) (node (node (node (node (node (lf 548869) (lf 136348770959466) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 139650862661696) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 828759097855049740) (lf 16040714439) (lf 16040714439)) (lf 2007229)) (node (node (lf 81000834017453136398098442) (lf 139646433312792) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015911211163) (lf 15301689444) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 101166076330020) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 12483518602) (lf 868380) (lf 12483518602) (lf 12483518602)) (node (lf 55531042054213) (lf 792723702625468452) (lf 55531042054213) (lf 55531042054213)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 9371900847131911159852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 8559955857719852957704) (lf 128107132035271) (lf 128107132035271)) (lf 69826438324327) (lf 3383707))) (node (node (node (lf 1409359877) (lf 109955994943512) (lf 1409359877) (lf 1409359877)) (node (lf 26941189365801) (lf 8486529204579442917448) (lf 26941189365801) (lf 26941189365801)) (node (lf 8265082710607389065360) (lf 8560009907512451268628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249067257)) (node (node (lf 1433739) (lf 11543085084) (lf 1433739) (lf 1433739)) (node (lf 11732696719070832476190) (lf 1103469878763061256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321423) (lf 7674728331454972461094) (lf 15101321423) (lf 15101321423)) (lf 3195179)) (node (node (lf 1318945) (lf 12885426216) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 1103478677137915946) (lf 117111478853765) (lf 117111478853765)) (lf 131407143526567) (lf 3211615)) (node (node (lf 57727112224777) (lf 13422362676) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328513094792527882) (lf 7231916385199915925512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1007735) (lf 9328558108))) (node (node (node (lf 11074183301) (lf 7113965592) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 9150593979034708475980) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400518164) (lf 8560081965106489327636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761)) (node (node (lf 10805715085) (lf 954868679756480540) (lf 10805715085) (lf 10805715085)) (node (lf 106115691421857) (lf 666609718919331852) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890896033) (lf 7674728336952530599984) (lf 123709890896033) (lf 123709890896033)) (lf 3506485)) (node (node (lf 123158188531856) (lf 1144030862041055272) (lf 123158188531856) (lf 123158188531856)) (node (lf 13490512067) (lf 16443179096) (lf 13490512067) (lf 13490512067)) (lf 66527500738601) (lf 3457383)) (node (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 8781532959386884407304) (lf 121510062301381) (lf 121510062301381)) (lf 958565) (lf 327687))) (node (node (node (lf 13422895236) (lf 1026937269984591896) (lf 13422895236) (lf 13422895236)) (node (lf 1466535) (lf 125358553464916) (lf 1466535) (lf 1466535)) (node (lf 66526963769369) (lf 1044936278955327514) (lf 66526963769369) (lf 66526963769369)) (lf 3178773)) (node (node (lf 83418980732527781374738436) (lf 1026937269984591900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9445602263833815416992) (lf 1103489670777962516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 1044957171689521246) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 29140078370853) (lf 1116987273641361452) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 1103503968455868496) (lf 48933166964745) (lf 48933166964745)) (lf 61030076604459) (lf 3408249)) (node (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (lf 140754200461496) (lf 12483387450)))) (node (node (node (node (lf 548883) (lf 17046683659) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 909828289194442764) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153055660864929980)) (node (node (lf 774698310208405636) (lf 3489988636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 855787295844155546) (lf 15435907174) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810645) (lf 828755801064947750) (lf 1810645) (lf 1810645)) (lf 3277089)) (node (node (lf 18143888187405) (lf 918828887084204072) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 1103492970386636836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3293521)) (node (node (lf 11745419427) (lf 9150611975841031946284) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 7231862342004387381256) (lf 114912455598217) (lf 114912455598217)) (lf 13503584176538450182190) (lf 9328361479))) (node (node (node (lf 2483134469) (lf 94561490010136) (lf 2483134469) (lf 2483134469)) (node (lf 11215841098488869093392) (lf 13422641224) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 6493992585651732906004) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249018049)) (node (node (lf 1187857) (lf 123151745187868) (lf 1187857) (lf 1187857)) (node (lf 140200686117039) (lf 134702523547656) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 792726998811541546) (lf 2089183) (lf 2089183)) (lf 3391789)) (node (node (lf 35736342732817) (lf 109958276907048) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182341) (lf 1103509463463952426) (lf 125908377182341) (lf 125908377182341)) (lf 1071984270166999206) (lf 3408225)) (node (node (lf 58827831877675) (lf 112157300195380) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 882806691161735176) (lf 1679437) (lf 1679437)) (lf 1007715) (lf 116553869918215))) (node (node (node (lf 319495) (lf 102261695397912) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 9371972922318135263308) (lf 12550824099) (lf 12550824099)) (node (lf 134154714382484) (lf 7453367392674450538516) (lf 134154714382484) (lf 134154714382484)) (lf 3293449)) (node (node (lf 11879456905) (lf 1144019866924613660) (lf 11879456905) (lf 11879456905)) (node (lf 141300197744817) (lf 1103478675124649996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564941984) (lf 1044939579503476798) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440955)) (node (node (lf 2886000675) (lf 15301640232) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 134702925807678) (lf 15503777987) (lf 15503777987)) (lf 13282196222757367775272) (lf 3391851)) (node (node (lf 59926672416805) (lf 139646433312820) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 999873890375893000) (lf 130306155323533) (lf 130306155323533)) (lf 2007269) (lf 102258474123275))) (node (node (node (lf 221195) (lf 1117009263874179096) (lf 221195) (lf 221195)) (node (lf 16644571321) (lf 14227947604) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987383320) (lf 6494001601647080685604) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3408153)) (node (node (lf 1736853) (lf 1144030862041055260) (lf 1736853) (lf 1736853)) (node (lf 5033746499) (lf 1103472079396962336) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 7674755369545411149892) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 55528894275589) (lf 8412580083304722071596) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 134706147213400) (lf 44535120437257) (lf 44535120437257)) (lf 109412288176132714901618730) (lf 3506553)) (node (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 666609716570521612) (lf 7449731147) (lf 7449731147)) (lf 1007723) (lf 1144019866924613643)))) (node (node (node (node (lf 1335429) (lf 125351036682264) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 954873079279550536) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 1044912086343942156) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902529086)) (node (node (lf 253969) (lf 123151745089564) (lf 253969) (lf 253969)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 882806693175001126) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 1116987273641295912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571876035) (lf 1103478676869480486) (lf 125907571876035) (lf 125907571876035)) (lf 61029808136231) (lf 3490133)) (node (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 828753600028393480) (lf 936859236700815496) (lf 936859236700815496)) (lf 140203773452463) (lf 9328558104))) (node (node (node (lf 4630814725) (lf 1008900880973791256) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 8412670172889455689804) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 828753600833699860) (lf 48933972369429) (lf 48933972369429)) (lf 3195139)) (node (node (lf 5435957261) (lf 136347495333916) (lf 5435957261) (lf 5435957261)) (node (lf 17114325167) (lf 1103492968507588616) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 1071957877793341482) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 87046200935750735069642768) (lf 1008918473160097832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 1103492971191943216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 3539297)) (node (node (lf 102816082665643) (lf 1026937269984591924) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 101164197281800) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 123151744991243))) (node (node (node (lf 79791760533807327459983364) (lf 12885426200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11363716796102272647188) (lf 1144026463994724428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 8560181044298291658772) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 14027202705) (lf 954875276826345500) (lf 14027202705) (lf 14027202705)) (node (lf 106115288670369) (lf 1103509461450686476) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1044942878038360132) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 15235063971) (lf 868392) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1103509465208782916) (lf 44535120453701) (lf 44535120453701)) (lf 136904835899593) (lf 3285391)) (node (node (lf 11068532857727317475340) (lf 9371810782835944980538) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 5682263784414951669772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523800679) (lf 425995))) (node (node (node (lf 1269899) (lf 123152416636952) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909034) (lf 139652204838996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14899970250) (lf 765702102512386084) (lf 14899970250) (lf 14899970250)) (lf 3195163)) (node (node (lf 48930482233365) (lf 15033171996) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624729795) (lf 1103496268653133856) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 1071964470836396100) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260743)) (node (node (lf 94569074278532) (lf 7822338316140471222316) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 828739306377019400) (lf 57730333810761) (lf 57730333810761)) (lf 7315742765) (lf 3375485)) (node (node (lf 8707709976289488437388) (lf 8412724209487914467392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 828747003226963980) (lf 14027448523) (lf 14027448523)) (lf 893021) (lf 14227767307)))) (node (node (node (node (lf 1597603) (lf 139646432673816) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 8412724213885960978504) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 6125039689778361270292) (lf 114912724066449) (lf 114912724066449)) (lf 140754603065566)) (node (node (lf 81605370723245044590002182) (lf 136347495235612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823350956063) (lf 134705744666728) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 101166210547750) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326247)) (node (node (lf 6375612447) (lf 102261695397928) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 1103492970520854566) (lf 117111747322053) (lf 117111747322053)) (lf 131407277777095) (lf 3227993)) (node (node (lf 57727649128487) (lf 954868679756480564) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8781397851398063046664) (lf 1663051) (lf 1663051)) (lf 139654017433774) (lf 196619))) (node (node (node (lf 13221568645) (lf 1144008871808172056) (lf 13221568645) (lf 13221568645)) (node (lf 864788446912544912) (lf 9371900864724097204300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 828755799856988180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 3288604689) (lf 1008908577555300380) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028272) (lf 1103509461182251016) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600452128) (lf 909828291610361904) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375413)) (node (node (lf 12886220944) (lf 1035944469373550632) (lf 12886220944) (lf 12886220944)) (node (lf 98531217785703672605851654) (lf 1103512762401538096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 3457381)) (node (node (lf 837765199746654346) (lf 1117009263874179124) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082829) (lf 7305793433487435923464) (lf 114912724082829) (lf 114912724082829)) (lf 2007219) (lf 109960491499560))) (node (node (node (lf 110510650499205) (lf 13422362648) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819308711) (lf 8486511196778003169364) (lf 12819308711) (lf 12819308711)) (node (lf 48933972287513) (lf 1044916484390453268) (lf 48933972287513) (lf 48933972287513)) (lf 3244303)) (node (node (lf 29139004497941) (lf 13690830876) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445602264933595545776) (lf 1103473178103300116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 936859785516154954) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 12013887651) (lf 918828887084269612) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 1103509465343000646) (lf 48933703852103) (lf 48933703852103)) (lf 136355080093896) (lf 3359091)) (node (node (lf 103915460059301) (lf 954865382698156090) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 6272559594774731063308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1693419988264583256) (lf 918836587893719098))) (node (node (node (lf 42334217805837) (lf 1144039658134208536) (lf 42334217805837) (lf 42334217805837)) (node (lf 105016045559979) (lf 15033253984) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810525) (lf 7674638258362913259556) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 10330573015638421438472) (lf 1117018059967332380) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 1071944680097038368) (lf 1613893) (lf 1613893)) (lf 128108474425509) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 6493920521460625080328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906676941) (lf 3473789)) (node (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 828753600296828940) (lf 13893198023) (lf 13893198023)) (lf 2105565) (lf 15301640203))))) (node (node (node (node (node (lf 155655) (lf 16643981319) (lf 155655) (lf 155655)) (node (lf 4228243495) (lf 7822338331533634011208) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 792710506137124876) (lf 16040845519) (lf 16040845519)) (lf 1941725)) (node (node (lf 112709673787525) (lf 16643981336) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816351084699) (lf 1144039658134257764) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 1044936279626416164) (lf 6241820701) (lf 6241820701)) (lf 3178785)) (node (node (lf 18143888236565) (lf 139646433312796) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (lf 9003056068993060733092) (lf 3211601)) (node (node (lf 10847144904496058220550) (lf 123156845821996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614601) (lf 6125057697579801018376) (lf 114912455614601) (lf 114912455614601)) (lf 69826438324303) (lf 3408255))) (node (node (node (lf 2483101701) (lf 125351036780568) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 8781370836397368541204) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249067233)) (node (node (lf 1695883) (lf 1116987273641295900) (lf 1695883) (lf 1695883)) (node (lf 12953575611) (lf 1103472077786349576) (lf 12953575611) (lf 12953575611)) (node (lf 17114603743) (lf 882796792335859750) (lf 17114603743) (lf 17114603743)) (lf 3244331)) (node (node (lf 35736342749213) (lf 918844280247222312) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571875973) (lf 1103489672254357546) (lf 125907571875973) (lf 125907571875973)) (lf 127008828350631) (lf 3244383)) (node (node (lf 57727649128457) (lf 954875276826345524) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 792708307113869320) (lf 13893214411) (lf 13893214411)) (lf 974947) (lf 102258473926667))) (node (node (node (lf 13221666949) (lf 426008) (lf 13221666949) (lf 13221666949)) (node (lf 3557187603) (lf 9371954907919625748556) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 101165002588180) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 11879456909) (lf 1026926274868150300) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389105) (lf 1103472078054785036) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 882802289893998640) (lf 141302345375905) (lf 141302345375905)) (lf 3522869)) (node (node (lf 1335331) (lf 123152416636968) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 134705745166440) (lf 13893181639) (lf 13893181639)) (lf 57731139051561) (lf 3309929)) (node (node (lf 26941055131661) (lf 15435874356) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7674737322161552801800) (lf 130306155323589) (lf 130306155323589)) (lf 958549) (lf 327691))) (node (node (node (lf 13422952585) (lf 1035944469373550616) (lf 13422952585) (lf 13422952585)) (node (lf 1564839) (lf 9150611997831264501844) (lf 1564839) (lf 1564839)) (node (lf 66526426767385) (lf 828752502127362080) (lf 66526426767385) (lf 66526426767385)) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 116555346771996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 134700107235348) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 1071984267011932264) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178821)) (node (node (lf 55528357437477) (lf 1144008871808237612) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 1103509466014089296) (lf 57729259986953) (lf 57729259986953)) (lf 109412288176133265261609034) (lf 3424633)) (node (node (lf 130304007577765) (lf 12483117114) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (lf 136905574121656) (lf 954868679756480523)))) (node (node (node (node (lf 548899) (lf 94560953008152) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 936849886958714892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089087)) (node (node (lf 918813498284261508) (lf 105557411561500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846779546229620890) (lf 1144040757645885542) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810637) (lf 828759099599880230) (lf 1810637) (lf 1810637)) (lf 3227941)) (node (node (lf 10477894764999764770828) (lf 954857684640038952) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 1103496268921569316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 61029942616135) (lf 3342673)) (node (node (lf 15503515811) (lf 9371972904725949218860) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (lf 13503516619794991923246) (lf 1879244811))) (node (node (node (lf 4630618117) (lf 864785690750451736) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 828752501322055700) (lf 5704933395) (lf 5704933395)) (lf 17248821441)) (node (node (lf 1140957193) (lf 125351036878876) (lf 1140957193) (lf 1140957193)) (node (lf 12819325103) (lf 1103486371437723656) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 8560081977201117233194) (lf 17114587343) (lf 17114587343)) (lf 3440941)) (node (node (lf 53330676293661) (lf 13422362664) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 134702523875376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1044962122311188646) (lf 3440993)) (node (node (lf 58827831894059) (lf 13690830900) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 891813890416492552) (lf 44535388921925) (lf 44535388921925)) (lf 1007699) (lf 116553869918219))) (node (node (node (lf 581639) (lf 12482723864) (lf 581639) (lf 581639)) (node (lf 29140480991253) (lf 126457528238156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 7674728321559367811092) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326217)) (node (node (lf 14026940553) (lf 954873077803057180) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744801) (lf 134702523580428) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005126304) (lf 891820490707484740) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473723)) (node (node (lf 11208532131) (lf 1117018059967332392) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1103509464806129726) (lf 15503843527) (lf 15503843527)) (lf 136904835916005) (lf 3441003)) (node (node (lf 59926672416781) (lf 16643981364) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 1044909887320686600) (lf 121509793800333) (lf 121509793800333)) (lf 2007253) (lf 105557411659787))) (node (node (node (lf 352267) (lf 1144030862041055256) (lf 352267) (lf 352267)) (node (lf 1531963) (lf 1117009263874359380) (lf 1531963) (lf 1531963)) (node (lf 14967087259) (lf 828753601907441700) (lf 14967087259) (lf 14967087259)) (lf 3424537)) (node (node (lf 14228299908) (lf 1026943867054456860) (lf 14228299908) (lf 14228299908)) (node (lf 13356277955) (lf 1103478676466827296) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 909834882774548548) (lf 59930162274341) (lf 59930162274341)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1103509466953613406) (lf 57730333745221) (lf 57730333745221)) (lf 1941613) (lf 3539321)) (node (node (lf 8707655931444491223180) (lf 7822338327135587500096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (lf 1007675) (lf 1008916274136809479)))) (node (node (node (node (lf 1597573) (lf 7113768984) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 828747003763834900) (lf 123709085573325) (lf 123709085573325)) (lf 14093884496544902398014)) (node (node (lf 647185) (lf 125351036780572) (lf 647185) (lf 647185)) (node (lf 105565801365676) (lf 17046683754) (lf 105565801365676) (lf 105565801365676)) (node (lf 1826911) (lf 891813892429758502) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 10478164982626875768844) (lf 116553870114856) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 117111747289283) (lf 134702523793446) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798918) (lf 3539285)) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 7231871349203642138632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017630414) (lf 102258473893899))) (node (node (node (lf 9463472261) (lf 1026915279751708696) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544912) (lf 954875278302806092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51132995624981) (lf 747678907909849108) (lf 51132995624981) (lf 51132995624981)) (lf 3227907)) (node (node (lf 2214731785) (lf 139646432870428) (lf 2214731785) (lf 2214731785)) (node (lf 1144019871287689390) (lf 1103496267042521096) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332689952801) (lf 7674728333653995716650) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 87046201075363972919820304) (lf 13690830888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 1103496269726875696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 66527500755045) (lf 3375461)) (node (node (lf 102815948431523) (lf 1035944469373550644) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 1044936277747367944) (lf 114912724082885) (lf 114912724082885)) (lf 679987) (lf 229387))) (node (node (node (lf 79791760605864921497911300) (lf 954873077803057176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460461588500) (lf 136353133035596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 7674755343157132083220) (lf 66526963769429) (lf 66526963769429)) (lf 3326221)) (node (node (lf 1812111379) (lf 1008918473160097820) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 1103512759985618956) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 936857586492899398) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 11476983971) (lf 139646433312808) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 1103512763743715396) (lf 48933166964805) (lf 48933166964805)) (lf 1117020816129425608) (lf 3309935)) (node (node (lf 11068532859376786243596) (lf 109963645616186) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707800064226900869260) (lf 5903624713299868942348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2039929) (lf 1138740))) (node (node (node (lf 1400971) (lf 15033171992) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957909018) (lf 125359358771296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14899970202) (lf 8560054952304818077732) (lf 14899970202) (lf 14899970202)) (lf 3244315)) (node (node (lf 48929945329673) (lf 1117015860944044060) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 134700912541728) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 936857580050448454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 125355869642914) (lf 112161729380396) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 5903624711100845686792) (lf 48933703852041) (lf 48933703852041)) (lf 7315693645) (lf 3391869)) (node (node (lf 1433647) (lf 1008911876761583680) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 828750301761896460) (lf 14027448519) (lf 14027448519)) (lf 1711434936395595868) (lf 14228217940)))) (node (node (node (node (lf 106663500660868) (lf 94560953106456) (lf 106663500660868) (lf 106663500660868)) (node (lf 16040583343) (lf 1008916274808094792) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 6493974571253223391252) (lf 123709085556881) (lf 123709085556881)) (lf 140754603065534)) (node (node (lf 1187979) (lf 94561490010140) (lf 1187979) (lf 1187979)) (node (lf 11732417495893935505438) (lf 1103458883646619656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357932668928030) (lf 999900283486847014) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3408169)) (node (node (lf 4228112411) (lf 12482723880) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 1103496269055787046) (lf 125907840344261) (lf 125907840344261)) (lf 131407277777063) (lf 3277145)) (node (node (lf 57727112241161) (lf 12885426228) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175202411205714526218) (lf 828755799051681800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1144045712428351662) (lf 1138712))) (node (node (node (lf 10000375941) (lf 112155286732824) (lf 10000375941) (lf 10000375941)) (node (lf 105564995960976) (lf 8412724216084984234060) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974726248130400632852) (lf 765693306419363860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 5436088337) (lf 102261695397916) (lf 5436088337) (lf 5436088337)) (node (lf 175926223028256) (lf 1103512759717183496) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 101166881636400) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391797)) (node (node (lf 15033704592) (lf 116555346772008) (lf 15033704592) (lf 15033704592)) (node (lf 12027736542807803314182) (lf 134703329247300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 66527500754985) (lf 3506533)) (node (node (lf 837764100167843978) (lf 1144030862041055284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 7453367386077380771848) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 123151745089543))) (node (node (node (lf 9664798852) (lf 1117002666804314136) (lf 9664798852) (lf 9664798852)) (node (lf 1564857) (lf 1008922871877861460) (lf 1564857) (lf 1564857)) (node (lf 66526426865689) (lf 1071938082557329428) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 46731190542357) (lf 1117004865827602460) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445602264933595545760) (lf 1103478675661520916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1044946176573243466) (lf 15369789635) (lf 15369789635)) (lf 3473729)) (node (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1103512763877933126) (lf 57729796874311) (lf 57729796874311)) (lf 136355080077512) (lf 3391859)) (node (node (lf 95119232770189) (lf 116560715481146) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 6493920523659648335884) (lf 1695823) (lf 1695823)) (lf 1693419988130267224) (lf 954865381221548043))) (node (node (node (lf 80999653353768227677749252) (lf 15435874328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 792723700276658212) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 1269787) (lf 1144039658134208540) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 1103473179177041956) (lf 55531042021443) (lf 55531042021443)) (lf 128108474179749) (lf 3195211)) (node (node (lf 125355869642884) (lf 954857686116761644) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 828743704423596040) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909) (lf 3506557)) (node (node (lf 7449485359) (lf 12885770304) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 828755799320117260) (lf 14966972619) (lf 14966972619)) (lf 2105533) (lf 126453166194790))))))
set_option maxRecDepth 524288 in
private def p27342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e039808e811b01cc046409380e6024a281c5cd0a05142e2e6850a8a0f173428345098b9a1422226c5cf089911262e78448889f173c22745e78b96179a082c0750209347e01d8d1e9a4b033c6924e4b8c4e1832724c57d0c19391e07c8134820301b406b8107020137fe25c83771bfd1ac63ad86b09c8b07f405e82bb0455390e2c083d29c8300fc07446d781a6109a171c72b0dad0b6e17185ff05b51c0e36c87028ce71dc43394e3f80d602cc0e5802d00fd38f60f98e3b818e08fa71cc01d0669197e0a7817a813b027432f87550e52126a71bc03b1a81342e03b8d0a9c6b00ec0314e33880614ca718c0c5027938be01c805e9c5b197c04e4e2b806e34a2714c03b1a51389e1c184529c4b0e240314e2381aa0fdc0554e2181aa3822328c6510105369601b8da49c3f084c11f46f3857604ca32ec09d0cba1d843798de89c3b35f4322463d809601c431e8dec9c37087c6d44e19875a109a70bc2ed074935ae1008d6a9c2b03547084e138de21bfe3b986fe9c2301dc10680aa9c1f03440554e0b81a2382a32cc04b013a19643b8864500ae000c6b64e0d81a204fa705c2d5027938261fc80aa9c0f027432c865d0ee21d8432286f300aa001419d46ef8dde1dc438284129c0b254c4aa858512b5380e10780aa9c030db42064dff80b6367e6cf81389bfb028c6fdc0a9047537e62038df7843a16721a1c09d0cba1d8437983429beb008c0414df38962127a6f8c0a3047d37be32486a69bdb0f8402582ed06c20cf26f2cde5013937ae382840e9bd3012c1b083409bcf087c2ce4de58cba192402b46638cc602726f1c61109410e962b283a49bc312dc68b4ddf8c921c226eec659013935b66b681848ebf1de43af85b89bb7012c0cb802700a5376615d82309baf12dc20946d58eaa1b52354c72b0d511bae3b086ea9bab05440f846f98db21be2328c6510139374e02081df1ba305440ba465b8cb6027268bc09d0826345c32c4dcf91620b026e6c04b015e01fc02a8dcb8c9219520d8c2710361372603781b09b67170c6d94dc784520b02365c7790d95371612f82e09b8700e46944dbb818e36ea6e0c0d1047d36fe38786d90cad36f602280e89aef083c11f49b980e6031c0f28d7691631d9c36e463b8c761c3a422c869108a26e406f88b090d321a406e80e111cd21a643480e3102d36ee0f2823a9b73176c6dbc5f70eca1de43bb46a18eb61a82320c6410e2936d621684ba9b6717442ed47678ed21d9a330c66101391c463bc87109b63172412282529b5f09141284dad818a35926d5c3fb0b391e0e3c287831a9d199e33387730c8d36a61fd80aa8d27030c3494da781461672351c7710d453696061805e9b4700dc6ae4da1829a14540c546978ec21a5a6cfc68b0c931d8432446c98f0a1b2235ac5c904a235542ed46a58d4a1ad411646538ee6194a321cd690459185e32186169b3b170c3218d4e8c73027432e86390d2e06226cdc6951b271dcc3524d87809a364a6c2c1190212027404086518cb21dc4328469b8166072c116469380e6361231ec6f90c77027431e86628c671a4c34d86330c76191437b8d869b33197404e4d879b0e015a6cbc7610de5365634d872b0ded364e0a681848687145417683429b2321fc4448d8f8b0a220a692c03b1a49363603f822b1b17194c35ac7730d69362603c83f501551ae631d86b89b0f001419e4d6580e635926c2c0370119360e0b489629b03014c6b3c09d1ace191233cc7550cf135d66ba86929aff1dc434946758ee619d26bec7710ddd35ee04e865d0c721bcc19d4d798d0e04d26bbc041011935d63b886449ae71dcc3334d71870e114a0bfc07702fd35be31d869a8e9b1de43a64d6d8d36027431d866082ff085c0de417782ee00540bf4d6b829a060a6b4c09d0d66359e3b886589acb00fc0464d63829e064a6b0c5d10c2a33fc2ec4d5f802e00740ba4d0f807a343a6aec0c300c5356e30a86438f06190c3bac7750bed34062e88d009a9b173c18e84950891056e6a686c882b305640ad85c09ab3172c2a985e28c8319043b64d57890604ac25d4d4f8ba2353a6a5cd4b0d9135563b286bf8ef21afa31fc7670c7e1b7415e45e58b9618b413585e49aa7055400f4d5182620afa6a7c5eb0c2d1b0636082bf0c7e1b726a6c7850d7934ce12985f71a661b022eec5c30bb91c4e3b487128ce319043384d4b8f0a1d8a6a4c7690d81351e0af82190375351610b81b88e5f08540dd442d8ece1da439744238846028c2164d4380ee054410b81ba83bb05440ee81b89a83033402f4d3f845a1a4c3b886b29a7b0a4c14746d38ee21b4a69dc6291a730a54306451b86a2146c2e04d37814e007a27cc5c509f234d62fb873b1a671da43bd415582a605542e04d31819604f2697c407015517a631685e89a5b0f842084d2b819604fa694c0cb00bd1c8e3b887229a4f124c1ee4d258722018a691c5cb0bc9348626183f90855347e06680629a3b0e3c0314d1b81a20b5411f4d19881a1bbc68bc7710e093456109859e898f131c262860c9a270fdc1bf82ef06a134361fb8d0c9a230fdc1c383509a1f033c1c680609a1b0e1c2154d0b843206f2684c5c30bb613cc683c7650e731de439c4d0589261832681c419084202aa680c5db0c2a33fe3b18cfd8f0a1e0a67dc5c30a9211842ef4cf98aea25522ecc5c30bb1) (ReplayFast.packedGroup 6 0x176a27bc4d909ed3d061d883af17c93cfe17683e906ca3ade75b833a9e7b034c0628bea8d4b15943524f3b80460ec40404f39808a03ba79bc56507413cd66e5807e9c9f00cc7274f3380ee085c0554f3186e210ec234466786e210ec02a866701c93cbe02484ff02f53cb6024801e9e57052c0e48dc89e53138c2e04f2783f2052c0e281b29e4b0fc4287833c9e4702a40518193002a018a787c3fd1e1d3c861428d449e3f15a414c81ab0511090606380908473090405082389e3b352436e4f1b854e09241444f19939e3c5e48c854513853c5626b84f29e2712442244f11819210a2787c2f506a13c3639d874e866f17243ae432f865e005c19b477b8e2a1dea785c48d08953c262b88eda9e0f1c4439c84f10b6610f2782c29b04f13c0e194844e9e030c8c2264eff8c5e132277ec75d0ea215aa77dc49108951b363668d491b613be624b84769def1a0c3bd4ef589c2007a779c713087d392624785cd1c913bc62708eef89be007a089c48302253bb6149860c9dd722c415f4ee981c60452773c7510eb93b9614c82be9dc71b2433d4ee18bee16942ee4edf9b6e176213dc24504f53b760a881ba9db701c40378ed29db3188430f82890432101c2cd4ed78ece1d3a76acdb70bb9044e036806b025e044a769c4d90ad53b4603883ed0df93b3e03980c501553b36021808e9d97194c3784ec9834e0bb41b38ec7867a387402b4ec581a63822761c10d00fd3b060fe82bb053d3afe2e6817a9d7b00a405c81a706e6015a75dc0b3076600bc0414eb980520d6c19e8eb79c3a015275ac037011d3ace10983fb0b353ac62c083da89a3143c2c744cb89a217f42654e6f80fe39bc09a4eaf819a347601e8d1c9d5b122c755c4a308e93aa605a802f076a020a352c1c50d493a9e11d80a9084d3a9606a823a9d47009c02b45238a461702750c21301553a7e27385c09d3b12ac2644e9b85ee170274cc6f906750f366ba818485b308441638e9485a70b64169860c85970fdc1a841e983d20f3211bc21101a20b2c11b4e9781a204f26edc1491bfe376a733ce67030d3a5606a823e9d270e041a84e9187ca1bf2747c2111c750b46168860c9d1b189c25586209d17372c0404e89842608da743c21304753a161088dc09cff034473f4e83840a3662740c6290c3d39fe10882cb047d39f624a860c9cf70b1c108823e9cf308447104e778972103273ac2e9067539ce28683509ce304d40408e6f8ca61a22199c2f3066539b60c2800f0679398e2038e629cd7098c2e04e6983f614442c74d2f843e34ba733cd950681399633486549cc7186c7284e61848a09d272fc3b5010139766bf8d6a9cb70fdc2124e5981920f2c0474e57800a0cea69fc1fb0a2234fc0c24e55830a394e34e86f9067d35e637e8d789bd71bf46f54e51843e167a727c43b01c939366b781829c2f35d46b54e018c92015a6ffc6451afe060a6fac03b00bd37be174833c898f131c0a243cd879a02426f1c21f03df101405541eb83de18240f54ddd870e38d26ecc2ef07020cca6ebc2ef066537366f780568d4b07e40a586a5036536862fb8d9d8dc60afa179c2f30b81363609086fc9b0b189c255861c8f0b02cc01681cb0f0935b634b8d6a9ac3365419e4d01809637fa3c2c06b1b19194603586508f0301346b64639809a18e230bc5eb0c2d1dfe0588d848c7b0fa431e4633809e18ca0d8c06f03611df605d8e008ef30f946eb477783fa37621d2c07107491dce0388e168ee30fcc6f14769809e36823b0c5eb1b391d6e0358dcc8eb317ac680475780d637d23aac5eb1ac1015e025805680a7012c02940598096016202ac04b00a9016e025805a8adb17b42b6456b8bda15aa2b4c5ed0ad1159e2f6856689eb171427a44f78b8a13da0c1c04d0305020e0358082836701bc0d9410380da040a19fc04f067d0cf6027833c80ff01ac03f43a180e20e8219dc04f06750d060278340830f01340c3418b809a062a0c2c04d030906260268188873f01c41cf43a380e20e8a040c06b01010216035808484ab172412a42538b92094a12bc5c904ad11062e38440888b171c22244438b8e110a21fc5c7087d09462e482508bb7170c2ed46138bd6184a13ac5ef04e909ee2f7827a84f317bc13c42778bde09da2efc5c30bbd10f62e3843c8c2b17ac30a46198bd61862278c5c509e113ce2e284f28cdf1da4337473b8ed21cea399c7790eed1ab63bc86ac8cfb1de433e40118ec2004238ec7610e391a3e3b0868e8cd31d8433446fd8ee23772372c7710df91b8e37286e28d8f1b9436346858dca1a12398c7330e611c5639987148d071ccc34147518eb61d423a2c75b0e891cf63ad873c8b731e142dc474b8f0a1d2a36cc6d90eb11d2636c87488e431b64390470f8db21c3a376c6d90dd91cae39587568e8f1cac3a346918e561a42394c7550e511c7e3aa871e8d1b1d5434646358ee618d2374c7730dd117de3c085f68ef71dfc2fb47778eee17da3aec77d0bed18de3bd85f68b731d742dc40118c6e004231ac635002135ae0268d6a820304640804daf8b9236ba6a3c0771a8d1cbe03b872e9a8b01dc6a241dd80ee07722f4c5cb0bd134360678d0c9a43034c690409180e60242282c5cd0a090eae03c83aa838301dc0e041b980ee06e20ddc077037506f603b81bc837f01dc0df45e38b96178a225c5cf0895)) (q (ReplayFast.packedGroup 6 0x16dc129504b89b23bf2824c5eb0ba23b52823cdb70bbd26662f785ed1331411657b84b716d127362f585ed1399410e4e185711395380605d8e009d930fa47644e6f816239ba680c0bb1a01039e01980e6a02f02ec80b4fff817a3ffa7fdc0b11ff53ef605d8fbc93cb01ac4f25041818208c27aac04d1ea9391e05b8e4689a30fc42684d3f833a34fa31ec0bb0c79406603990188c7700b431d4f958ae23e5281fc5cf0b813d661f88f589e8b14dc7a24e5f816a397a81ec0d51e9540ee1088e0e9ecf189c7b34ec380563b0a0d8c20303611de605f87788eef02f43bb43a587da0e923b9c3e90ee51dc609187708ed308143b4475b80461d6a3acc5c30eb1404e0249012915f0f844574ffd80563ff281cc2131a3513de2b884f683d303240f44e25819a38923abc0af0ead40ae314902a83bb085c0ee50378c4a178a691c62b1a45396601f8e58a06b005400b81bb01520eaa819c5150c6540c6036806f04f53b6e4018edb0fa940be2038ee7843202aa76dc5c91db617b42b787c90eba01ac03786b103aa05943e34edb8bda15bc2bf87fd1dce3b6a816c24904d140ae155861e9d6f14ec0b385791e29039e21d80e69c0f381c000800b1d6d40a6005833a9d8f3b1c0c350278b7e14ba812c2e9067d408e20082190b3518ce76386328fcb05343f25021895a114a80fc4ad08ed40763138620a037337c673856519653d0e7a18a850aee294a7a1c5730ae229224d1c4dd0a5523464d18a1301c62342512ca291e862892446c023111940660618d2ea02f0ddc25c84129abb00dc1c88d5ca02b052410381829d6b030c75a501383b213fc0bcc15102f13dfe2e082f31e6b139400f48af85d60ebc1cf48978a3a3dfa397c1570e5d22360578f3500a5222e445888d113e05a4451488d82ca059c457488b9116225c0b5888c8b33005c07445978b2e02a42cc501182b2403e10781929a2f07f40608d16a01b0da41da802f016a0f8c1748fb30de2365c374870906161164206500b85d20f8c75486552013365c19d5007827e34e409e50058aee13c27d7c5151f5d3ffe0868ffe8d1f1954347816ea007184c67f85dc9ff700ac7fd4fed82923fb213ec0d91df5077613e81dca0030edc78583309fff072c03f4ffd821a02c40404ffb821a39c2732c02b016239927fcc495089d18ee0e5808288831c4422042d185ae0b42208c63b08213fde36382569feb3bec2154ff38bb635541294ff1829a1e026c3c2011b0d376e0cb8dda9fdf1e0c6d94fed832a3eea3e8c7d11b613fae24a84489fd316ac1294fe789b215c42794ba989ba14125cdcba917353f962af855d09ba14223bfc06d0efd3f8e35f82569fc30d6c6694e65821a3992781c4951e053f7e2e886129fbb0bb41cf4fdb8d7e09427bdcf7b0bbd39960408e6501c93f666678bae8d831b046d84fd788fe12ea763c00f00063b1a7eac02900aa3f4e1868fd18dd2191a667c36106da333a7e7c6451afa0cea765cecb01013f362bf860c9d730ba475c4fcb8f3209427e4c6e906153f1e371878a975306545d44fc58d7e094a622cc4516fa067c6194fc38336065c63c4fc18afe142a7dfc4dd0a5d3ef632586f506c20cec00280549d83046c7604fbb83f61e02319c63303093ee60e081bb1f6f09247dac29305153ece174835706753ec60a48faf8412061204dc33d01360612700c40d1c021c227d4c6eb0e013e8e69b83509eff10141a849e583fe02cc6cc47e58402062a2c9ceeb0bbd133e2e985a90b86189c7468d8509560a6410f8fa31f1e122c2918fab13ca1f944e989df0b2602ac4f38fa713ae116c7bf89db083e133c09288c1109e121c7d44f7f8b52169424285731efd3eb67d085c09f570ac47464fa981be0afc21f87130db93e9e68184c89f4b034c2664fa384de12ac245810508ed3e8620082f90755148e2558d851d1a189c26482630b9e114c22485231a253c6e1488f1a936b26d47d0881501c223927d0c0dd01c621924dac843115e037c4da4f9f832600640554f9d852218327cdc5d30bb134e63178d389f3300e40324f978ab6178a7cac3051f2713642784f918b5216ac7bb4f8f85563dc27c6c5d10bb13e0626e8f809f170c54193801e9f13323464c856519453e1e26e8f85869614ba1e6c3cd00ad3e0e6598c11038e33027c0c5510a053dfe1808f5c9efb106c2694c179842305c0848be088f3122c23c4f7b8eca1afc6d84f7984a61f46363876f0bb91ec6039807703e207ac2bf8f6a8f4b13cc3ccc73d0d8511e603c8075094e11e23cac07900ea123423d47918f221e943ca80e30f311e9606f80dd0fa11e463c887a501c21ec27bbc43f04a61c5e36387169eeb004c00c81749ee7008c0294f718c5218827b7c75d0e7a13c27b6c4dd0b813dae009801902f53da677385689ecf12ac26643d988560f627b2c2451a653d8e03c807508f53d8601180551b961d5a320c641087d3d7e052809f04753bce77986369ebb1dec21e4f5b842a055c0c941d1841e358a0afc5c90d7e1ccc0e8825682bb05740af85c09d270bbc7494f598a2a0d027abc1a719413d5610381231b313d4e06381db01213d4614281049e9f175430a4f4d841a08ea7a5c3f7084d3d261068f48997332e41068cc69e9307647a3c151037109ce2f782730ebd3d162a18a2a9e8714f429b8a268f071e0c3b14d079a0e) (ReplayFast.packedGroup 6 0x3f7a4b8c97308ba20e23d2c16b0f4920c64b8845b08be20c24b8c97108ce20ca8acc1cb1119159e26c85668a7314e454851578a861514497511b86960e62538c5eb0bda29c220fc307083d243e0b5890e9d3b189c74e4fc7895642aa48bc91712bd3df67e38614941f18ac7be441f860a283a159c2b322360a2220bc41f082e02aa8aac45714c93f2e7e584f29e6b17042718f34a2a7115c4dd47838ba21e0a877c2b121dd45461a58392a29f0304207514d88ca21aa8a5c1ab0b0615a28a4c307060a2832877c24921de40b28a3c079015541fe83f8a80948b1124522844aa117116407086371a661c4c84550fba1f615d42b8898aa28b13642b450db8bda436a410c1671041450e6a88f1d9e3a094a8a0c4070c41424e20a9092a27f032c03350a18b8a428289ec03f01dd33fe2ee8cff0c2944ee2318a18a093170c82450c9826243242fb51399f16140a89bc25d051144d61938506a267120423f89a6953317ac2f68a98a2630ffc1d5512f89ba26b2353c34b073500460a580110d4e372288ec1512239434622f90d0a25b137428349ad869614aa4bfc4970c4125d609882c092c325842bd857312fd258651b857512e925764ae89ad12c144ae153902ca253005400e83309edb16a47ae4ee18b9a3db2503ca070902284276acee10d8e09442d885ab1da921e643c885ea24f29b42ba8980944725242a48a2090f3116422e8a22857b08a415e485f90f2217c22a886c87b301cc03c809f014e0f62126c24d0511449648c85491349448e29f89c6a08f170c82349ad8af626b2890c07500ee0a32126c24d003d447e27081609a6717246994ee18ede3b8288ec20d0375446e10c861e9a8f0a246a385c0a2330ca488bc2f10755445654b8575132d43f66a6842a9e9f43f42b9857512ed3c7e26d85851e3e3d3a889ca950aea2652888c24304a1443e0b28250a21b15d44c3510b843a14ba847c57d211d44260aa817485170924158828aa20f09241588288a20b1b6c1604117825e43cc08b4c278282309a881d0f3022944060e58256a1ff123422450fd94a615ec4c850fb950a15e44c85063a0c616942d88f78a1f30ca47f550f79a121d942da8fda9f9716ac7e55079a0f2177a87ac12b022143ce2e4867f0d0a35242fb85b104a541662419058a1d3059487450f182d605a448a50ef8e5e0a22876c28f0516085c0dd50638b86418a875c5c31da93b7e2e18edea1d3174450e4db59b6a1772854c249207d418e85486370b56418a873c5dd02c641e2528c5d10ba62942522c2fd01b213de86684f68f4b1e9412b48df948a237c24088f6948b12242418a44947f28fc240848311b1439606c8f0a947f28fc24488ee948f4394523848911f14396240848311c1438e87189a9091222b2871c481090622a2870c48d0092011422750df8b96430612485c08c7f18fc2ed4d078ae2341c7c94ed78ae2430429b8ed6a1bb15e439950db9a6a3e4a86cc72b0ded435e070843ea1a71b1c86946dd8e761b7286ac5850baa184a783c3071e0d434e2d58250a1a30384846484b81be212a867c5bb0a551116222873e9deb142c282832b1de9243e0b4890e922f059c48b50cd8f32095a865c5eb0ba242a2864c6e31b8d431e36e866f01f93d762e38f5ca18b3c7412b4255a1160952861c34b08a53e562a18f94908304bc0948840a15f174c8574ff79fee17da860c4db0b0a159a4aec5750ae6257285fc29104920a9c14550bd880214ca519c45701c6423246bc8d71466235424088e29467120c2448a3291af121423f848711ad27be020808e918b27bc24488c4a17704bc6d050b988ae423285bc3f5099142367c8908c888b1c542224c199832309c0848bf2a16b05a478a50b387ea0eaa858c07b03e942be29b85daa15b1b1436387150bee16bc22150ab85621882826d04d088542a62e48ed4a14f092479450a585ea0ff41d550a3872600f41cd4d9d9b3a1e2a850c5ed09b215c484fcd3509e5252e2a4853d12954276097812910e1287683c85dc8eab41ec3aa485190a2231a42dc85b143a119c438485b88c2119442d4817825e205a84dc6250c4142667f2850aa12f08340e05095802e03ba849c41d0155421e2e5862b0c19373e6e785dc9da715c476950678c5218723afc5ed09b6174c3af90869ecb17bc730c5c91ec9352e14d8db31a9639826aacdb11aaa36ca3c4d0670f11287e22b845b143d424622b845b1441423e18f8f80a11b1774827c7650d7e1c44827508b8b6e10fa844c0d308553dc61548f70a0bf17ac82f50878eca176a7f4c7330c6e1d946a48fe90bb5421614c80ff1f69420e09781168ef71dec22150818b0a28aa83fc58514f541f62c28a68903b038c070881ca0f716144e350799fc61d9283bc01702f541d61a59020a0e710b42ef427b885a12fa0adc27b02b636ba3c1c7830bb941c626d85850ad941be18f8508a0db107419083dca0d70cac834c1730a11419e3b38db2a0cb24240718a72a0c7352412950618b86171c4de505f8e661d946d94efd8bda3bf27cdc5eb0e661d947c64ed79dae3e6a82ec20d047d416e3b285d890a304ac4284717888a1c5c12b504b8b8a412a82cc12f022120460988810a0af055c10a81c0a0ab038c0978c22a0a704bc50150458ae229da57cd045096612e457c50518ae22992825c5ed0ae2412a827c43f209b))) (q (q (ReplayFast.packedGroup 6 0x238a90ac05f1c5200f45844b0f9b4a38a45638b1307220e24587900d1615480e90a9202a41348242e58886a413173c435845b10ba115c43b843b0842128c30185f908a6482426451fb9c3a466a6dbcdb7215d461e2bc91fa9ecf3a346c28e9d9d3a3d9c10f9186a42f180c2fc8a5d94ba02aa90ac5cb08be038406f88b4a42705240fd8184a423194c7fe4b659c3a016257acaf916ca2bd2907cd7d0dcd34661f18d1923352d9625a84b916c948361df833491a30e641cd88d124170f24766520986fe0e145aa4ecb816a466c1d88eca91fb17342e588fca40f02ec88250db8ae2436a7d3c03d1bad29762548fa690cf29742328866a407172c2e789bd10da0374475487388ae117c439510b91d6038445a50a38b9e1e424e2c45708be21da210c421240217342e5889b01c63c62210d2010b9a172c21085451e3203844434421a40217342e5842108b62a22210d2010b9a172c21088fd938a038c47e48d18192030c1cd4421a402115c21088d106964812468c5cd0b9e2342210c5cd144e114c29a85cd0b76428c21083f92406442c902c5cd0b964772210c42114ed480e2e787910155428e30185cd0bf20e6c8518d2909a629da900c5cd0b9e480453285cb0b9e151453952018b9e25028ccc033233135a60608d68a3ff0d2c2af51fd850e351a8fdc16b1f95442e885852aa30b05a47e54c918afe357a638c57f0a092e6e2039184971f31c45cd8b8e98e331c40cd8197190131c663881a1192104de25b81368f0b0aec0fe8784a3f3173c246860c9f530bac1d08fa90619024601b8090a3ef112c8e98448a3e33bec2488047089131862038de697eb47c46308bf4a3eb15f428551f380ee08648c351f1821a2fd28f7c207031140ce1f890329fa700a417583b31fa647b60578056a3d7046c05f8662a283165c8a0859aa3d308640e051e7a3ce321c66081951941479e8f381a30332323a8f3cc79033a31ba7d2cfa5099147962e384870e65478e00b806297ef2f945ed8be707e2052417483571f5d2fd65fb810717e931860858c60a3bb14dc8ee8958a3c3253c48d816b1229477e0b28167138914de8ef894d0a6e254a8efc53f0a8a2a0a8eeca890a762a428edc54715111a3e01681cb0d1e18ea8ecc1a700b5475e0138054a3ab008c03f51d3808e03a28e8c1570a3e064a8e7c1550a094736325871f08d1472e17683e9067947260118054a38f0fd488b51c59c223c6a609c3e707e2304a6b4c1ff1ad241028e1cd0f09a547060a48184a37f1bb432b51bd807605ec0ba857f0a0546ee31584d2a37313742a78504a36f14447d8869d0e92152a68ac2131be2345273bc35d1ced46d62ba858ea3670bc489850d9a1b2163a85bc48b094e11da252c4a5216e11d287bc45f090e43aa7e5d0f70b4e3f2a87bd0f70bb546c60718e39890e42320bec0491c7205f28d7c3e1081d25f6271834d0a5d0be623b847b05f244c241ac97d106a115c419497d88ca117c4be51ad8936040c33a8724a35701246004f11877a3c428d4c62b0bc5469e28a851119b146962b98936a3473b141fb84529bcb012c6f251a1804a035c08380b70206282402a519f87de3eca8cec3e31f6538260678e08a3370fa4176833a9c8f035c08c81028ccf12d408e8e46859f009433342c5859e0b14306519985d20d5c8cbc43b06154656246847692ff0a644bf51938172015a8c8c6eb061942e623f90b8853f081c14f518f87e205247d74277848a09da69acd35200936d623f84571b69190632085d8a28b0c8c87f4fff80563ffa7dec3e31f7941060ff9040941f124c50745678ae2159a835c571228940f62c0906a9f2715c47c9463b816618ea761c385207932b60588ec298eb122c63a49e98afe32b21ebc5eb13d10f561eb860707a900c6018836305d213b421d830e9b2b36540c44faf8a2a35847d7510586da00a402a51018d32192c02980030309073e01d8d5282bf44042f881cf02be4412880c7330c6e1b6c6a49101058143762e290dca31b08d411980aa8a471244291518b807201822cac5950c3d46260718db0a30f034c6d44eeb9dd6176a8c2c2131c1d3c7615680aa94bf3c748b44a1f825e120c25d4a158946287c50a846114bd460e54a857314ad46060fa81f3046607028bfc03d00c9369e0508da6a2fb01cc03c83da8123030c048517589be0c6c2814a098cea191a503ca0708fe12145044cad89c205c42824c75894611da603c24522f927a62f785ed13d10a3e03a8077051d300603c917497f32fe46568c07039231fa5fccbf9038a072c6004bf997f2071c63a517d853609da8bdc26d04d145e610681bc837308340dc51778092140a72fc02f1cbd45d6178801e9f37170c7cd5173842e07028b8c565036545be5da8cbf03363272830c5c920c145b610d8192a2d7100c1a8516985360afa8b3c3a907a545968ad85c0a2c7009402a513b8af6075a7e1d13b17163f0c637516182ca36ba8afc0a1056d456e125801e8b43028405185a08ebf170c3af513ba2be456a212c3f90849400e10e81929423400c42b84651421400e22f845710b133fe2e88cfe94c7174480148798902102c25f485f90f2217c89d8a62a2bf06840ca8b94a2bb2edc660819b194109d614d8274a2b7323c7e18ba29c0f013c70340ef808e03ba7efcfdf191e067c5d14fdf833a069c5ca47898f12) (ReplayFast.packedGroup 6 0x6545f5919d1c13393437b4747881e2fcc10e851f03260054694440f8e8e103c5ef47479d5e2f941f88bed1f661bdc6b78e3717b21d1c1078e088e8f2f6c10485150292062a207c0cb00be032c68e8be507e2005c0338bed06a60e447d98beb1b2e0304384840f08260eb462b84b30e8d3fb61c880669c133704609c2d517c12fde7018e1117b62fdc6098bdc9a9f02ec02b4d458a6a032c19c84091a8a0e4c0334d45807a34a269fc0c108252b061ae8bec942b2f6c3c5c26117c11d261f883408c2f09745f0458d870648f22a6c06f1fe1152e037807117ba2fa41fa8f3289a314541f880c1042e2dcc7148bed17ae49541ae82819ac21c2210bc0c10412066c0eec361206506f61db91c6801302f408e8008812b0254288819d1b0e1a7436c81bd0aca13445f441bd853214440ce87b903f639a42c683f107ce0fcc5f38beb17de07740a68bdd042e3b147048bd716e606f40c441dd97de14440ce81fb158234fc0c2869d0e9215342a585d10af2185c23e81dd16e60e1c5f6844b1429077634e87490a9a353c3c586e30d2e1adc11882bf037b1a746bf87490c8a15348ec80f90f050026288819d03ba01bc036800917ba2f5469f8285042e070c0de41dd83f601343c08fed0c86051c0a68bd903862f740ee8f211a8a0a0487643cd8a220f349254ddd87fa14440ce8f3317ba05346c38d3f1afe07143228bd9214a0edc5f28ebd1bba2dca268c4d12083345c5f144d18246047c2688bee9bd711445f74d1784be2f821e6c00100120f32562c07107c219623b0c11909a311cc5ea422f84ce2f8a005c1ff01820f8c027835f2122134482081a7033a068c5b98be117b62f64714825d17ae2f8c08d822f1e4a0b9c00582ed1a2e37ac5f484b7075a1d1e8988bee845f4244268904103462f640d38b7317c238a45eb819d17b609745f1811b018207fc11781c307c6013c6cb8d9900de1cbc5ee44d189a2069c0ce81a316e62f845ed8bd91c5209745eb82bb17c51346848850f06be07fc06083e3009e2b04562822d0ec20cf437b8d970e8e1cac384854b0a9a13442c891b5229e104c24090dd0eea1e1c3a58f091b320a7424c8d4e8ec307fc0609091045a143c1af83e3009e002c1a086f71b2e1d1c39587091b3215342c891b5229e104c14e849909021d82848c50f06be0f8c35b8d619b2e0d02678cb73182f0d945f64c1398262fc40cc8e3717b1304e83183531d5e2f941c4839117ce304c28a82e91ac21da25fac6cd04ed2f2e1c0889694b7296c5e1836119e1296e1aa835b1795217e42f8a1194224244431c46708c2218a4afc45f08ca296a44fcbf5182d21be0d381a1191120ce40e886e901f203c41988a101c2227a419c0dd01be257a407c833101e038c4164c4f9e82313a62bd25b18ae0ecc5f5525b876a0ebc5f4525985d23c9292bce2f247748ec5a2465f8b9a197a92ac3e309720d742095253802e0d427b0c0af1ec12b3e2e5826d159d483602185cd0b9e4832928c3af249a1594927c7070dfe0e82906c2f1241949361d791aea49708240cf8658a493172c1368ae2a48f02ec1bb84131bbe015291dc42115c545762108b6a935b16ec4d64c6d957210845504c459b7e103a61ccf5b03a207ca5c5c3bd214922de45b8c871942065c5db48b7916e067c0cc8b8a916f31bc0d28b9490973f7c8ae481d903a212c45b43cb81920f2c2124b938332067c5c8488f972604c4095888e9727248c0948894971f31145c78b85033630e25c7d23b033a2dea5c3cb8f172631b45c38b8f172631b45c45245819e462a921c43b06ae215a509c4ed14252e4e5c781a3034a06645c94b87833a2e1a91ec03d00c5418e0668066851b01e403b8075051a182c23d47b98f721f5a71cc0dd20c51fde0748efa8f7348f43ca879f0fee117c0708e390f71490663a813ea47f0c8c224523d901614d4916523b833e069c61952398392071c616428f85220a3a91bc2ab1d1942ee24190ba94bf091452f52358252037460f4c6d833e069c0d28c6ca467365c8cd43d98afa0f6418f917ca46309241474d3d80ee01d41248d3ca45f2f642768be4a45b01e403a85e30bfa11ea915c109026948a66cb833ca44f1be48f5522380ee01d4911522580ee01d4149828ca4470a441464ef58afa3bd2910c57d0a05487e2f6857309121cca90ec5f5230b15148c2521b890611fc472424d8526007c0db824c917b120424488bca0d315fc1969068a43307cc063808e8c3b12b430e4f7d85363df48b440db848e036c129521589061cca904c5cd0b9e2cc46ec8b32a4070c1c7c951cd957a2d9c1b08b5c9fb73f6c2da84f4a14702ec05c8b36830f05240cb8186961f11441ca49a18b6a094249dc5cd0b96156248bc3850abd238e8e68054919f17342e5855e911735f438c44218842180c30285f90b96482407a80f72406117c232888b15e22bec552826d04be0b8471b80cd15da019c49d839109a5222e90484212406117c23290a30b9a18142e78601119e369471480cb00ce238c49d89b5242e04f4054888b231a07d2445c5cd0b9e222c06e8916927717342e78a5b127605a44d948e38196019c5879214919f108490480f7157a480c22f846708ca180c2fc85cf2432114c46780dd1366486c4d048cf8c0617e42e788e3119e486e1c284c8a433173c90c84a3136548662e780dd0946)) (q (ReplayFast.packedGroup 6 0x2dcc8cd86f70df235bc32780028d4b2f7c7dd840507fa2fcc5f48193029e055c5ec8bdd03461a92742c37117d9398e01380ad1bd2015c5eb81a101a22f7a412c1fb0c921a5c94547bd9f76104a2cfc36506e22f9c5f283f71d25152e5ee811b23690cce28e859a85b3167c5f68bf10a1a152c0678b7305b22f7c1fd8be1066609845ed819b03f62f5c7dd80f92072467402d459f8a96033c5b982d917be2fc41fd8be1066609845ed819b01422f5c7dd859f0c1e1ef45f680f900b6193435c8825070a0e2c5f38be50eee2f8c7318bef24ca047425a8de28f7b40e45f6454b87f62fc47598bed17e22f8416c8bdf1d0a3fb45b981fb009a0ccc5eb8fbb07f603e481c805b0c96193434686b90f7a0e2c5f280291fea1ddc5f180ab0a9601d408c8bd48a970fec055854b003236027fac21f23c51ef67dd83fb08561ef425880ab043e2f8c08d928e9d0b0fec72e8bdb03363a145b9433387f60d8c0698b730666066c759cbdb1cbb087428f8f9e86672fb47dd83fb23e60ccc5ee86451cba2f6c10e8eb286670d8c5b980d307f62b0c81c8057004200a40138be517b2096c1c584ff1fea0cca81cc37106ca2f945f3851d1d253ace28f859a97970bbc5e542d997e20fec56180d504263acc16c8427252a3ece5f080d51d2a0b442c0823a85b3147c5ed8fb316e614341a9838b17da2f940148be120720b645eb8be31bd2081c32292771afe47045ec5295884e124c215529398262f5a7accb731f762f7c109820f041a2fcc5ed8bdd0a22067c6c3869d0df24a4c5f383671eb14a4e5b98fbb17be083c5ed819f04262fcc288820d17ba361c34c872904222f8c948c4510ee31dc45f74da9815a39a45f587b91f762f7c6d48bf31c4602ac5f383f525220bb45f4529186ce3c92947c2bb027149961f78be7070a49927d1c0d51b51006600c8013003601e43dc8be917e20fa45f3851d070a3e8a946cded17d1000e0018056a517066c93a80038006060a8f1c77717c5196632c8de523c614340148bf11d262f92944c2d917c14a1e0ce819f17be47645b94e1584122fcc1fd8e14a50b048c941c25f17c54a066ef8d3ea4ff048c820527189660f94923524f809612cc1f28e69013937861f3840917d2315c938856505d6493a36cc11d1bc112662888209033e061434e870f0db2126293ec55923ba2fc293dc3e70416366293cc04d17ba01bc32286fd17c2382e5f1811b1c162f5a93bc6451afa0d4c16c838507162f8c5f38be5040e0ba49318bdd029a49dc1098bf307e2145419e5277a4c62f7416c8be30c8a1a8c75281c31b9206c48e35263841a498a93ac19b232549ce5f28be705d20f8c027807906a639a41ff927317e649d45eb9277019a47647018e1104222f6c5ee8be30a2a046c91491b4a4ef10241ca527588120d8c1ca527387fe102410991d9072949c6734840917d2315c1f0840ca4df101410991d900261ee47128bf09f670e4406a80669b53084c6d44e85832a06745ec8d2517e137a605b80f900a9197632e8123023a2f8c5eb8ff11d0919761b08e6907e2013c102806f0dfa19146f4865d0a2a2f6c0e88bd9004e3ecc02b465d80de08141f8804f1cd219726f4c04f1cd2198c37c8de8a2e308148b84c398a1a49bc5ed820f047e08ec14a8c390afe15641358be0a4df143428a8bf3080e49b6109859aa4d707dc0ff91d917bd49a60cc819d17b2347c5ef52679ade1f92734c0bb017e39a273ac3551ce949961f78be707e60fac5f98be905ea225a931c1d91d49478e0cf8209079946de1db84269f7702f405c8e6997ae0d8c5b9423183fe08c26f1d19f093e1ca437a4ddd83b208ea04ac7b901563ccc0fb821b04222f745ed8bdf00de05346f1818501723eec34e80950db20de47348beb0aca37745f444998412067c1ef840307ee0ff42c88bef17d62fa41bc80bb158a12642094b658a1e0d9c5b283409d8f0d9c0cf85131d8d37a62868de8a1db0ffc5f74fb383a243b45ec4e5587c20bac1d04e37843a10142cd4d4586c62f5c05f838f17da2f9492a8d1187c61c246cb8fb286c71e2c1b14747870e478c688440f8d3a1be4812436397b6103c5f880cb0e8e2fcc1b18bdf1c6e019c02f8bd906a600f40cc8d4486c70d8c5f3840f17e2067406580671c520d4c1c18bd91a8b48bc8db474797b6103c5f8874717be06741b18be724ca2f747148bd903d607144894363881e2fc40ce8bed1a8a2fac6878be505d20d8c28981fb1c522f640a48e548e8f084c0658c13047d103e9338be7081e2fcc3a39262a4cf0e2489f5265880a032c773c0771dcd498e5f0903917bd378e3dc85130a222f9c6f18bf2a383065c8e0422f823608ba930c1f9045b0714116525f81aa2fac1f183e51bd62f9a6bacd7500ad37861f28de0a4bb00ec5ec819520c62f7a92dc38900cd492e1c485211e460d42919c01300f2027c3dc8be917e2018c1c88beb071243745f351d9819a02aa8e8c11b03fa1bf28e3cbd504de04128dac06f040636628cecd75031138560fd820117be38545ee50ed832e2852796c2f31e59437656080bf24661c2492a8beca12307dc0fc81fb03fe2f745ed91d117e538260ca814903f610045f48ac11c12466a7f8c2c717c124465ee8bd917be07ac0e281a31221393656181588e8f1d1c5ed81fb019634745f68be51c52019c5ec83910292) (ReplayFast.packedGroup 6 0x14442898bf317ce084c0f7414b830e009c6ba400b80122dcc005819f1429002e50a800b17e61ee40048b730412052c70880ab17ba3d641088d8717c61a64394929117ce0fc4116414b84121ee40048b7301520f7c0a5822d17ce388c20183fd17d62fbc5f48379158a12640908123029a2f545f18bdd050a3d240a48bd8845b0d9c319414b80122dcc6ca8da880171ee410980ab0f723e8c5f5800916e610045f4840517ce37b437b8d6f07be39a450a80091d8e2dca004c22f0a1a0a0400486b317bd0026140822f0a1a052c5f3800917e61b545f887b900162fac1fd8d0f01562f9410e821906b20ba45ed8bdd033a394c6c3400b850208bc286814b17ce00245f986d517e21ee41f1835f045a0874055840100162fa438482ed24510a0611786d517e203345ef80cf17d6052c5f3835f07c6143456082811a7d08be0a58be70daa2fc43dc822f17b60d8c05080a3019a033c9438bdf17d62b04495436382962f9c36a8bf1045e2f6c289800917e61ee41b18bd7045a1a945ef422d97b6052c0048bf30daa2fc43dc819d045a02ac1fd800317d508b636a8bf1033a052c5f3851300122fcc1b18bd70432087c5ee8be3045a361a359c14b17ce00245f986d517e21ee41b18bd70d4b3e8c1098d7b17d602ac5f48e6907c60d7c20382ed17de0cf425b8d970e1210347a08663807a017a117c00917e60d8c5eb821d1eb6400c6b1822f17ba00545ec805f00de052c5f3804f0daa2fc405680cd019e2f7c5f581f9038a068c1f18642829700245f9866302962f6c726900282971b545f8800917e649bc5ef819d02961c3435c8bf68297198c36a8bf100122fcc9378bdf0296033c5f58fbb080a0d8c5eb86a506a20d4c3bc8dea8cc71b545f8800917e649bc5ef814b019e2fac7dd87b90a1a14a45ed81fb033a198c35b86bb0d2e1c3c0c2814702922f6401d801f0d4b0bbc17a8be517d20dac926466380122fcc9378bdf0daa2fc42948bdb033a2fda0a5c00917e6101436a8bf10f72052c055422d8d2e1adc3bb414b86c62f5c0048bf3043e2f8c10c8bdd24de2f7c36a8bf1043a2f6c0ce87771ada1ada004c6d517e21ee4004850d0a22143c5ed8be71eb62f740a58beb1cd20f9c1168bd90076053c6b1801f01420b9c17782f505ee2f945f4835324a108b636a8bf1001214445ed850d045a02847268192845b1b545f880090a1a143c5f3814b17d60f9c734851117b63d6c5ee82050f720d8c5eb82f706a60e0c5f28bed0972104c6f0870d07fa1ae47018bdf034608b217bc0631e46494a0a5c0cf0e8d002617b8beb00122f9c1f886d517e2343c5f2835905d20cf437b8d6f02962f6c10480cf0daa2fc40c487e5033a06645ee861797be2f64298c20d1bb9052e298880100122f9c1f886d517e20bdc5f58d0f17ca0d64174833d0df2033c027836317ae3d6c5ee8205045e198c7dd8bdf041e07440c9814b13d208ea298c5830daa00243c58530882307fc6cc414b8daa2fc417b8beb1a1e48bc5ec800917ce0fc45f2835905d20cf43788d93019e1ee45ee89110296380c10783f517d20d2611d81c322e10bde5f6800917ce1b545f8835f1cd20fc41b18bd7050249520c5d0ed17d1002636a8bf10012028c1fb83fd17d62fa40c58bdf05ee0d2468f923d17ca0f547a0912d245e0dac50542f780120fdc5f5836317ae100c5f784b7099629ea0c5c00907fa2fa4038836317ae100c5f7811d07ee2fac25b8e6907be028c0ff818b12a61f141a48411247a3d020c5c223014602a436a8bf1033a068c5ed8bd90d4a0d2471a40098daa2fc43dc800903162f7c0ce81a317b62f6401d814f003e0bbc17b91bc8317002436a8bf10f7249ac1b18bd7019a38448ec8e0317ba08445ed806f029a2f8c026926902360e1c5f5818b1cd21a5c93d40098daa2fc43dc800917b6185c5ef80cd1c05185e0048bdb06c62f5c30b8be302360aec3e38beb07ce1aca3e3c0cf070e019a359cbeb0f8e1f146b440098daa2fc43dc926b06c62f5c2288bef023a00245f18d4517be3eec35987769a8b11445f7800917c618441b18bd7023a0fcc36a8bf10f7249ac0668e1117ba361c2a686991cd21ca45f583871be610aa004c3f30daa2fc43dc836317ae00245ef821123b11ace02686d517e21ee435b86b30d2e3b440c28fb117d2051c5ec82f50076007a5fbc36317ae1ddc820492b83f60f8c1af85131a7e1c246cb86971cd91b5636a8beb0ec30e44377c0cf00cd1b561b18bd70daa04745f7845117ce43743b08be88dab0d8c5eb86d517be3abc0669233125635ec3778bf317de0ffc2288bed24e62fdc68f8bd892570d8c5eb8be921ba35145f346ef892e1b545ef8eaf17ca0d8c56084090dde0e2471282f517da132c9258369125649745ed46ef87ca1b545ef8eaf17ca2b047348be706aa0ba4377833a9af7100410991d89a8b1b545ef80cd24b51b5656186d517ce2f841c4806700ca028c12d80170a351b5636a8be5007a0e3c0324ac186c62f5c25c8bec8dab0ba41aa83e3212239a45f0804f06c62f5c12f8be306761bd46cb86d51b323b0403691c689a30f8c1aa8dee80170d8c5eb83e3080e2fbc56084b71a7d000e5f380a317b6000c5ec8e0917e6085c0058b7317e23514033400383f6013c73483df09a22fcc200840717d22fbc03882ed158235ec08e8bd706c6)))) (q (q (q (ReplayFast.packedGroup 6 0xc5f3800b0f162f6c0fd800916e6066c7dd818717c6078c7878353070a2fc41e681e788a2048c5f741e380062f9c1a5878b00062f9c0058bf3030e2f8c00c8bdb03f600245b9819b1f7611445f68bef0246078c5f8837b0799078e0018be705ea0fdc561851b03bb096c5f0418780062f9c1fb801900122dcc005878b17b6066c799809517ba2fc41c28f0f0a1a079c6c38be51afe00a43228e8524e900660018be700122dcc005878b17b6066c561845117da2fbc1f283f307d62fac5f98be905b2006417a8d8906f608645ee8d6b1afe191493a8ebd00422f948ad8f7f1a25000e0c3878b17b6000c5f5818b001607ec0048b7303363eec60b863283630fd40f3418b8a2a062a0c3c3e9030e2fa20c5c51305b22fca0c3c00317d600245b98d89182e000c5f5800b0f162f6c0fd800916e6066c7dd903317e60b6410c851317ba361c34e8d7f0df2191419f800524e9000e19c800b0f162f6c0048b730336085c0018bf3030e3b9c5ee41878f162f6c0a683e300122dcc1b0800b0f162f6c0fd819b03061a746bf864524ea001474c401b804e068402b864d0d724982005ca1503162fac5ef818700160f9c1f08bf317d2084c8a3400b8362002c5ee820100de00245b9818b17d639a45ef801b00960b8c6cc41b197c22f7c73d8e0a830f002c5ee814d040200245b98be103162fac7348bdf030e012c05483df08060ff42028bef17d22fcc942806f0cc21aa41a4400b80122dcc00581970c2d002e0c58beb1cd22f7c0c3801b17c2002c70881b107be100c1fe840517b22fbc5f48bf3029201c410492850f01002e5f0818b17d639a45ef81870036002c5f8800916e6012c5ee806f0402361c34b8d6f03c6077405583df080619849428bee83bb2f7403c87c103ba2fa20f1cbdd00de39a40048b730096084c1088bf317c6382c93d41dd8a3a2fcc2b287c2836314c45ef418b97be002c5f8818707ee07745ed818b1c222f740a682d917e6006c11f82390422070c5f187e50d2a1a646c9872922e206c45f48bd517e611cc3b841dd841e14847cf418b80162fc40c383f7070a0b645f98e1117ba4a5476183ad003608bc1dd83c717d22f941f6856505d60e841718700830f006c0058bf115862f9c0c581dd05b22fcc0f18187084e4a541a18fb3075a0fc40048b73041a2f7411783bb078e2fa45f2856506b60e84709833c86870bb41748be903ce2f920c3c38b17ca0ba40048b7307162f940148bed06a60fc419e86f90c9e061a0f1c34300162fc40ee818b17ce00245b9836717d2079c5f2835b17ce002c5f8818b03ba0d9c5f481e717ca0ba416c8bf307e2006c0048b7300960cf41b18d972512078c11f8be317ae083405b854a83cf0e2c8db41e383ba00245b98ac3032e08e45ec81e703c6131a1b3cbe70016077416c8bf307e2006c176835f067a1bc46c9823f047208340e18bdd029a45c21b1c3f11f5e463c0a68bd924c62f721afc00919e107760c581dd1c222f720eecbe7003600245b98beb03ba2fa46f686f71ade0d7c3f28bda86bf2f9c00d800916e62fac0ee8be91bda1bc437f818b00162fc472e877317e50d0e6bb8bda83bb2f9c5f583e300122dcc1b08e690316006c02581dd1c222f7411f8be104222f8c7058d61236907760c580791c062f6c5f381dd1d422fca171c6970fc907761f1800916e639a4025820903ba065c5ec8be105aa0b1c5eb8be3023614c45ee91b50d2e1da20c5cbe7015208fc6fd83df0036002c0048b730f162f6c6098bd7016e0d0c5f5818b17e6101c20082e317de2fa46cb80711eaa3fc45f1418b80122dcc10481dd032e2f645f081d9058e2f74705865d0c7a062a1a1c00916e6304c5eb80b707be02a4053804b05b238841fa8e1517e62fbc5f4811d00e20d0a0eec00916e639a40ee42e380122dcc16c8401251a2faa117cac305a22f82116c3611a9d006e3c58bdb0a1a002c5f8801b1c3e2fcc28a8be7045a3c3c1178beb1d86344c1fb8239252a3ac2117c01b20ba002c5f8801b1c3e2fcc3c58bdb0a2a2f9c286822d1e1e2fa40048b7317ba08bc5f28e93015208fa117c56508120fb4014836d18ae3ea4274855a845b1e2c5ed800b17e2006c70f8bf304120e145f5822d1c2211445ee8bef00de0b8a116c40307fa2fbc5f4807105c5006e3c58bdb0a1a002c5f8800916e6006c743823b17e602a40fb8211041a14545ee8be71d262f94014822d0ab60d4478782e717d208bc5f58ec3252a15f41ed422f87da00245b98e6906da4942116c00b17e200245b98353070a2fac5f68e6907ce49e40c3cde92525006e3c58bdb001608cc0c38beb003608b45f3822f17ba01bc1008deb05c72fb40048b7324fe493a117c3471c2108b600d800b0f162f6c11981870a1a2fc428a8c3917e62fbc117822d24f90a8e0138281a3f6015a117cbeb07c60d4c73481c300162fc40048b7309d205bc5ec84ff03b22f945ee82e900de3fc45f190091ea9006e005878b17b608cc2868bf10aba006c5f3851518722fcc116cff12136165a0b7c1970292009c6a7816f0d22193200dc00b0a1a1e2c5ed818717d63c3c00d8403045a10145f9422d97de2fa41f080711cd20ae40048b73009608247f88be30c22048c33082e30545006e00d80aa830f14345f882d917e614545f383f71c460e1400dc01b06a1002e50a800b0f72) (ReplayFast.packedGroup 6 0x66c7ab4a5b87d23f72512c3af1ca90b361bc82cc8a530f8c73a44c18a5238da1e5c4c10795285606a8e88941702bc8e449a1804647b24a5c3f51e2124ae0838e469223123423a48c98192482a439c3552015219e14a918090a7172476a48258b8e42b2411c0b91d91205e24791668f8f121c5194087810e41b23e2c0c51d991f0e1bf8e5a8f7b01146a94793816248aa3c5c0e901da011c87f4785838e47523c0c3f5236d0b3601381a51a9d0b0e16182cd0c191dde10c8edc8ee70d6492c42318462296c1b2835d06ae2f02118c2310ee60dc41b48bc68ee733a41bb8bbc846308c467547719fb2335a3b4c4930afa106c18f83d28ea71d4c095813111911d4e40b88528e8f11948398d568e0312b42469021214a11d236ac4e90ab11aee0c981d109c2141235bceb70dba371a359c4dd1f7e37e42954161831e0582278c73909aa13c2354c4931c951a962428f068c83037c320469d8b86417a34cc5811dd91a5e2e68fcc846308c467b469581c6121c08846919522161454a442b87f610aa330c16502ce270a32ec7950b9e128c63a8ead23e2041422982491efe3c3a32cc4d7078d190e2e38ef282b30564801463d8b8636e216ec2a905ba3dc2279c16909e518e6017830b237e0202279c5c90eba17dc39e86c7134213ca319c47f0b92422a0f3c1e70a59186e8a48a17060628e230bc61b18c116b607991a08b3f0c7c8fa42dd8c520b7c16e8b9b0c3d00661f680188b2318bc7ce454d87de12d419d888b08d1152e37886470676025c02a4539834a13b402c8fd1061d14c61f584b509350b3e06b82ce89c718dc2d684f0898f15dc2b98a86893f041423d4499818a104601f808e8017002c20885431295104629c8a8886bf05a41af825687bf00ec03243cd879a32a4645819717a50f365c98b9d034a31ca1e3c30720090e8e2d68d0886cf13742a8913486c716a42d284871de50d7e3cc84f486a3138c1a6852a8693028c2558f8f027a132a1a1c0df01c222b219cc33901be0384459433991d203744dd42e390e6219a16cc07907fe02aa0c2c18518122fec0e28c02854b242406e89ce853f17ec30482dc853b106c693423f979a2f443088bba8463296c1b68bc8845f0c747fc42178afe1422104c0bd0c85079e2df826883c70f9409186fc83bb02f4208418b821a1e120c2c185195e072464041858396071c63b4095817e3a4200cc2eb1e6d002e5128f45145d002606381db1e99000e001800916e6002c0688bd7003203e45f640198f162f6c0ee80950006002c0688bd7015a00245b9804b0032065c5ec8be104be2f8c08d82070dfa01bc5ee8f4903160ae40c241dd8006497c005418b8f162f6c0048b730032065c5ec800b03b208e200cc78b17b602546bf86d30006002c0688bd701aa2fac056800916e6012c00c87930c92062c15c81dd04de345c5f1811b23de081c93d82a50a1a2fcc30785a083bb1e2c5ed80951afe35ac5ee87230006002c0688bd701aa2fac056800916e63d245ec8ddb202a497c04c820917c62fcc8af861b0c1e2fbc0dcc4b7093d062e3c58bdb012a35fc6b58bdd0006002c0688bd701aa2fac0048b73104608d40c281b9028e060c5f680991a0106163c58bdb012a1b4c001800b01a22f5c13782a717c6046c14f4095942a1c643228003001603445eb80d517d602b40048b730032067c0cb8bf117b22f845f6837701f212e46f4910508d200845f28431202613fc5ee8dd904022f9c1f18e0704be382a00cc003001603445eb80d517d602b40048b7317da0ddc07c805a80172fb45ef878b17b607ec0048b730336000c056800b06ee0dec5f58f3d17e200645eb859f0d1a03e428691008017002c5f3845117de2fb40048b7317be1e2c5ed8003015a2094345870900322fac1f284b3082500660058be708a22fbc5f68bdf00122dcc00180ad01a62f5c07c811d096a04e45f082bb2505002e5ef878b17b607ec0048b730336002c3228d7d1afe0d7c00c818b030a003c19f4019801619146be835f17be1e2c5ed81fb00122dcc0cd8d7f17d60f8c19d800f0305002e0048b7317be1e2c5ed819b000602b404f8ac317da0d94731805717b200a40ee81551e5a2f92001c09517d600640018be70f162f6c005800916e611445f68bef06ee12cc41287090f79061e014836d1a9d025600c800317ce002c3c58bdb03f600245b9819b1f76012c1fb809505b21ee4055821917ba01bc0c38d990a9a19242868ebd1a262f920c3c09500062f9c1fb82d90f7202ac10f81e6812b000c5f383f700122dcc005878b17b6066c04a81e71e662f740c38d6d0e01061e0f1800317ce0fdc10b850d06a20b9c0c38be917e602540f38f3317ba159400c8e190741085e0c38be917e6000c5f383f703c602540f38f3317ba15943c58bdb0032002c0048b730336361c34a86ff084e0eb41d14095830e2fa4038821700161e2c5ed81fb1f76061c5f4807100122dcc00c8bf300062f9c1fb819b0cb202545f8850d0b3e2fb210bc01900161e2c5ed81fb00122dcc0cd8fbb0c7102560c38be900e22fcc0018be707ee0064005878b17b607ec0048b7303363eec28880950c72079e0f38be283c7061c5f4807117e6000c5f383f70032002c3c58bdb03f600245b9819b1f760d4c1c288250cb22fc435b87530a2202541188591053a2f8a0c3cbf30032)) (q (ReplayFast.packedGroup 6 0x9942e0452784ca149c2e0454584d2114481344418c0e134a1b1c7bd089d0c9624390d083af3fec0eb43138bae0c4c8ee40df81be0d8a189c3250a8a175c3dc86151b7211044a0920123e23c4c189915b1e69110619285450c2a175c6dc8deb12b61744415845f08823c6230ac3250a8a175c6dc89491056119430a89411a9a290c49b889b0aee38e478c4615864a15142eb882b129219fc78c45dd9b3a1852220c0e10bba28747bc876509da16dc2204e479f1e101c81543258bae47742eb8db9064a38861a58c669bd70d2c255845298cf128c2294c39831e14ba33fc47f21a119be14d8cfe864b0c9453b4537825e416433f86830cde1b8407e81a705810c964a688fb090630e44e183250a6e42fc07f887b08ca037409581110cfe35243378dea8a6f175c13643259c42173c29b85d71b7230e412487b918ce0a9c134818f091a3ca400f83250891319e47d89c3129a27ec097887b0282119406e8c21182e36f40d18c669c6b17ac2f68a86987329dc47d85d71b72278c2f78e211386091461c84831a66037443d4e21a43623ec5328a331385190622f86409a8f124c26947d188be1f4266ec5c51edd303e1548291205647f478d4911a282187a39bc7370e9641aa252c911181e12944694c0f9a8e40dc29a89110c4a33742648a27134a24bc60784f2894b120c2528a209a8f26945178a271c4a46144974cdd8992391c4eb8a271442217446989a50906091406e8cd19c4a34ca607c56f1c4238d41498cf6981b351c30f413d814604f2605cc0f181a0ec41d78c0a981b33441da8c0c981f303c66e83b319a538f671e81ec9c8f148c4884093818e024a488ca171222289c51089a510ba132471286329c87124c7b34e3782520b02488c9111c6e18947e34e37945e38dc7d589109c6f234c51087c7134938d62bb8a0c9c4b15c45164e218af225ca360c12901ba1b02488c9111783123c5e04e1f8532382a488c4c9142e283448884791442217431989a49c2b160469d4e139eba16a48754a29895a3e3a352c6a520b5286614c8276937b174c31e49118aee289a264c5ed145911e62458478883f286420f8a28894b123425386271f4a12947898911236e132223cc4a708f226f46c24e0b895a426a693c57d1a4d0c5e18b8fea9c13063c2964e0785d20c2a3e8c0e10fa1380e0ca8aa8888b117c06f8444986730cc5be8197185937ee2e784911c9537e62aa91a89be70f8c19d4d358aee135c69a4825823a04d216ec2910552448416e477b904a094c2d885b70ef537be2aa83230bc617f42244deb81fa069412b4de18b9e1ef26eec4e1029e14126edceb50d26124c7214cbd8aca32f26ecc0750155373e2fc8603099136fe5a38db99b72455c5138549129936e651791db12b136a65ed81f49b2b0bdc1ef4d8d932e08a45024d8b85260a226bdc565144935de11489949ad30f841d8840d1b7e020a187c43b00660c3a6a2c45712810bde01d805f0142358c6b4814f05ee147c29291bc85ef351417b8d769a8b00ec02f80a11ac6053c6a2817a9aef00ec02f80a11ac635a40a78527237935d62c0829c9adf24142b988dc9adb0f9c2094d698076053c02f809f1f1605ea6b0c48b0c56128c5f349bd8c4e26f26abc6090bf615bc15891072296187a657c04102f506ce5408a9b13a21f1c53a414d829a08040d94a09925628246574d4f8b92121c0718ff697bb41fc53e4a4397ba23742418a429a8b15444d14d1788020eaa17bc3892496148400e82f70142064a684c077205d34060368d8c85070a0c08244f589ae05a427a4cf78b9e39f2678c291051133ae07f80cb248133a619c881901c6211a66bd239000532be01280b701e6014a654c06f03f23662348c6911535320652d8e13233531de82c84831ded11162428307088a0f1a4bbc5790aee25da27ac53b09e931ce2e290da8d3718ec6c5869a98c3170c7f44c399a9a3d0a60bc2c11b9e1b6c2d58fc4982718843988497143d30262e9853f0bb5300e2a88ba891630a6c4584bfb94da15cc51c44bb8e5a1b6c09884bb1aa125fe26e8216897725fc25d48b1857e22c46d948338ae626ba40ec81d106623b406e89be97ef26ec22e89a497e7279c2b989da97e327a489c4bef809213fc6ec4bed80da0fac04e4beb815e3dca5f4c0ed23e203a23fbd1f10fed2f9e7d2813d099926f674e862090db4234424c0e110311a5624380e321e61a5240dc81b2216037c06e89bc903721b440d80e3109127664ec848311710a96152888697bb120424488f497b70a4c5ce8bdb052a0a4c3058bdc96ef30945bb81a7183d2f768fb8bdc97cb121c0718e6097bb2f9442a886b17ae213c444881917ba211a5f2c14101da0ce45f38be5184604c409588ca97cf2a044e089f913c223d40948a5e97cb0ce422c89df14ea23a44f889bb0256297a5f1c45920a92f867c58f8097bf29fc22c8a7297bb038c52f4bdb8c162f025ecc8c101c6266a4fbc87b0ae2220a101c2070406323243ac4dd0ab91d4e3a989f711e604a443a4bd790ee2154097881897ab29fc8298908979b3e8423a4bc7820e45a2096c11d025a02723c1c29b0f052f06082901e977b1e2c7854b9d820a31d25c9c0ff1df105762df815d20ae47a4296479382321e4a352c5770d4916b608c85ac96e702fc92a44a589161292562c3e7229d2b0e2438ee89583) (ReplayFast.packedGroup 6 0xe8e2d283a283730f940dc48ad817e22b209bc0bf026d384e1a48ef49bef15448974de78aa23e1a1a4c4df069136de2e48db682bf17240af4de38bda3da2271c5c509c536060258d809b0b0f849284539804e14e2199c40506652d961f88b649a8b029c8d14cf9824246b235dc20f0d750e8e2f883a28a63047429842cf81ee0b3a67bc0bd23a1025608e8094837304740dc48c787de378a0a5c19702950a36146801e915b0f8c73b4137823a04da126d225049920564638815026223ba408c811115932462be850498bf39341d581051ca52136426904685070a0c85b48bf808e0cd2442ca6523ca23ea233c45b08ce21aa320c5af0bda29c448386411109213607485ef0b4a16bc2f688bf13ba19044264bf181d2411a257ce81095e3c72154c2a912212f361918f1281bf170c06f90f6975317ec2ff81ec8483200c78487fc83cb07941204a87a0a229b2535c2fd22a128f651e88ab090a22a251ec4870912269a4c4c98911ce121446d4989890e122451b45498a92262251cd12f1f0e08746d549578bd6255a51ac48911f5288e51188e909062982511c47f090e23d24d9d1531381262651c848911d1257e6de844c923b17bc2f6891c91b323644af497ba14a06f41cc488194d6117c440495f946a2392432c95f10c925a64bd8481131123b689989b3090a26a2462c8c511da121447048c5890e122451e48c3918a121c24288c291b3121c24288d891bb028409f4893808a007a448c575150d21c6449848711210d8e24583629067283424488d2894f160467b4283894e0a0c80e46a989ba1aa23e8c53f1c251526243848511b914fe2d7843c8a4f17bc2f6896886c7129c5e68d8486930c6491041939eb6064a189c8711f7d04ee8c6813b052a0b8215ac8331395057677885c081d303a40ae912312310576293912501d30c4c1b180e90a920d8c0ae87b90a7e3a346c282b51a060d242cd46b39d1a361415a859a8a7f15246a286b30a7e379a2a4c3630a4f0c4c3dc853509ba0d2c7df818f1f1644b48de839886c7149c18987b90a920d3c26e8535225a140c64883628d530ca4910454982ba0c4c2a48ba901c2117c85c908d144612147469237099e0ac43e886a913b515264a08549142d2ea6415854910b91aa62e6857d0d520a5e5ed82968cdf266c4e8866f133d11062fd8440938b092478f49a38afe34e24becead214a319a1a8c8830aea20e217bc9c5229a29820aec15d05ee124418985cd0f7248fc8f885271e26137418d916485ef0d4429f82f714d214fc4e3887f08be33e217bc3510a920574189897d0afe268c2a4815d06260bdc50b885d146225cc22f80e121d125f61a883130a9205744be89a385ee26924bec3130a6a13741a8854902ba25f417bc53506960bdc4d18fbf083237da4beca1710ba28c422f80e10ba225f21a8c35112322504415845f01c2165c70280ed18bd25f6873850486a30c4c29a84dd1752396c4be850106a2446a4bece5b17520c4c26e87b90a6a2fc47c0804912f9396e72d9125128246c444d4ba986261ee429a912d17520d9c18a915b1dc1224e499848911252246242889097532ea472dc92f08b625025d4c3130a6a2ea42be856f224a24dc4ad8941090a432a5fcc01d17f1351672d8d451291396e29f82e29c1315fc5f84a079b7a3c020aec31302ba149c50380e986461124780860701d1379e5348cf9a3622402503c15d0d6614fc53d8901138e1f1c53446b3940e1aca4abc5ed12ad2fe600b8d5f0afe396a549c0a11d99064e0c9820f03d928ce2e98a928d671acc4a04a07940e14fc534847f14f5281e4a4847f1281254e67c89128d67252448c8a33113516a605080a90851149e293892f0a7e28aa293c5490a7a254a0aec3131c120bdc0ae43518076017c6ca8da70a590bde26e87b90a6a0d2c7df818f1f160bdc283415d82ba0c4c29a84dd18e205cc2bf89e90f720d448ba801e86a30574189853509ba31c40b9857f0a0617343dc8351063245920aec31309ba17343dc815d1abe149c2d483638b9a1ee429a85030c0e0d8a293c15d1abe0c4c26e85cd0f72149c2d4c04922c9149e18985270b3b13742a2c5cd2181149e0ae831309ba14d491085450a0615bc89285c307ae18dc6a4816322223b820aec3130f7214d4896815d069f0c6c72e415d862614d40ae86b308a5057618984dd0a6a14142be8545225a175c42f834d069e0cc40218527062613742e685350a0a44b417e856f1dc2092412c815d07ae14b4875859d0b52084c5fc45459cc2281a293c34f0626137429a85271bce099c2964527862614d426e85050afa42942e686070a4e151423a4e618a9224d649a89409cbb13741968e3897f341245fc8f5d1309382618984dd0f7214d4704857f17e214d426e8c7102e615fc28189e90f72108c18c801e9c1314d41898e5d1c12423c2148da7225d39761fb83fb1345382629a84230afa2ea426e9221009205d47048da70855396e3dc85351f163bc4281497d82ea37747c340e981d201143dc85350a1614141968ef08a4b0f7c8bf850a86a31734198897d0a4a0d42438cd9507312196438845710c93956245860c946b122451a4e53a32a0ffc726c48d093d24d623f84851269392e01c844e9c73173c8b242f785ee0e5a6f5c2691b3b0abc0554a1d97b607ca33fc1ed195e07c2292c5250c2b))) (q (q (ReplayFast.packedGroup 6 0x1702205c5cd012605bc26e85d704da3d3c23390c10472102a293cead214a0bc41d58265217912a67a786a5208e214c3d88526887b3d3c254843c84ef177c3b287110d963a3485b829901fe276c13b87d08a7f14fc2cc9046887b177c3b287111dd210f2434c16518f11ec60b2891c8d4b23b44ae8999208d06360c681928c8302d46b445d9856209320b7cbbd02dd14fe2e1853f0eca17642d28f6c8a7f1c4429f45998bde17b44ee416f8f6203a42cc85f502dd16664be88d7137a16942d885ed139621a47f944a9a08e16942ec87651dbe29547488a70827b04f425442b781520ada196c6291221024e049832d05560ab4049864106460cb415385988c830cb415582a712fa03a435286410bbe17442e98a510eca240c5478e531391190646b8640909b176c6d98a32865b024c8a2832d0f6325f417b432d92fa235c04985cd065a1374601856f21822132196c97d065a18a48158e4711ae49b42cd88dd04320b8478d82951b350cb64be80e9065a235c5fd82b5236221b2196c32d0b4a2e72352c3d70d4a152444046a597f60ad422f8ce917e63554444464187ae05bc76f436181c635ba199c2950afe1734352432d8a922e747cd8640855b37dc51c83671b4e017a049cbbd012508d6196831b10f108ce72690ff05e2317a049c5d7012625f442f40938f623bd426e8093046a085c76682330afe0a540f9807704f7137410b90691c7108ce049857f052a3bd426e82170f6208d476681f30466173489490c1038105be5fd82b51de6434440c40939dea13743d880e90b9a175c5218f5f01260d3c84c86070bbe1d9435f85230b82113c12180d904a609ea049c7b11dea290c5d9809320560ab42e684dd218245e407484e9047603340768bb50666147c6748e3d186230fc5c18c59186e314c0e4836102dd290e77a84dd0b9a43047a780e907ae290c60a8ef50f623d7c1a78f12982b173477a84dd21820f5c7a780e917392ed60768cbb1912305462e81c9101d2e762a49046926b44a419882ef214e415c8f48532881703a45da893508152a4e5da89348f633bd426e85cd173a15fc14a81ed03ea085c3d88043152638e618d8e38952744a419890a715252e7677a84dd0b9a43045ce8795069e16662cc844c973b173477a84dd21823d3c5ce88d7109905861258160973b173477a84dd21822e7277acbbd1de93bde15391729deb03a42eb80ed0aba33a462e47d192ba26bc4dd84850fa13bce0718f91209e1762774c5af208d3b9e22b8e5c9487290c8234cbf8aa244b2642c0cd03e92ed66428bb5034232fa490c57f03e916662cc8c5e88171a7482385ef124109ee52188b3135e27044d288470bbe102c095827a9c7b03b4674800288c3270423089a494ab170c3998f9b0bda29524b0c60b03e910f621e89611f3629d229fc53f0e6506367ad818d1c792a4e4338a93038139ee444845f14e9119e73d846708be285a51cc55114721a9a759cf5b226d366e7a7884c81bf117c06f46a58c5e3952222c44508be169c35249d9891611da45ec8bd13b135de6bb8958937b26f48234cdba1260f72627ccdb12a9261e62789871d6645524dec9bd05c52136074884c829b366c0a64ed5807a34a48e14ed1913a24e403e89149aef35dc50147378e6e3f9a764cfb508de188274fc3191cf916560aa8e9e83cb01040f242ad8c520ab42ca4ec7858e244269ac3071a69261e4c38a769d872a542b88a889d8314d46d54a4b844642c220fca4b083d25de4bb8a569a17260c51d807d11d505fe685817f0c3d08b6013822c9857335c6154881937a1a744404ebd8b4e36aa759c9870af2115c4c049db93b612144ef4eaf82520442104c3f30411313e6278994930f15e44c34ea78716134a750c39107b93a7653a8e99a0fa29b26adc5a71ab5299e90c81ec94973a645338301060a292a74cc303060a28ea430c8610aee21ea6d5c5c5213d315e53a845715012f7e5ef888692ef0c1c539457b92ee262c2bd8a48989f15e454444a98952132a5d8cbb11f1131360e4899496f701f489d4b7998ae313c626483b96f206545bd48319062260c22e883a99b715c44a64bc7978e2e52667cdab145932f665e85110a26336a65ecc970a1e328a5e3cc9706c2326a5e2cc6f17fa07246464bb1978a066c5d84bc5995632f466141d983b244725dfcba1178a15945df4bb381aa3a9a5d6cbc717660de41b58bac97672edc1b68cd48ee31dc46678fe117650bee2df82fa9d2716048034daba10228c230bc6171b56132a670c40b14ad333e66783551759334e66d8ca30a26339a5e3cce117660dcc66948799de238e22d9cc07178e36c2216c46110f210b467d44e38bb61d943b3873909c5110e2d984429d230c042644e8980ee01cc0f94e879b462e5232ecd4d0cba3c4a2b3c32b003d004678485671da608140084bb197622ee42b28b9e9d0b15d44b14b93943e2e4c82c4283850617024fac5ed13e939f62be8fe523e939ee233885c9cef01140bc4e75857a264240bc57d0632205a736c7fb02261eda734c12910a1398e0f9909703e939866748c209cbb120c8234e5b8bda411a674cce9067221aa50dd0e30e650d6e1ad8bb69083129450d4811908220424fac575242923d607f905890a3232c09888f4902b205484e885113e935160548d449ca7172490f4d6d818235b23c2c0af0f09) (ReplayFast.packedGroup 6 0x120c312848d142e11644d291890d7e28a425d89ec891b269423dc24511b6288426488d3090603746d886c5091a1a0c87a80ff232a11ec1ff88e119a2289a470d11921fd236e69188db04d627b246dc8db08f228c246dc9a510ba0a6c36088d284131c4435f91e5090e082246cc2530b6e435a46bc0dd218a38da46acc9101251eb63d689fa919b05cc0b8801e918b05548d546d586aa19543758d9705d21344186850d0da9230e17987bc83330664768485190a204ac73489f89177153c63848b98b9205947fb48a98afa41ba430c62f0b9a218244ac5c91fed22060768c2090f30f841d7877c905f21e44178229107121f64c0822913e121e6114885490e3371c4b940a9815237c23b0c0670ec2032c8dd486d9b4a321403348678bf6178428548618afa3412429c04b009e2eba41fc4071c6520b664b83ef193d20860748758903f018468e8e4a900b1ee403c8077203620123d6c94d0452262a0b0c1b702c11e667ad916d05110d261a4870193d2007c0b98e128b3315fc00a81730116219a2bcc1410af2166216dc62905b508d611a90fe8c7f0ca473e45a78b9e438488445998b2e171c74e8afc8af3171c2e48811133915de2e385c9137513c618c832b22b513be149828a89c703fc50c44ab9306038c45344a982d24282233c22912c5059e0b38d831225059e0b3816b123111160018cd7039630ea1a6c34d103e05a441642dba0560aac723891124da237416d42e58bf61824172443d8b8a121469a440b84920a4c159c2b3056224421b1ca7f19c228ba1a6c16b10410bee1a682fa869f41ec4e54321a41e381a18ec0cf07b90c0e04583211ae90b8e6e589a0855b157c5b5401d803a41da141c177074509de4598487137508ce18e8f12842f15e44b141af8d4a0d3a06fc1af09561fdc04980e901be28fc34e870108cd06be074809301be23644da81af0fa211120d7c09301be236425489c280230e7400840df977a06bc07480df11ae08cc10b85ed0ae231cc82391850fa210ec4994217842e236a119c8a9134e272c4d485ed0ae23b9a10bca370f8e290206fc23301be11e446240df846606bc074809301be085c13b8fab11c1085e0d780df01d2024c10b82779e8646143e880e31265085e46d8571042e31ca06fc8a9134e272c2f6857101be20fa119c1af01d208cc2fa843d147908ce6d987650e221afc34e8571139628dc10488da842f22e445488d50bde1f4421d90468413038c12b84ef209906be10b82090aee06bc24084890506438c8c28894835f08242bb80e909c60bf410b81af0562092422482330bfa3b22119c5cf0562092422485fd0c16303210bc1af0412085c7d588d6842f085c0748577230a06bc104860f09c60c1c1568fab127e17b46db82e2842f28f42bb80e904ee138a104c1af049215dc07482330912085c2d3820901d2241c6d9876509e240fa10bc21710e108ce07482330aee214a119c0e9081603a42bb869d230a138c1838944835f08cc0d7830308f2235a181c30301d215dc8c281af0c1e138c18382ad0b3236dc83a893c835f0c0c1d18233035d082668385d10fee291a0d7c57701d20d8c8c28861230e12242428989118a22ec3d687af0ba2352c14d88b1035e3fbc3ac863f023a08221b1c57711861a744ea88cd13e62804901879923110c0e07489cb133221b4181836308f2438a1b1c0e906c50c0e3078577147a31cc31e82ad0ba641d4181486d8466102a1b1c5a718e50a0e2e7836305050b8e83a80e905c6411a430c577230a03a427187d105fa0364226857701d2138c183869d1289214e27185a785fa43fa205c577147a1a7420584e38b86138c2d385a51edd1a9635289c290833ab47878c668fa331842d285b11fe511164e189bb116626bc2228846855b13a4156416189ca058209dc09f02750c4e2a883128f6304845f646d9817e1b623cac2eb1b091dc660790be8a730dcc29c401b8172006a1d1ca2907451a962bb89ae8a7f116c7794527a30e244a263c16513150e8e07483a288cf293471a8a7911fe131c72e846510f90e8e2938467074614fc8c2895a8a7f15dc52c452788ce024c54544ab81263d0a233c3a301263d0c23384ab230a24da255d1850d3a122444d4467949228d423344a990c2434453244678ba217ac7a1863c887b4614438869c88170c1c4df43a393a2024c2eb8f19139636cc3b285c3135e487c459434f87463af431e430393560c1c4db42ad860e0c0c4204277860e26ea10bd21d147905fe913833a82df272c0b48950812705bc04982770b9a13748348217063605fa13bc27702de137404982170afe300c2e68bdb2252398c021893514cd09de2ce816e812705bc04982658f2a0d3c87f417f8f2a4592049c16f04ee300c30486070bf61544132809301d2175c11c826d190e3304877817f19660714156883509562f9a156c5d7012609b4074816f081609de233809304ca05bc26e82770a12182407482ad11ae05bc26e85cd05050ab62eb826d21de25f425442778bae024c136816f0472099426e80e90b9a45fc1568a9321820bf413b42ad82de03a426e85cd05fa3d3c860853e84cb05bc15682648817154467142658126175c0b780e908ce13742e6823904da10f420588d70b823ab485282650a66369c200842700ce1dc47e18927090a24a2205c16f0b9a13748bf840b0a4e)) (q (ReplayFast.packedGroup 6 0x326c0618b95126232841668c6f03be350a498cca30202035464d85351796325401483af030e0bac512830d03421cda493c10101aa326c056840d07622ff40638d3f191d247606a8c9b193e0f9428d8bfd0186031c0628c8f12222e5463480d51936040405688ff00961c243828649012a000402a49118202035469f8c9a8a3701ac06a8c9b193e0f9408080ad0146028404f851b18d2032c7078b95191e012c01187bf19320bd448e8d0103c6318c64989112502015a488cb950046323c08080d5193602b404f8ac11f86249c50586470c9e194c38780831ada2442493cb17193a1ef407b8c34923b008c08080d5193602b4322870500ae10346b68ac112230ed46518bcb19291efe5ca80230096323c03580d519360f9408080ad01420ec4320840d1c02070c0e387051f86323468081e31e8e318c1428c928a37327c08e806b01aa326c1f280ad013a049408080d5013e2c5c0258b95019a146c1c4805d09961efc8f387ef868a354a28dc4cb0fdd040606a8c9b01462c5c1a98c9d06d20d741ba8c95192e328417781010a35049e4988c988203035464d8c9d06d232541bb8b95007a0d7464b82ef013e456a06ac0ad01aa03240678bfd172a008c0938ca31222040402a8beb0d4645ba080c1271946033c5ca81010d463272481c17919191a8e1b8837b06ca32546508bcb192d040632386530c8a1a8c0678b9501922ff401180d318d2035464780ad162e040404c811d0236046464f8c9318c604147a8847304de32340418c991e560ecc6378903192910762288c968203192c34686470ca619143398911019e2e540698c6901922ff406a8c8f015a028420e8c35021a3ffc65681330f0a31bc0e182bb191a3d1c0a88c9304de3c840808c62883b327432386530c8a35f448881271946033c5ca80c917fa008c0698c6901aa323c056891d083a325c49483ad046a25ec1c58c95233e327c498807f1c7e1e140e1892692630424497c47318c524a67b0863b0386071c493cc6f112f1ddc646441d824e328c06780d505ea107444b85e7109632840748930883b0bd40938ca3083a345a48ec6470ca6033c5ca80c917fa03546478c9923f6325c11a838506fe212c64a83b31d763f4c31d81c3038e13a46378e77191924460678b9501a631a447fc0f91939049e64e88ff192a035464781ff019e2e5402580c917fa008c03580d318d202b41b88de90c8a049c64f83f3023a1bf2093c0ad01aa033c0648bfd01a631a447f8c95172a008c1b88de9024e191c3298c8f0142244463181090f0a01fc64681c31db9244632386530c8a23fc64a80d5191e033c5ca804b01922ff4011806b01a631a4056891119ee324c04183b3120d020e04181c71ea23232488c3ed120f11cc64c41278c9a1ae432386530c92323c0ff8b9500963f0c637863b1c7e072c1d9810904563264631812713ca11cc1f98c9e91ff035464781ff019e2e5402580c917fa008c03580d318d202b458b88ff192e0fc464e83651bd21914323864d19ee1bf432986b91926240c6378e3f0396049c7e1822a9207027c13181551e5923fe22880cf172a034c6348c9d01aa323c0ff804b01922ff403580ad193e12d41f9811d013923d6382901691db2ba430646dd8dba3ada470d07510bd02a61e680a9170d236e4288bd68ef704bc37186850582292c84145c78b8e1dea46bcd5b19b9110e38a844291a717242f68de30b6a34ca448c0b71af116862d0806690e3147c10e8d6290bb09b4623483382d2353a222c44518551fc60378e82895712ac4b2471182ee2c4c264c4c923c114965c3895889df43cc87a44c98992477c87889648993253c8ef898c894b22444c7447b8bae3a7c049427b9dc62b0a11ac23511a505762e6815c84d706ac2b64235934a11ec11a8a2f04d6037c0b188330b86132413d82dd8bee434c31e427b84d628342b98a2c84d708d451787f104d6289c16e8a17090e038c3e38a21092611ec7b38a311b661d9435f8711209a095c17e827a88f708d40748a2e85bb09ac87c8a2684f7058c73e426b846a28bc27484a5146203a46d984c90eca08245de8a16846b09ac469827b046a289c42e89a501ba04a449782bf02d2431213dc235144e132413d89d7134a24bc0b482dd142e38946a788d285bb08d451389a5125e05a485484d5046a289c2648a2d1c4a29142fe847d1d82178a13dc27b14620a6c135c5e513d908d642e89a505ba28842f289ed026209ac3f88235142e0384076814118410b76691826b84f628c44d2826b13da217416e89d7053611ec12288db142e2884070914285bb0b7426e90de891b059486242dd84d627b442e892f134a0b744b9822902ca235c46942dd8afe172c5ed82dd144218ac72a42dd8afe09ec5188a2b0baa09ac4f6885d134a17242e5813105ba17845168ccf09b63df44eb82491dda11f412f8d8b0356378c2b9848f14190b762bf852517b609ec5188a2b0baa09ac4f6892f0b961fc42cb8ccf1efa275c1248eb30b820f3426f88cc84f709ec4d240a9815249b213dc48d13ae0b744f68fab04f50b7613582dc84f72174510827b01ba234a13dc625091a275c49784bb142e09ec09882570d8a1afc34186db10e213bc47a88d284f7092415884a50fe2058c0b28973052609ec76c44bb88fe038422c84bb11b31afc38888d8891b217446988db1442) (ReplayFast.packedGroup 6 0x402f4099876a18e2044c8ff172a000464e80f51c5e30d2042c00100cd020e07b8c9c8003000406a8c9b0106021463184770c0e182c247808917fa04240858c69186a032c0688c8f013201140238fc318de07d464a81cb076a243204cc083010a318c0448bfd021630d4000919501e102260008085232a318c04180c518d2041c89e8c34810b05fc042408381aa326c0008c9f0112049c63480d10196030c5fe8001193e02b404c851b0f7e325c0418c98815b02b406a8c9b0202000464f83e509361ca43858412824f021409382631925049e0008c9f01aa326c09381370576323c0668b950cce3272093c001193e047406a8c9b096e0f943438723093a183c3088da71945030e06a8c9b0002327c1f28085018e03146478c69096e04741318c93057604dc49986868003035464d8127192a00040618b95240e19146be85290839030e20e8127192a030c5fe802f01aa326c1da85290de21bfc32981b88003049c64a808501aa326c2288c9707c63274131900d192600045fe412781aa326c09383e30839054e074846c824f049c1318084824f021405180a1013e324c0008bfd024e31a40658e0f191e07f40a9811f18c605fe124810482a72e540118c8f00d6021408080ad1bca2b047e181531e5d049e6498127172a00f40938b95019a323c0fe800117fa01ac042810101aa326c04f8451192e456c02782e702fd049e08d800117fa01ac042810101aa326c056804b0046327425c80f91bd2191432586fd0d1a080c3c98c63050e0412000c10101aa326c05680c3018e03145ca8c8f18d20aec08d8c9d024e00040c34127897203e46cf8de8810b035464d812717fa021464a822d162e0f9c1f08ca319320efc7d6422d824e2ff464e82cd172a031463480f901aa326c25c9247010a32541668b95013e2c5c0128027186a230c6374187809633dc47a4085993a0b345ca812717fa031463480f9010a11440c34127993a021406a8c9b045a3254093900d0839049e17a809f014602840938c691c1e323c1668b950202162a116c2f5013e028c050812718d2383c64782cd172a0404116858b9ec2070c0e581c718de3b7464642f387c23262116c2f5013e028c04280a1024e31a470782cd172a327406a8c9b162e03dc61a845105e61ef41168c9685eb021406a8c9b075a0ec41da8c9923663252093c2cd172a008c64e80850202035464d84b91bd203e4323864b0c9e194c346870f0f26318c09383b1120d049e08080d5193602b4040840d07c2049a166c2cd192e114404242cd81862ff464e808501aa326c1668c9505ea0eb41d891b319310bd606a8c9b07c6032c6348c9d010a040445687090e0e365c37f86531cae06e60618bfd019606e463442cd819631a40618bfd01aa326c1da8d11115908b66478c6f045a372c31d4225920e318a0dcc0ad0102296c093418781862e5464b8101015a00a402a864501aa326c6be8528810b035464d8c9f0112021204acc9f011312cc64e408581aa326c64f83e50202061c64b808917fa021463480cb01a22e546478023010632641d887bf0c820894700408381962e5401180d1191e020c06a8c9b07ca04040568095081a38043838fc30ca61d5c0e181c7112d025606a8c9b01460eb41da911719290216035804f01aa326c08086d90106035464d83e5020202545ca80cd191e07f40fc8c93191a244438487071b2e194c042919b1931021606a8c9b015a02840dc863b18de054476e91e903860a14498808483730eb41da8d1705e2325204ac11d01aa326c1f280950e4e126a04ac0230202192445740839946020c64780d118d2013c08080d5193602543bc87090e0a0b34391858b03710b360808d970e910256634806b01aa326c08086d8810701ac02780d519360f9408080ad162e088c0ff8d6d0db21c24383870518d2192432981e31a02032c1168c9318c62e543df80231932020c1da88c5192902260c38c97193e022464f8c9905da0314634811d018e323c02780d519360f9408080ad012a32348048ca8812b326406380c301aa326c0508095045a077c76e422d972a3f0c1168c6e812b0bb406a8c9b07ca04047e74089818e323c06a8c9b07ca040405680890c8a193c6be870f012a10346b682e7075a345c6514089818e323c06a8c9b07ca04040448d3e812b040406a8c9b07ca0cea044c0c518d2013c06a8c9b07ca040438487051b2e022481480948113031c6478b1703fe328c7d680c7191e07e464681ff1946030c5ca80d50112326a0c3c0d51936327c1f2891d059a326417a889317fa030c0638b95191e07fc0fc8911194632343848d170c92022604483bf0eee32547e181869127327c06a8c9b07ca224c32a86570c921c3c4888c8f01a203344938b949127327c48e82cd19320bd404f8935172a03340658c8f18d207fc0fc8ca3191a345c1d6863b1ffa31bc61a8151112524d61668c9901aa326c1f28937191e034449a493785ea04040ff891119461c2468b8649075a26841128756926b026406a8c9b07ca249c32289338e46126a498c10918c5249e6348023020222ba166c0d519360f9408089270e121c1c32486eb0dfe194c1668c8f018e03440668bfd18d22e5401188af9bd23272166c0d5193607f40ff81f9192632341668bfd076218ec6378151115e3254024809f05de007a166cc8d01aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d4015835d01020ec464c80b5006212e45b9870b0d1a04d43c9811d18c60c8e2398c9e86432e546378031191e3f0c8ac4179800a30d408684b702f1049e1a98001064248f4093432186a60bc4000832108e20c8c3c08c9a864710241a980050106112c01e833086430d4c00083b7247a020a093cb95024e0d4c19083b701050c8678782f1000231d48ca84770f860cc41978607193601248dc809306c5049e1a98001193a0ddc64d83b708e631d42124121800a30d408580d70c8a191c33986530206001461a810b0002048408f8c9f19260ffc799903b024d078e0028c35020e035c0188c9d03c6393c5ca82f319290bd60028c3501ae046433b810285e70bc401e838d2001078e0028c350cce327c2288c9706ca16b20c3c0bd0de502761fa84b100f200040f18c691bb207dc04e8123030e324a04ecc9d00d60fd403c809d0166323c7d1903b1946324c30888c7037a325204ec3ef009e02720f1c06b07de013c0028c350062000408e80b1021a35e40fb8d8883bf001461a84b10216001461a80d707de33e2017d2071bbe21e2002c005005e3c4c076405b805237a2002c00518ce00ba002c0470002001417a8b94800b00bc0028c9b06fe348c077805b21f2078a02dc37f07ee00042134005800a2ff40118c9d005e12c4018924707ca128c64f4005993a00c40008d65082223241df83ad193632641f08321172a02ec1bb82f30e121c1c32486ff23ae015402d8c6f000a26e40ef83a110962f2c5d84321808e000417ac38300c50bce4648c9b0002104464e802f096202ec1bb8224845b0efc64c83e100620d4c1c18381172a328405d82250e121c1432486fd00b607dc1168fde859b0dc464e42639a1e2e52112c3ad077e0bcc2064179815e00c450582250c96327c3468824824f32343c28c8e81eb0dfc7a5408399362e541bb8c9c807f282c0578e8a805f00fc1318001005e0ef4208402f805e2e540008e2e805f098c01f83f501ea00bc79c835317fa00c450586470ca600046378429075a3d8431d8bc51c22323a01fc083007e2ff2041c08319421ee40008e2f024e03d41cc8b95192a3264175826306a600c450580af076619147b08fd50dca070c27484ed18de01140bc8c8d038e00646478ca30426388a041c0011c5e2e5464c826301ea0d4c0188385192e00fc04140eb83ee02aa01fc03f01d50a1e5ca803100b2282c42588b713722ff2138c8c917f9020e0418bfc844b02fc0188a0b0c8e192c329868d1e761e4c112426384c6049c64a4263993a326c018800104e2327c25983e51c5e2e54903864f0e1e098c3be427185fa03d40008e2f161d098e00083ad076a10445fe422d9b7622da0f1c55f1b72328207ac12701ea325464e8b95027f0dc411a40eb805e03aa093c02f01dd03d6000918a805f00bc64e80f519360004093836906ea0ddc64a8ca1172a111c40f4127993a03d464d8127192e00bc0188451193e12cc42c4127993a03d464d8001027e327407a8c9b06ba00bc0188858805f03d409381e3192e35341a98c9d193610c4018800108222ff40178c95071e2e547de871f08d204fe25c813f18d100be294802f076a0c820f1c38121fd049e07a90ff0646049c35385e723ba3282093c12721fd051690383af05d63f2432340f581ea108c0a281e319320d4c64a82eb086200c42248e5917fa00bc1d9830b0dce1bb46be864f2336282c64b83871729078e07a800103c5051607a8001028a078e1fa8428828b05141c68b9506a603d400087c3192e32742188c9903c6327c1fc842883c70bb4018854d011231a424c8bfc8373222c2354145884603d600080f5192e0fdc87e40f59fd6327401883c9076e2ff464c8d0f172a02261b2808385da0fa47e78a0a806302246348083193603d401881379a8a4222018c031172a327407b8be9186903d60418c9b000203d420c8137028a01d40c3cd9d0209051663a80f4826f020c64d808918d203d4261826902fe276207ac08918d2000409f40318106326c0448c6901ea130c64f8c9d1a1e32540428391070e328464b919f0de21ba46e18e29186a00c463740f5811234ac63440ad9d6a3a4c3494083815a3694056808918d203d461a803f172a020c00080eb1e2604fa041c0ad011231a40008b17026e020c61a4137893236b41e783d1200d049e00086628203084c20080aa81eb020c5ca40ad800202b464a8663172a327407b91d318690146028823481ab051417b85e917bd030e17b8bde810302d46228080815b0004056835306da019c5ca40ad97fa0ed417e8409011231a405680d50186029473f80f51b81030e0448c6901862e541da810103863aa432b870f0efa12c47064101811231a473f8c9301862e5402583b5016a01ac00081010e0e1c1437f823b03ee083410986fd03c63234651811f193e35ec11241018efa12c409f40f5992601d403b80792446318c64683d504e21f7206ac0ad172a323c5fe80d5076a195438487570c762b140e181c718de225c65140d5972a19244d08fc3010636f461a40ad97fa0ed401780ad002600ec01c8c6f186a035465084ed01ea323c8f3863b0d1e1954007919081eb0ed4017808918d2030c07a86eb062210ec64e40f5876a02d40448c690e1210342588d2a81ab00040338389193a403464b40c58cda03f2061c3e707ca328c5cd8c9e815b) (ReplayFast.packedGroup 6 0x402983f91e663234092803f1932081400c8e7900ea01cc631889f17fa1e341d9877e803300fc64c8c8d0aca32540008c8f013a0e446928c6f1e4e1aac3818e19003102766468205007e32642b28c9d192a32841b7809d192e0e1c11a409d8ee6143c86c407f80a6098c64f8c9d00fe02161b2841c80ff02dc0028c35004a327c000805307f23ccc6468c9d1bd2191c32988c917fa043403f87850386323c1088ea480a732740028c350062326c25c8053172a00949234053801a2ff464e8c9b097202fc64f803f1932001461a8099010a325c0298c95075e03540724053993a326c0008c9f001a2ff40398d2f1946026405f84b9010a325c01f8c9905da0274650838f00a503961d79198813b02747924053801a014a04ecd970e122dca042c00100e634bc651803f1932100c04280ab1e6607dc1088c8d191e35b438687950e5632542c782ef070639ca04cc3531b45021601f800120323ccc7c440539b462ff2006c005186a0434006403f80a62ff401f8037013a327c0428c63193a001461a80310002023c1de83bf193632541b484b3087611a40028c3501ae00c438d8d731c9e041c072403f813a327c0298bfd193a0e745ca803f013202e464d8c8f077a2e2c0f28c9706ca001461a80311192037c64a843b0372467a072ce2b18d10276072805317fa039c0028c3507860f040428c6300022c5c04e8107200e31a204ec05317fa03940028c35013a3272073c005186a014c5fe80e5077e32541de8c9b1ff20eb40428c6301ae00040468005186a327421d803306d200c401b8041172a31bc90386470dd235cc188890f01cd03960728017226103960298bfd0002023a042c085064503563758709115902761df8c951ff210ec474408580a62ff41ce80851936026401b8c9d09660f9403c8005186a000475a83ad077e3254019843b06d2027420687091b2e1bac8cf830b192e0b9c1fe810522b637aa04ec08519360e7404c80bf013a31a204ccb95017600fa042c05317fa00041fa83bd011e005c1d54053810a31a40298c9f125e02146348005186a043400680d702320bd433481e30d1219d40814085993a01e40188085172a035464b8365141604841ce808501320c8a06ac39d010a026464f8b95193a24bc0578005186a042c1678375024e3252042c0e501aa0e1c04240e5992e0394030cc9d000a30d4018800100c200f464a844d2485039664b8c9d000a30d4018835301aa0bcc1c88c95194210ec0728c9f233e1bd438f80e908d503962618d2a81ab001461a800d0216318c04ec4731a6234ac2458efe80a70e7404c8005186a00ac64e8031000202c408e810d096a39c40068135075a0bcc3458c951b2e467c64b838700a502665ca80af007d014e1fe8426807f327464c8005186a2e540128031007e49c464d403f993a2e5400083f500a610a41fa8005186a00940188001162e0eb41de83b9076e0eec5fe8c9506e2015401f86450c8e043408586d30ca631a46318dd9028607dc15c82d3058a04146478c9304de24a409182a10c22328a029cc9d172a014c20d83b7027e3252029c4b1193a001461a8b95004a00c404c80530c8a192c391871f013a3cc464a409d89622e5424b8079000a30d40128031000206c43c08ca106fe325c4168b650936328c0918e1b192502665ca8001013206c43c0884b116e0dfc0f28c9717fa02740ef8c62813312c464e8005186a00940188c9506e210ec4714083800a30d4012803107ea0fdc64c8f3f192d02068fd805480f71244197400d80620264006804900f62e540408c8f0106212c44681c302a5020e0408c8f00f62e5404c800d009200c427f80830eb6070c0e38902810301ec041807b01ca070c5ca8099001a01240028c350102035c6318075000e326c05a802b0062000401f8a0b0762192464c8c0108e6054464f8c8d07ca05e46348101046e328c64981230fe101ee64d80990002003402480630706325c64e8d2906c631a2006c07b000231bc00681c3178a072c7a68c8e801b326c05a8005186a00ac03f86551b2e05f4650809901aa00f404080d718c601d400680310002018c6948353070631a464e8c97097239bc1f1833d0236047465e8c931a5e327a0bec0d50132000468e40d581aa03965ca803101061d6a040c0991936001461a802b006232741c082f1074202045ca803f14161d6c1d68647038635cc072843106420354024817d066213fc1cd4321800a30d401580311936026464e8381074202045ca803f075a42920a9c1c71ba2323206ac1c300f600041908f4d1789020604c80010b1a326c04c8c9d07020e840028c35005600c404080e50cca19ac339872101aa327c259846881ab001461a847318c624ac6758c688103326c1c0809905e202041d6803d08620cc41c780d51942326c64b83e3013232741c083a1016a00c420987090e3a054a06ac431193a000425884b901aa31a2040cc9b192e0f8c04c8c9d07020e840028c35005602021d0c35d024e325a1c0cc9d0132326c0028c35005600c40008c9907620e045ca83a106a648f21d0c0990062001461a802b1936327464c83b107022e540008ecb0b1a325a1c0c377007d026664d8c9501320da464e4099993632540188005186a327472f86550cd202d421d8e4f001a02621bac0790062282c23981218242318a1b1c3e3000a)) (q (ReplayFast.packedGroup 6 0x641a98005186a00940158001192a0dfc64d80bb00aa193c387803f235e3262000cc9d00320d4c0028c3500662e54012802b007e3264018843b028a326c1c280010c8e0a1a000c005186a327421d803100662e5401f8c9905d600ac00c802506a6051464d8385194214e463780010dd20c2c1d683b313de2ff200cc033172a006464a82cd0062001400c844d186a325464e843b10ad00660218c9b007e326401580371796328c1f68033172a32741bb804b193e12cc00c404b88a200aa021c02b00020fdc213802b007e0f142288474806f010c64d802b1a260fdc65087b9000a30d40198b95004a00fc64c80710062000422880370156327c0fb83eb0096324c09181e71f46323c42580b91b01012e01583f719421ee4019800718d200fc0008e1b1e6640ec7c4884b1259010e6508005186a00cc5ca8025005600fc64c803107c202ec1bc80550c9e1c3c2288095082500ce0038c69007e00be7568d2a8057325c0038c69007e32640028c35006200ac64d802f1a562e545e3802501760202017c02b1936001c6348c97007e32640008b17096200bc0198bfd016a0ec468c835300c100ce75a80ad079e376a017c02b193600fc64c8c9707d22e545e380188057001c634802b000a131461a844b19d100ae0038c69007e326464b82ed000a30d401880011a562e540128c9d01120d945fe919b0a96232437a86e9192a1c7c8cc843b075a11ac4f780de8033001c634803f1932001461a8031004a02ec0178055192a193c387840d075a00361d887c517f9001e0008019001a2ff40198c95000e0eb47664007803200345fe802b000e012c7434007800e006464d84b7017e00fc64c83eb023a01c40028c350062014c6cc865b1af2364c0838c6300fe00cc64a82ef000200640068bfd00663254021808d038601cc082801f049a09bc14281471b923232029c019001a2ff4039800103ee018c03f81ef194607fc0298c8e80ff006464d8c9700fe0d7464e407f807e32641768d97003237cc64d40638032001c64d84b7017e00fc64c87091a59014e0fb8019001a2ff40198c950086000458b820b040a324c6468f5303b60f441e782c3047900ce0158019001a2ff40038c9b096e00fc64c8031005e3a1a015c0070032326c25b80bf007e32641f58005186a0d4c0158c9500660bac1d7840d0e121bac8cb8c9c805700ac64b8019001a2ff40038c9b096e047401f8c9900e200041c18b95009608b4766402b86a600640068bfd000e326c25b80bf007e326400082ed005632546f98d970e12014a015c03f19320bb40038019193612dc05f83eb075e10343848d971be5006600c8c95000e32740028c35087612d4018802b0e32018c1a9846880c732740158719000a30d401f8c99000e006464a83eb087612d41758031000214c4234872506ae1bfc64b839f07ee3862015c03f1932001c3918530803300646878b950056318c03a8c9d016e012c01f8c99000e0fac08e80710062000425a808301d6224201bc37b193900ae5ca80b7000a30d40258019007e326400383eb023a01c40188a09125619e43398e2d0d0e07dc09982b9044e3a546474019800a30d40868270800f327c01f8c99000e0fa420e4007993a001c65180190d462e54015800d01322ff2015c0071946327400c86a3172a00ac6878c948057327400c8c9f06ae107200cc00719460064649811b193a327c01f8c9900e2001461a800100562e5401280b700fe0272015c007194600646498c9f000200dc031802b00ff34241014063993e013c20e4037817e02c405e8c9b17fa323c0398fa28057327c0038ca3080e0064649811b193a00fc64c8071000a30d401880011b32196c37e86eb0ca61a1c0158bfd00e600dc04783ad0156084c64782bb027212c425c8063193634341c68c9723323252015c11b000a30d4018810d001a32b40c381330386323c15c8a14800f0064649811b193a00fc64c8071000a30d41058007192a01fc5fe802b016200340428263013b012c04e4085993a327c06a8085172903561a98007192a000491e407f800e325464e807f01aa02645ca40d580020ddc1b28c9b192e0f2407a409d9ace37a203fc007192a0064649820b193a327c2288c97009e01fc4648c9a80ff00fc64c8071000202fc25c91eb0e1e014e1128ecc800f0064649820b0236327401f8c9900e2001461a80310876014c5ca807f000e02745fe809901aa0eb475a40d5807e32641758005186a00cc18586e70dca0e7a04ec3b31cc901fe01f8c9900e2327400c8c930236082c0298b95000a30d403f809917fa02c41d992110cb501fe01f8c9900e2327400c8c930236082c0298b95000a30d421d82fd193e01fc05f80b1017a326c5fe8c8f006e35740f48ca1013a1b9c6be8773192e0e1c68f83cb18de142c2278a12813b00fc64c82eb000a30d421d8033061e0c2c27683ad03ca31ba03fc03f193201c408d820b00a62e541758005186a10ec0198d990dd60c2c1d683b31d6a2ff2029c04b06e202dc6b3805a8033327464f803f1932001461a800100a60fe47998c8d00fe3254019843b05d600645ca837100b6191432386e50dd20c2c1d98bfd00e634bc1d28ca28033001461a8c9d00fe325421d8c9f007e326401880010032328c80c8d2f17fa01d41d98e6501ae318a00cc005186a01fc64a8033193e) (ReplayFast.packedGroup 6 0x270402689af1166246421680798256211a030c06113863c4c17e852313a217444e580e91a0d018602687d701263c4c77d831b1bc1013687c89c3092a173c07489cb208601344e88061133e38543b8902b12c6266c2c181ad02ce1cda03ac0ff05323eda026c04d0cba2702026c8b30906013482440738812205a031c8b30fae04bc72189c080c3018429189c080c322cc02a804d1a9a269402585430a7a14d44e186a9138d01563e987d50c1e189c31489c1133e015402680e90bbe1db43b787310dc622cc241812f143e164c25f82c1024607f41f280c11c5a1ca425040558bfa18a431389c1136622cc4cf80e90bbe1d943b6867d0e6233a45c9405388ce2462026c4b11a9a1182025c12f0b26177c14c8c130ed9010e05c8f27004e3732020ce9b08a500fe249908680730f7c436403382e60572018c561004b0a6c4104019906e210c0b28826801f05dc007898b138609b4012400f806200640bb8167001e00cc2af826d190d00ce4b18fcb0af600cc3b28fe301b208bc4c0803781c62292019c57b1b66176c2ef8997099e35344c3400f803200c4019816702ee08e401b899f08ce003a01bc0190062461a019c527123100c60748018804b08e43d68869129900660bb84c91aee08e4007c26d18f100368868a7c800700940068007000a17341a980010062006400780e917f200dc01c891b00662ffc5ba8d6b02aa35fc00f86450042011402c8f01000603844a14039801e009400080051bce03a454885130a22001c425819f175e2ee41a3926c806f00940068031001e2fe44668151037e350c8164033804a003401880071bce003c5fc88cd01d2001448a80011522144c2888033175e2e7c5dc8347038e49b45d14033801e009400080051bce03a454885130a2200340188bf9119a0d4c0198cb519620d1c936859719561acc16d8d76801f00640128001000e0d4c5db8037001e30440198cb28033003401885cd00823bc47049108801f00dc0038bb7004a379c0068031000213a41a981511ba63e2c6088cd5004626840ec8fd30c8a191c6608cdf1afe1ba40fd81890306003c18683ad214a408c00c4037801a17340aa8031001a00dc0b98eef1c1100de0128de700623e2c66a8007109600340ba82391bfa01149368f011892339c8158e9d0876338a019ce17134100c600380251bce00c400080770f7232cc1008bb700e63044057807518ca01e466f804d000a00cc00c8805203611443cd8ce319ca11943d84033814e02940128de70b3500c603c87b9014e01dc3e087ff109649b480d4025800e0d4c012850d0696214c018807500ee01cc03c87b918222edc6598cdf19b2319405791cb07d2365c1338ccd023e46d2018c025001a053c1a58f8b062500962e68615001a358c052814f1eb607440028eef008201140b98f01004a03a453989cf110e26540708003187a071c620402598923e0c407400d8b3e024c0028959004a0d9c2e684dd000a167c049800d197e0c548b2402f985e31040d08b7e804b00942cf8093000e00142e6802f0062165c1e69011006500c62568039047200c401b906680732e1c0ac8032805f160c348861d095a17ec3118505005e13848b68b86806700cc01c8bd30342322a01cc1a703462e4201bc629043a0aac8a0403399962eac0d28c82805f08e435d8e81058e22da012c0050b3e024c006800713d22f6c7e08c710afe0c9c18a84dd0326009401781ed018e256445b80310b061a4401b826c806322dc1e680a90b2e084c16b8ec6805f076c29240258afe27a45ed8c7109ba064c049803303e6398c1068959004a17643484025916e0f34054859705ae0aa2003c0050062167c0498007001b01dc039800d0afe2872006c7b900e601dc7af81850f95001e0068025064e34a401880050cc6033413680070bf618246e24025801a001413680310a16181c91f859f1f8202440028093197e18242fd850709c2137c006802500be38bc01c82c9007e40d4017403f8b7e0a2408282f88073206c01c8dfd238a0eac24f403985c23bdc15382ab088a04142cb86911832229a012c4e109be024c05080a3019e03340dd83ab012203b440d8b79088a25e2006c0310b3e024c00280250072141c2858cbf1f8213842fd9003201e45b414f861f001900e60128da50062167c0498005064e198c06680cb00661cbc01c82e51aee31e46558c4d180900e62828ddd1ddd00ce5ed8920804b3694018859f012600146f38033004a017c331850b1f82181c91f80391036000c61781991891009654880a10146033c066859b23ce009449c8383214a302a01bc4af20cd00c601d805f013e00c406785cd0fde0e4a018c03b00be027c77885cd062a017c04f91648057152431e4025806600668d38cd2801b1a446bb8cc2800b179c2f185fb000a1734003803b00be027c778825b0b81001e2858505064e198c04f8ef0800b00148d485e30bf6114c1cc8327063e0e6c2e683f90852027c7c58ef1239d001622885e30bfa11d41ce847701fe48b41a58345068e46a46f78a230bf618b481b85e70b9a098412d825f0b8213542708ef11f16165c1d588670e02021c3de81cf047202ac1108579035600144ab89530bee3bf434289471052226442290f4800b33a45c74001800e31a400283ad00023254015801906fe326c01f800d193100160188033172a))) (q (q (ReplayFast.packedGroup 6 0x1b40358ac30fa901ce03981150fb20454404815908f21e8c3e789c1022604bc34186e11dca382a08ac073101a0454404847902a627841588e0a82a72ef44048625022a05640a987db0fbe12ec3cb415382a6120c76d88090c4a172c149815482a7045403988090b961eec3d384790c4a0a4c3da815314463b6c0aaceed051611bc8554153a3f2129c0aa8eda822b04543d1815f02a61ebc070878e82a704540ad87a2822b01cc08a815302ea3c2c06c817882eb11e44e0815ba1ca057a0a9c11500da01ac0a984791382056c530415380e601b403587f902a61b443418ac30fb1054e0398174822b01cc08a880900da01bc089867b0d9240c413c82991c161f6208ac15900da01ac0a987a909061f3c81886d10d062b0c08a90e50fcd056e13d903081ab122c8434073900601cc0ac80d502b605f20c2c06d00de1f8c78287ea82fb01b403787cd1e0a1f3a0adc0d500e640c43f140d580e601c403786cf0ea23c2483888010faa1f8c3fe880900da01bc2bf91b902c6056a039c0d500e6200c149817d0fe620240c2807100de1edc3fd84890916412c34b87fc830b18ac3fd417d8bd605543f987b70ae601c403781130d021a143a8817c830715cc3f940d582b21faa039c1590fd6060c24b8809091e0a4c2c0908700e6288c18b80d480e701c403787b70ff6200c73680d5025e1a1482587350ffa01cc25e41839012123c1498581210e11d41d480d5901201a4038806f0f6e1fec4018e6d09061a0482587510ffa41c446680d481d703ac11a417d8ad6168c2fb417982be1f620bad0310fb1035606a880082bf1b3481841598bca20220aac48309021eaa0a9c7ed08f21fa20a3c5d701d2461c0634145908e36c44274119823227020a1cdd503e904fe12b80c68277059c4c541399d0a272a09ac4ad0c45044608889c081af173473540ad84a2031a04fc21d0b35001e1a580ad0aa2423c18a832701ae001c69b8f8b0d4e027c214413395c61832096c14f195d04ae1bb8234824f019c03280a324a504866d28df503e904760b490cc823336c44f04117986620ec0d0819b185104466d789e0821f1b7415e403f907216045ed803e821b121c071810b82d2095c1af84430d89041e0818846820b153c042410382d202a2080d0f9012503d639c81691fb503ae231845d14c1010e0d0804281cf046c0c340e58c5e04ea02dc37100b5035e2728c3881ab137445d40c78096273a05fd17d19b502f610f861681770d4c41840ad862632fa054c82b1232226c054892501ba02b2054c82b0bca02a205ac301046902b605682b91ac202a2056c89b057225240a080ad128203b45f140ad9136252424182b9028204a405e891f049202b412b86c50d7e1a0c36d90592106354407f82991f6a244c0af878b15b102b624185c9015a0b0436d86bf04a616c439980b512a902b605680bb122502f644d81290152297c3608e1f12b502ee24185c9049225542f680b51b42421463b40b5989e43e48d240ad8906072c0e681168153226c4ac891901ba02a44a080e9015a249409480b51292120c23285df0fa23dec83c8c170ede15bc0e6891f02c6244c149877a816b256405a87651b66176c267895a816b249444d891912b219f435f825704a636c40b182430b56247c06f85db1dd60eb43b782990dc60b040fe869b021e03fc7da800f046618fa056c9591136246406e80a9128203a4056895b014a35543b2891f0cfa42fc07f80b10fee2522058c0dd090643d2056c959113602a44a080e91f1e125c3a38523129102a644d8919064a2562042c4dd0b9a15fc04282491e69029e2e182dc814b03a46d9409d944614fc53040998c4a102a04acd8d12b50246417882a811f368c033917f0639023654d829b140500162aa8004800709b4001408b89261a62044c2931389021e07185c6810b45dc282408389be1422040c4c9160d00661a6801880c7121c7794061852607d45d4808b036e007a02ac0e90bb501362e689a2809701544e585ed00960ad4074804d137626bc24289b3208d01564e585ed00960ad4074804d137626bc242869d0c7a133c4e8404b809a26ec04280e91396123c030857d0b9a175c2e187d7009622cc03185911f3a270402a89d11f1a1d944fa896300f3123c1248f1b036a05742be80170656022c81e870119b621d2031c04d00c2012c13b89cb0bda03a424785cd0bae1f5c8238e850d32015431889d10492018c6c581b7036a105c40b828d0656022c6934063849203a44e582991dc21d52025c0e91396123c03085cd009a22cc13b80811d0a018c4e0807913a2015470a804b133d01e603189c1009a03a42ef8765116609dc33e848f1376174403c8db5092e11dc07f8ce90221018e4e5804d133603a42ef88b304ee0204742876f0dc6123c030857d0b9a1f4c3ea84b11a72267c03189d10cde1e0c45885870b1204b2031ce8d00c63b92040c9cb0bda2fc2030c9c31e2e020c11a8081138e42bc02689bb00c2021622f884680c31d9402689bb138601844e08f17010608d404089c709ae1ce41e389af0fae124c7b389d11d5a0e7476b89ca810701344dd845b0bbe1d9439c8f95139502060308e21138101fe14d899a80c301344dd847f08ae03a44e590431cb5013602689af00c2270424080df02c603a403f81af138501fe02680df00fe281c11a407f80c2) (ReplayFast.packedGroup 6 0x17342e782f1076e0cd2014c029003a2cfa05fc5cd0b9e0dfc6eb401d809200242e686050b9e18040bb801d1d7e0cd41e48142805300242e685cb165e2ab401481c9168e157c2ac838506a614345a08b45017e000493a81338c8a35f481240bf80122cbc05c86030c0a17e43008871017e2d2409983f101ee3ae20e4c009165e061e0d380a882d70dec1b88b5482972d4c1b98b6a819b00a40138b08817f011432f40978a5e477202fc5cb14ad004e0b588fc8013017c00981c90b7a061c0e9826905aa002428686030b9a16ec2e585cf0c0203342998453042620fc2af835303a2073c210809715da2b6c07c913d01de221c05bc0bf0745025e21085cf012e03b456e40978292065c0a58097016e399c57941cf95ee2c845a68b11016e081c0e741d18b9a3dac8c68176819b017c00485cd0b9647fa02fc1c90b7a061c0e9826905aa002430185bb0bf2172c2e78f850a5e1144266885f03a22daa009c1c90b7a061c0e9826905aa002430185f90b96173c009834b08a2418c266885f1571004e0c380090b7614cc2298213107e0754066805f002647620eac5cf157210840768aa083a7072416385cf01da48ea0c3c5cf04c2061c5838f392475061e0c385cd0b96058c2af82670c0a07242fc826105be034410785cb0b9e180411d8e89242e030c5a2418784c2180c2e686050bf2172c2e78601168e03a478c8a73110e03840c340818b9a172c0bb808083a317342dd85cb0a6a3e146dc41c98b7a172c0e48211041e45ea0e4cdc1001217342e5800f1d2a38ec0e181c90a1a172c2e78353069609b45678af116862d041f1887306822cfc378865301de32b492441c98abe36e40e940098b9a172c2ac8008828f17342e78865028e20d20c3c0ed026500262e685cb23ba075400481d7168e0b1c0e485f9231a061c0e841d78b9a172c38841d58b9a172c8ee81d384da2d1a0e8c5cb0b2e1a445b841cf8292065c6ff8ea2839b09845a340098b9e06e42e680e90b2e2dc474e81cd03b22c4c004816f00aa1d9439c874d0cb2073c4e581691c09073e26b81ab0c0618042c285710ad63e4c4e88a59073a0bf40b583db03b6265a0b7ca850b0a2a2a004c5cd150603a40ec8b130356173c0dc859716e23a74301860100aa1d9439c874d02de3e4c9018ed305fa293c1ce800907b507362e781b901d2165c5b88e9d153a07342e68a830b9e06e474e85cb00aa1d940638209120107360748b2d0b9e06e42e681cd0b0a158454589d100aa1d9439c806f015107362e68a8501d22a744e580550eca082448241c98c063d8a0e3c4c915b5021e2438086813b270404e88ee837f0a648bd40a78e6617c42f680a7139506e62eb81b188f228a40d7c0ed04da050446d8e60835b116c431415982b225aa0ccc5d7018e27dc8688a868327175c049807318e100360068457224d062622d8062830f1884203861e830b0fec36b40ad848602b20c1cd5f18bd05f60eb889482f3288c44a41758d7e17bc6d78a1a829b05343f240a781d2029a019c17903561674149857f0066024c2a284d502fa29c40ba80d5144629840c189cb11ce17245fd9214830729c45fd874d0e6615a42e489b70b0a26fa0bec0330126167404c81748067092469e803282f3092469e80331b160a4c2bf81ed1d1e07ca0baca3b14de418490f88ea82c3173479a41139a6616dc32140e7823607f4073868d0225057e0b8816082b72fec0318d6e82b315d44f34055977a03a42ef82f700aa03a46d9815880ab133c02a41599cf6177a053c0a70b4a16c435a406980d207720aac0691bc9054e0348634822701a471640f399aa0d6c66c40dd8ec2182c01c40d784ae17d4361873d00dd029607088d880fb01f40e481cb164901f658081c7160501e61aa823480e71564454855c80e3117411a406f8a7642d2036c9b1116a01f44b2406b91ba3b12034c80300d601a403980e901ba058c06f406b80d201cc07488031e121d3c3b3873b014a177c7c982fd1fd601ac23c87f908be1e82035c07100de288c8254069900601ac03980690e9e1d9c052880c80d301cc03482b900d601b440087fd101a02943b286cb0b3a0612036c07100de41c4406406b80da01bc03c87650d9601ac14c82b104f21f8a035c06b100201e43b2874d0d9619f403480f302aa035c2c1861f0c4e39b2079c06b100201e43b2874d0d5a19f403488030faa054c08984db0f92355c1498dfb1cd9035e038806f02b501ae03c87650ffa1b2c06b859d02b23b84125806b23d204d2035c07300d20ae42eb826d00d20ae4035806f17fe38c47208c6b187a36940798b9e81af137406b407980e603a402a85df0ba6200423c85d720ea2384132885a80d301a43fe87d5020601cc03487fd01d20374401406980f201a403980a500aa133c4064079815201a403987fb19f6302411a8007100101a63f587650e9a09040af87650e9a1afc356867d0faa200c0a987c900d2058c3db806d00e201ac0378ac304a2095c3fa85b501b215ac781818280d301cc2eb806900f2024a0a9c06b00de15d40a981d482bf1f8c3b286cb2062012c039415b89b615b20acc8472062213a0aac9cb20621f8206ecfe71e1a3c22039c1590fd6037403987c881bb03743ea815382ca02a206ec7d501ba045611480a881bb1edc035806f03a61abc6a4825701ba1e72089c7b70fea)) (q (ReplayFast.packedGroup 6 0x11c1bf853511a2015c00e8059954e00245558a9f0396180430281f50b9e172c07780df09562a8202bc04706fe2acc17680bf003a2a9c0048aab005a0d4c00d83ad07922a7c31d86551b2e3c948e58abf0a1a027a023c1cf0035010e004807d159a2b1c0e28aca806b481400d402d803614d42e685bb0b96025a00dc01b07ee02fa00dc05b003a17342e5801b16d62c441c280b30ab1006e05d805b06a6006c00e8009008e010c03b838b006a015c05b8069005a191402c8b0324ea2bfa02cc3530012032458a819700b100b60048d7d1afe02e4016809a817300245818aff1602066c6c340b786a602dc3228d7d1afe02e41a98009019a026e5998b1516620ba40cb809a819b0d4c016c1a1242600b48128b1880af007402d801b0176011c0218077071600d41a9805704ba01a405b86451afa2d048128b3e816f00246f48aef01922bb2034c0d31e65015e10d838b06a60024302860103da015c322806906a637a400486030b9a172c30080c915de3b3c26480b7001d03260d0919280af0024302860103da0e2c1a98d7d0172015c5939025165102e61a98b0b204a2c2202bcd7d06a6002402b8b33204a2cc202bc3530b9a172c0d080b903f2071402b864d0d7208ac15c800e80ef0d4c0048b3b16260e645ae81a10172009c02b86451afa472c0de8b608087011c05d805b06a6006c00e8009070a0dfc59d8b13006a068405c80570c8a191c6bf865324262c8c03b8b2d008613040668b710aca2d8203bc21b1626002459d86050c02055c03b80d301922bec0fa8ad51e4238fc0848aea80ef01dc05540cd80120e1459d897b17160eb431d8ad4808f016c1a9801d008e0dfc01a80bb070a2c4c0048b3b034202e402b86470ca6180c30285f90c0210844768e411626002459d85cd0c0a172c30081f515aa003c2648283075a18ea023c0bb00b60d4c00e80090c0618142fc8601019a2cec589839916ba068405c802708420a044768b61008e0722066c50d127502fe1fc84528177006c12f8aac80b700742e685cb0abe2af45898b6b017e02ea016c0091666484c58d401b80b6143400e816b005a0d4c00d8aa716262c2c1c58035161204cc034c009160649d457f802984c22c1a00dc02d06a605ac02d850d0012006c5558abd155e2acc1c5804f15620ba4034819500522aa2034c01b005a2af41c58ab100b605ac559800915560d4c28680691552103c909406995660e2c55882e9009e2abc1a9850d0053147c55f83f1067a365c229800915560fe4014806913ca2a9454f81911d9d00a61fc86030b9e180408d811f154a2a8c06984c308e610a4636913d07b5006e016835302d6016c28680090b9a18142fc85cb004e00a45998b5d1696068405c81fd00ae19143268d7f0d72484c58d851f16be006c0c58b2916b601dc10a8ec505c203345794029804e016c0b5802d01660d4c28680090b7605241c58b3b169e14bc86781a1017207f4014821d00ae048c069864516de35f416c91cb16c10526013805b02d600b405983530a1a00241cc81491662068405c80570c8a35f46bf92131632147c3a48b568247048c0aa414980120ba40a481d5032e2cbc1308b1483ab009c1a9850d001201643228d7d1afe0cf404d83f1162a147c59e405986a6002402b8059015e03dc7208ade82930ba401383530a1a068405c80570c8a35f419f40b386a614340048b6b15722ce45ac838b004e068405c8b5300ae0ba43228d7d1afe0cf41f88b6d0a3e2c8404dc149013500b60b5801d0b9a172c11a81d5055a08d400e80090b9a173c05d8aab155e2acc0fe804f06ae2ac419783b707920eb455a8a9f07d200b405981cb0ca2046c0918aa51a422aea05dc2350012173430285cb0b9e18041b8836516a22ccc19783c903ea2b440e580ba83ab2a9c5858365162105ae02d816b0b9a172c48b416b957a2dac1a580bf8c0618142fc8601046a05ac05f804703a31084476405b80b600742fc862112762dbc5a78123157a2c4c0138009167606840fe80b916d605545ae8d1302d6165c0e8415586ca0fbc0aa41d180122af459d8b13169e2dbc5b880b90342009c0fe818b82460fcc0aa414b83420b8c31d40af801202e40578acc80b7180c7b183f9003a00240c5803512762d5455e8b3b162602e40d0805b01a63484261842906a60eb402b86470ca61ba431d8ad512962d84175830b0c0618142fc860116d610ec72088ec80b7002449d8b3b157a007458981a101722d3c0c58b55006a173430285f90b962bec170805b0c9a1ae4066ce450386003a02dc05700b6052a01ac0cd156200d4553418b8b9a172c689818b0716155a0c5c01d00122af459d8b13169e2d7405c81a1004e00a46908ec509860d4c2d48057075a0f243238ad50ca618ea014cabd004e002459d81a103fa180c2e686050bf2173c3008afb023600a41f48b61241a0bc41db8ad5117e062c4764029957a002459d80b903a2055200ec01d005107461b28b6a833f00240cf819d155500a601485cd0b96477401481d1069614d41cc402983a2180c30285f90b9e1804014838503aa3ce447641d583a200a41c2915c80530744014839880d719fc0bb40298b96173401485591ed6074400486050bf209b412f82e12186130c03541d39572173c2108f39154107464678235039e2af40b5814a839f17342e58db88393) (ReplayFast.packedGroup 6 0x1ae004916480d30024776405f80123dfa02dc00905a101660048d3880af00247ce4047801234ea022c0090b81010e11a8503175a03cc26f84dd059500f68938732806b08d422d81b914e900b621880e102f100a62318234804715440424021860a08d200dc0a50cda03ea009c0090115002e052872c8013004c2dd801b0016008c1c485cb0b9a002430083910ab214cc6ca80210c0618146d283dd03ea003c14182610101008e30186050b9e03b430085f90b9a172c01191dd19d223b2011c01b135a002a010c0230026180c2fc85cb0b9e3b54061400b8b9a172c4678db90026002c92280230c0618142fc860103a1002e11a80230b9a172c0058021119e36e45aa836916cd002e00d8235004617342e588cf219e002c5ae835d16cd008e2e685cb0046157c011801b002617342dd85cb0712156429982611689008e2e58b6b0b9a477400d800916722dac00985bb0a5a365458881a30151006e00986010c0a006c2e6817700763afc0048da50285006e01184210036004c00485cd0c0a172c3008b11099236940fa40238b9e03b430080090c0a008c0fa801b0b9a172c0e340239b4a004a00dc01b0026008c06580090c06173430285cb0c0200a401680e902423694331826d05060f741c88b6a805b004c89f8022805300a400980351b9e00b437740358052004c0118e2900121814300814708a607d40f6840504323b3a016c0131ae2373a014c583092e00a407487888053002430286010026008c71480cb1a1207b42e78029005a38ac021402d837220f422f8984805300a400980231b862b9a014c013004638a40658d09092e00a42c1842114c500a600486050c0207b42e781b908422ce45888b2b038a20f44c280e112cd008e2e781b90b06008c24b802901d21e2440e40298052004c301860107be023c06f40298046125c2e781b90b06004c30186050bf2180401e8ae701d223b43c4839109a6315a011c013004635c401e80230052173c0dc8583001200b401a804516722bdc5b48b6301820f9457c8a6113820d0c07187b311f2039c67f40458b9e10ec57a8a60806b00f400986030c0a17e4300845301d20e24476402d805a00d42108ae4807b173c07640359c4e004a016c01316a60e3c0748b6a804700a42e780130b9a08d40d68023005a2d4c01e8dd708a500b62e781ad0b9a2d8c57c836b14c20c1404e40238046004a014c6030bf2133200dc01b168a172c2e780c28047033c2154021802617342e78fa68037006c30185f909a6004c06592568037004c2e685bb0b96006c1c88387168e025c009801b07222d1c3dc821d1a05006e2e685cb0abe172c2e68dbe802702a401080230036004c014802d03a6180400486050b9a05dc33f801503e2172c2e790a3034e066c58f8b230abe00d479c8add01ee2c8201ac3531646143401a8b19240e19146be84d106962c6a01ac5cf17de483458d8b1d1bda03c437c804515b900b60108601001218142e6801b005205dc33f801503e2008c28680130b96173c59b8aab164a2c54851819f1676157c1a98035166248249068b39166a00b46f680f10df22b7c022c64f22c500d6286800906962ccc26892670ded00b600485cf01ee3ce456f4021802600242e6802d02ee05446e981c31d7e01240228021166e2aac5668b3115be0ed41b68f6101ee2ce2010c0a9005a054475f8045009200842e681770386374c011801b0026172c01a81a703362c7c5648b1915ba2c8c75483b506da195c36a8f610e1e2c6c07b8ac50a3a2db201ac013005a374c05481511d7e012401085cd02ee070c011801b0b962adc5548a9f1562067c75483b5157a195c36a855f0e1e2acc1a98ac50a3a2afa016c01b015200a6014802d154e066c57f402d8342380a014c00915562c0c0cb8b148047006c00485cd0b9615648ee8abd16762c8c00ec19b0151006e00485cd0c0a172c300801b0ab247747ad8abd167600740118b1303da06844894023801217343028601029e01aa00ec5cd038605dc0048b3b16260714596401b8b9a172c00d802302ee00745538027818e02a40b384c6803b006c011801d0b9a05dc014401b803614840e64023804609845564023804609845a04023803a006c28680130012181430080350a3e2d9c8e68235072e008c0fa8b13241a009c064802d16c100d600e80130b9a16ec2e5852b0abe0e540118028805b38746f6402981520684014401d80120984597401b8026002430185cd0c02007459b802d004604b459883dd00362b32016c009003a2aac58181a50151008e024865e803b061c0098ab70c06173430080a903462a9c32f812d00920f7454f8ab100370ed4074805e8027011c009801b0a6a0e641a580348027004c00d8535008e0dfc46840138026016402b801d0036011c1bf802d00b60d4c00483ad082a0f24057802316662c0c0d282a2804702bc0d3806916162b1c011828080d3009c06486470ca618ec56888230a1a143c2cd8ad680b3015c0238353003a002402c83ad076e0f245868b3502962b4a02cc01b008e0dfc29a88d10027173c02b801d001218142e5860103ea03bc06f805916062b3456f8d0b00da004c2554059803a037c30080090c0a07d42e685cb00b2132456340598036069c00e80df0b963b4202bc01d00ae2ad490683b700b1016e29a85bb043a14ac90240578036)))) (q (q (q (ReplayFast.packedGroup 6 0xc53940318006460a017c0e11ec900ae0018a94803f000c4ca400f8afa0c64041400d82de2a0a003c2490089000e5de80af0006167400680031e3609241478291015e02a42eb8f5b01da33a4895800f01be001c2be84df1de2384c195855d091e392402d8061022e1a4c750400f8bae33a402a87650d7e058c09f40078bae01cc06f4003800601543b286bf015e03a4025801f001e06b422b82350222278408c8007049e462421a88f10ebe23ca00fc0550eca012c35f89df19d236c2007c0a9019202bc001800d00aa1d9402580e900c60f5c35f8a23001e15f44608daf22c2058c45282950b323a2400f8ef10325007e4bf84f100bd003e2e18d6f0e6500362eb80c9000602bc318800d0afe003c00f802500aa1d942e18733091e01a41eb401f8afe024c0b180550eca170c0ba80a708fa01a445e400f801a01543b286bf0bae032400180af018e00ac00789d30186007c4f8402b819202bc001800d001e175c06380550ede1b8c3b286cb0d7e007c04c802b0b66030c53a402b819202bc001800d001e033a00fc0c9015e000c006800f0bae031c218801f00622f6485c89e0801f175c06380bf0526003c059401f8366242a007c5f50bae43443188877086203a422b8e4902b500362eb8003003e031c007800d224e46c445285751209007e074801f00061a74012cbbd1445007e00180550eca1afc2eb80c9015e02a42e19115012a007c01a873308fa288c1ec8d4d065239f47fc8d5f0101007e88a80550eca170c0498163014e024c0b18969003e2962001c025015e43e40648003015e00ac88a80250152170c01780330eca1afc39980358b6217b44c9910f139900ce074884d0bbe423c01a402f805e1d9402a402f8be6445448591e514e900ae01280550eca1afc5de80c90bae000c074890b018e29d403180e308be00cc0a24025819201543b2800314b22a5c4e88e531215007e02a87650d5a2dec48540038006037c05785d7006e39f4195847b0202009401582390152019413680ed01763f0c017855d031e1e4400f4037815e000c06f857d063e0a7420d80cc800702bc00184fd0916128c23b817f0089000e01580af0bae00dc00b80490076000c01580af01d2175c11a8ead04da2eb402183bb216500de01280af1eea357c8ad815c805700940748db30eca1afc2f580af0152175c2e1802b013e1a740ac80c722c2030c6aa80370079027e01280ad013d026604c804a813f02bc04981830a9100ae01285d10bd602bc074829110c2024c7a7863d08fa01b4280895f0a91009605783330056012c01285f5013e4344427803181d236cc3b286cb0d7e462412289050062232a04fc0af009603a46d9876f0dc61d9436586bf0132027c0578bf321f2277a012c0af009600ac0748db30ede1b8c3b286cb0d7e009404c809f019f2ef44ef409f818616cc4f840999182030c47440258ba217ac074863d1b661d9436585c323ca241446588c11aaa301c0128d4b086e158c139402b815e02640258249052603a42ce802b013e1e642eb8033120a24042c281bf0eb100ce05782491a7a03a40c4823506060572015c0e91b661d9435f85d10bd6024c0b180cf046a2f34019802b0bae04fc1b080c6819f03a40258bbd013215240c48d6f0d3902b6056841b015e15f418f829d019b122c25184cb1dfe38c2056c48b015e175c056847b1cfa0cac05d84fb1ec601aa05dc0af09163d8c70940ad8bae02bc0b180e91b661d9435f8841015a3b82057c0af017e23ea057c0cf017602bc06480cc819f02bc07480bb21f61a7205dc0bf090602ec4be8a3e817702ec05f865d14ed033602a8767017e38d42e184a50c6d02ee07480bf019a033c069869d0175034e05f848711f5033e05f8a64819b43ec057c0af177a02fc05d40af819202fc71a80af017e23ec0748db30eca2ef40598885090e0662057c0bf13c602bc05f80e91b661d9435f85d711f6031c8c48db104fa2992057c0cd017e175c47d80af0f8e031a057c0bf015d033605f8a76806300c413a40c9977a06e2007c5d70b4e037c87c800e818736bc0b1810080e701cc46a40c1848e16e205fcbbd19d2012c02a876502063f8a05dc1b9151502de0718bf481670264057cbbd14c90266057829304922ef40598353017629a426d809914e603a402a81b90ba61d943b5876314ea3a743a6874519fa1d6478f8517053215cc640826b1b1502665de80bb016e29842f28098817715fc69e815f17c102de6fc859d177a29a4149824914e603a402a81b90eca1d8c53a8e9d0e9a33f43ac8f1f05322fec6c5876903560e7483840b3815e2ef42bf8293049202cc4f880b70b3a29a406a8a7301d201540dc87650ec629d474e867d0e9a33f43ac8f1f053217d44748fb701fe21ac6748eae816f02bc5de80b30bda34f405b810514c202664f880990b2e3a744358131017303b46748c26816f288c1498a7301d206e450890470c6239245fd40b3977a34f414982490bca29cc02a859d14521d943b18a690aba29d43a68cfd1e3e0d245fd409f8afe0a4c124809e815f2ef4536409f82e206dc88f8f1b031901662c0849300b102767f38f151519026e11883950469025e0a986f080f7181c4b040418c56351c03d91ba80130024020408f80121652045c0091c29020600487bc80fb002434c407780120b0a036c0090b21) (ReplayFast.packedGroup 6 0x293a05ec083099900fe048801918f9000601f80008023004406740418082000205dcdf9000102e600882b6816f037400040b39ab20002048c011012102c600887ac815f004443e40ad802220ba055c011052d029e008875281470044428409f80222f9a04cc011111d02560088d148127283c000408fa10e0002046d09b0001022e81b800081133e5c00040878bc20002041c62b0001020600889f080f300444654077802227ea03ac01110a901ce00889fe80db00444fe406b8a9e0002034c5530001018e008823880c30044491405f8aaa000202ec01112d9016e008896e80b300444fc40578022281202ac5e30001013600888da800b0014000404b80223a5a023c02911c901160148812808700a4474403d80e20084077403ba352000201bc02118e500d6008899e806700a4455403180220502015c071177500a6014802f144500a60158a65002200044f8800501da21ac6748129005e29840a08029184500ae0158a61137602a400091a90a6a12a4536402f800200446b0402b802212c44f8812f09d226ec0548169028203b46748ad9150e2252007c01119d2003a013c0e31091008e010810a803f348c000401781ca01e462d40118bca0002007c14111b62202004c0e1014a0312001c0ed184500065de8001036200f2000c60f0006000400f4003818e00ec019804b0bde000c5f2400788f2288a001c007006100060018000800f0204063808317b6003c2478697001200ec00380008013012c019826f0012023431880b7094603ca007c083018e001c01e80590086031c025803300e600ac001803b0b32462435e86c5091e33f4341800f0186435424b847701fe02c4066400f89ba3b8403584f107520bea004cbc10011001e23c800f000e0024247807d003d003e003800f01da033401980e1144617fc3148141014e2b6414580ff01020384089869508b20152007c0cd006603840048011002e278408c86bd0d92008c24784ad001e407a011c629035d005e00f8003035d0046004857d019a00cc0708459000e005c2478010802f03b40a080a7184500463148056800f00ec0668033144600240178083000e06ba007c4e30c41002600780090bde00c40638011006618cc0664011801e12c40638009019200c42f7824521ca34ca007c07300862ef401a8f668013002400f803a801300ec5de802b013e0a4c88381ab0562031c01880d311a6160c09a4007891e022a001c5e5217e3c6c0048bbd00060784003804708de3dc2001c5e5052648c45148002801317941538f1b036a0cb414992310492002400b800302e6023a004c5e5054e3c6c0da832d036e0a4c9188249000605740bd400780023c6c0db829324620924003816102f5001e0b180c702e6020404f80930201000e00080030916009a001c2490002031c0698293007a17ac015804b0086001c001800900620cdc06a87510f0e3c7c77080c2801315fc149848f001e1a5c0308077231a33c41d381b703b6159c7584007818e012c01585eb0ae22ef40198833015100060008081012600ac00185c501a6070c137804b00d2018c3ae86370ea2352438980c701b62ef405d803300ea2254826804302da0bf401080b305fe160420d849300220f4a000c0c7177a1724069802b012600cc00087330eea1e1c3a5804b007a353c043808902c60bf44bf80c2800300cc01880630096092402284dd0b2e025406681290172124c5de8027013e03b4066800100e22172000c01f177a009c04f80ed019a2f6c9188fab000e0abc681813d015609b4000805d1b4a35040658441017a36a40a18c4b02f6008c04a400181da311c5bf826701f2000461080d1003a3102003c01f0492362c0db8bdb246245ec00380230f31001e2518e21000e00242734027803e013407d862f00b22f6c5de80ed24623c6c15381b50146297419780af1b72157c628401f818e034c5de801f217e03fc066809f004e012c04184ef0085007e06380d30132007c02580a900c602b40b282570d861afc35886db16f60af46e38e37014e046c0978037010605f2024c12b171100de2f58479007900d6019809f018e012c02f803108fa182c2fe8607010e3d9417e8307016a00ec0018f81005617b469982430565009e013848b00da15bc23c80fb0126034c02d8049117200da013c02b091601b42b780fb0bda42fc07f8027020600d40638165003d00d60698035017e440a081c0c70203034c44a4027891601b42b7829101f621840018027020214d46dc91dd1e32106c53584f68203136400f87a5018d03ee13e85e5013d03de07480a881e703fc23b40f186a60cea077c37d046903a62a0823481cf151c11a40e586b208d206fc455046903562e492148147028c072407598ee01d485d40d381a6012c244805e81a7035432e80d281ab00cc243804a81a7010c241804a819f03b40a08815136a308a001c003151103360018886811b000c04640c98006237a061c003152102fe0018ed08177000c83240b3800625da057c003083d02b60018d76814f000c5ea409f8006206a04cc0030549025600186908127000c54c40838006444a040c0031d8501ce001880a80d3000c40340638006280a02fc00314ad016e001889c80ab000c47b404b80062422024c003114d010e0018a7e807b000c54d403b800627aa01bc003116900d6001891a8067)) (q (ReplayFast.packedGroup 6 0xc00c85350b8a13a40228015009200040598021006e1a944d7848511ad00de5de89bb0042000c29a84e9006e270424980bd092e18643c387391f26272a01bcbbd1376000c29a847f006d01265de802d008a266c4dd80350bd6000c29a84e90ab6271c2ea843d1efa26bc0928093102101165de89bb0bd6000c00c8535008a271c21e89af091e01f2022cbbd007726ec00180190a6a02cc01089cb04ee31ca01ccbbd137500b604689d0804701a400140178526000c02f857f00a201c401c859717a1003e5de8042800700ec5de8003001e018441c400f977a000c3cf808b1112005c007884701da00c40268ce9184a297c4278005010a03dc43f4017800601d2007c08b0006211c007801701c6222443d85eb04121b6c5de800300ea03b40548107007600c402682c11836088c04c40178006206200ac9d100fe00d2001cbbd0672000a009cbbd00c2203a001cbbd0026022c05489d1137600d4001899b002a01440388017218e45a200acbbd0116274401a829b0bd615dc01d8a23138204c46d080052085000e5de8013006a26ec00a803b138204c422c8002802f04c401d89c0802b00540098035011627440928001138e175400585dc802b2ef400a8013006a26ec05482991f6e03fc01d89c10262116407688b3006214dc6124015977a00ec511801313822ef404589d10bd600d42bb8963015204e4864401380762ef400b8081002a116451180130152008c03b81690e2e13ac02540238152013400280228013121c0948008802f2ef401d8a23002e010c00dc13108b2006a011cbbd01d6288c02880090085005e01d8015802a17ac00b8bbd015229845118013005a03ac0b4800514ed005e5de803b01522984511801701d601440268008803b039c0114017807600148228a7c802b2ef400a803b1446022c0548a751502116409880a500121b6c4ba886f034e012200ac08b00ad004e08985af0b623dda007cbbd0089003623380348017005c00785850a6a272c05480730c1e220c286805f001a05a40098fe304ae1b6c361873d013a17d47a18d4d14da002c0178bdc802716144e5860f110614340708bbd1d39003e6c785851396003c00b85350a1a183c03980a913220144114816503521a7c35086bf0dbe095c4ba80d901c22f7477d8e9c801f14343078d910a1a005c0098015001e16140548bbd0039003e2868017002600542c280a900a201540078f5b1b1601cc14d89e6802b006403280671b4a0f7c8318015014207ac03d8fb9038209fc34b808880ab016428a80551731016600985850a1a160c02a823f179245ac5de9095108a2e0a02acbbd00e2143474c401380aa161400b80a90532272c00c85350a1a183c2f580731106279c02c805f001a05a40878991177a29b4070843d1fc602fc36d8013014e0afa02ccbbd110601444e58073053229b407080591322123473a405981c201c400c850d01120a4c2bf803901da2e0a02ac5850532272c03988830d82241200bc055177a1614286834f0152220c0288a6d01c203a42868017024e020a00bca6d110601c4054805101c203a402c8017010703b45c24055800a0152005c083026211640058fd680ab2ef405480550b0a1434307800d14da0d3c01d888302d203845ee8fe30262116436d872d1fae020e3088d5080ab02a403a808300aa14340938bbd01020154038805101d22f3a041cbbd01020154074803500ea0384028807100b22f3c00bd17f1f321bbc00b8c5080b32f247cc8c5480ab00d45de803b00b201d4040845901c2001403b853b02d2012e64480499e723172015c00500e100764418a6d00a200aa007c259001d0066043800e80032ef4007800101060154034913f00d6143419780a30136148400c804b011e007404880631a3608340e190a500922e845df814c809304ac6798cb7009233b2048cba502563312047cca502562e5a00ec01900aa01a489f806b00020cbc00e80a9032a2e3402a806900d60004197913f00323ce46748b808097006402a8069227e020c0358001065e026c2908bc3194e012c054819b198d012e007805500d244fc000806b065e028c00c8cf50106026c2908ca70a1a088c0318d1b1972070c8528cef009315940a6401980aa01ac034809f000302a40188bbd00aa01a489f80ed0096018400c880f015e000200cc031092600642c080ab011d00de4e58037138500fe01488a08033003c02a8069177a020c89f806b010e00c4076804b00c2004c0bb880f0176018c0488019007e012463f409f8c36292405a8a648107003c02a8069013e108c2628082813f003c02a8069026e124c041cd21010e027a02ac055010600c205dc0a9015f01445c18b7d00e202ba051c0690a3a061404d408d801e097c256808c813330945bb8c1f1b2a067460e406181da070c67480610132028c0318115015202ec0bb80c3185902ee0e180bb00a22df46d1806500ce0f7c2228015014206ea051c09900c233a407681150386018c01880a3183d026642381c319d202a4030822901da018c5708819005205940e183511a9d018603a8ce9038603b401a802f00c2059412b86c50ce2026402880eb014603f204cc031000a05dc0518c1a80c300bc01880ed19d2020404c806108b2308a05cc0b91ca1030e330813a803f36ac27984d7138d003e00f8bbd001d02fe5298a590b0a) (ReplayFast.packedGroup 4 0x34009801700de13d47f385f105fe0c2421982570d7a2a5c2ea80c10015005e003811d015100560b480d68027003429d81691fc6135c00984f51fce0bfc1848f9104ae1b1438a843f085e2a5c005c7870e86002c30985170a320fbc0278181012e03c2009c73f0e821c543638254801b14ec26b802106bd001e05480070006007c03589c6800f001c00680051385003600989c108f2003400589d0801b2ef40168013138211e42868037000e000c4e189bb001a15fc42380b700a2005c5e880b9002a2eea016c013138211e4286803713a2002c4238051005a02548318bd0805b33242d08ba6802700b401c84b10a1a00d430785d50016211c0988f7d13362ef44238037006603b401880170026308a01cc0390a1a00ee2ad80028073001400f40378006007c5de805f17ee211a00fc9c3000f2ef401d8039006e085c03184e902ee00d40298003003214d406189d118fe2c1423c80071382007c05980de80772ef401c8037042e018c2748177006a014c00180190a6a17ac0618c7f00760004059802101be13e463d89c108fa0cbc02083b71d5500ee5de8003006a00dc029806309d205dc0618c7f12c617ac01c8217003214d42ad89c7003e1adc23e8a23087204947538c7a806f2ef40168037001600ec4e34037977a26ec016860f0bd6))) (q (q (ReplayFast.packedGroup 3 0x840868078801f01b4005c00f0022002c47d400f802220640078bbd000a01c4021400f977a02a400180130afe001400880071032014400a80b701da2e0c070800e802b2ef400280ed001e33a400a4011977a03b4014800b000e005c43d802f14ee11640084017977a00a40718016801301c40044017800a00bc00ac031009a308c06f807110ed004e0548bbd00c2016c4528bbd0026001401f8063000e038c076801512e2310a00ac005015a00ac0044013977a001c00588a300ba02c403180ed106e00bc018923480130144004400b8016003a006c0190005002e0038027000e02a400a853b02d23f8c26b85c9011a) (ReplayFast.packedGroup 2 0x405485490021003647d8bbd008e001c007800d015100065de8001008e003c00380a911f60036004887a800300ec0068bbd0026001c00080a91a8e102402180030a6a008408680f50df62064028803c80272ef451180a900232ef40218bbd000e33a400e400f800e01dc054800f00062ef4040853500d2)) (q (ReplayFast.packedGroup 1 0x14012800701c2006a002c00b10fd000e00280018002000c035800b10fe0004001806b000e02a4005806d001a0024480400d977a29a2000cbbd001a) (ReplayFast.packedGroup 0 0x2008c017800b001a002c53d8003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27342 : (runProg 6 (evenMask 217) (s27342,get4 s27342 0) p27342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h75 h78 h84 h90 h91 h107 h108 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27342 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4699 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1141 7),(R Z5649 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6978 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z269,(R Z4897 u76 76),Z269,Z269⟩,⟨Z1484,(R (R Z5851 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u62 Z2362 62),Z7520,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3455⟩,⟨⟨Z620,(R (R (R Z5048 u56 56) u78 78) u120 120),Z620,Z620⟩,⟨Z1723,Z6354,Z1723,Z1723⟩,Z2605,Z3665⟩,⟨⟨Z921,(R (R Z5274 u56 56) u120 120),Z921,Z921⟩,⟨Z1847,Z6740,Z1847,Z1847⟩,(R u126 Z2818 126),Z3879⟩⟩,⟨⟨⟨Z35,(R (R (R Z4752 u76 76) u84 84) u90 90),Z35,Z35⟩,⟨Z1177,(R (R Z5690 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2074,(R Z7072 u28 28),Z2074,Z2074⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4927 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1577,Z5958,Z1577,Z1577⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7595 u28 28),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R Z5114 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z6434 u108 108),Z1751,Z1751⟩,Z2649,Z3732⟩,⟨⟨Z982,(R Z5353 u90 90),Z982,Z982⟩,⟨Z1894,Z6821,Z1894,Z1894⟩,(R Z2877 u117 117),(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4792 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5734 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2160,(R Z7118 u28 28),Z2160,Z2160⟩,Z3337⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6029,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z7695 u28 28),Z2482,Z2482⟩,Z3566⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R Z1790 u43 43),(R Z6542 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2676,Z3783⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1959,Z6858,Z1959,Z1959⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z5771 u56 56) u120 120),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2259,(R Z7297 u28 28),Z2259,Z2259⟩,Z3388⟩,⟨⟨Z456,(R Z5011 u78 78),Z456,Z456⟩,⟨Z1656,Z6127,Z1656,Z1656⟩,⟨(R u121 Z2542 121),(R Z7761 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩,⟨⟨Z859,(R (R Z5204 u90 90) u117 117),Z859,Z859⟩,⟨Z1825,Z6666,Z1825,Z1825⟩,Z2723,Z3854⟩,⟨⟨Z1109,(R (R Z5569 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R Z6891 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3115,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4723 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1148 7),Z5656,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6990,Z2030,Z2030⟩,(R u126 Z3208 126)⟩,⟨⟨Z289,(R (R (R Z4902 u56 56) u76 76) u120 120),Z289,Z289⟩,⟨(R Z1495 u125 125),(R (R Z5860 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2368 62),(R Z7562 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3470⟩,⟨⟨Z654,(R (R (R Z5054 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨Z1732,Z6370,Z1732,Z1732⟩,Z2611,Z3691⟩,⟨⟨(R Z942 u27 27),Z5297,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1854,Z6795,Z1854,Z1854⟩,Z2840,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5696,Z1193,Z1193⟩,⟨(R Z2080 u120 120),Z7082,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4941 u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1583,Z5978,Z1583,Z1583⟩,⟨(R u107 Z2432 107),Z7632,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3524⟩,⟨⟨Z770,(R Z5128 u84 84),Z770,Z770⟩,⟨Z1755,Z6466,Z1755,Z1755⟩,Z2658,Z3754⟩,⟨⟨(R Z996 u28 28),(R Z5366 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u109 Z1902 109),Z6837,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z2940 57),(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4797 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5740 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2183 u105 105) u108 108),(R Z7135 u28 28),(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,Z3353⟩,⟨⟨(R u71 Z364 71),(R (R Z4987 u78 78) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1638,Z6050,Z1638,Z1638⟩,⟨(R Z2501 u108 108),(R Z7729 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z6566 u28 28),Z1797,Z1797⟩,Z2686,Z3800⟩,⟨⟨Z1082,(R Z5411 u90 90),Z1082,Z1082⟩,⟨Z1963,(R Z6865 u108 108),Z1963,Z1963⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4864 u76 76) u117 117),Z194,Z194⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5780 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2264 u43 43),(R Z7413 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3415⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7798,Z2560,Z2560⟩,Z3633⟩,⟨⟨Z879,(R Z5231 u117 117),Z879,Z879⟩,⟨Z1829,(R Z6690 u108 108),Z1829,Z1829⟩,Z2741,Z3861⟩,⟨⟨Z1118,(R Z5583 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3123 u108 108),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),(R Z6999 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3231⟩,⟨⟨Z296,(R (R Z4910 u78 78) u84 84),Z296,Z296⟩,⟨(R u126 Z1530 126),(R (R Z5866 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),Z7586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3495⟩,⟨⟨(R Z675 u30 30),(R Z5067 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1738,(R Z6386 u108 108),Z1738,Z1738⟩,Z2620,Z3708⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1863,Z6805,Z1863,Z1863⟩,(R Z2850 u56 56),(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4772 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1207 u56 56),(R (R Z5706 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,(R Z7091 u108 108),Z2136,Z2136⟩,(R Z3315 u120 120)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4948 u78 78) u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2454,(R Z7645 u28 28),Z2454,Z2454⟩,Z3531⟩,⟨⟨Z777,(R Z5136 u84 84),Z777,Z777⟩,⟨Z1760,Z6502,Z1760,Z1760⟩,(R Z2664 u123 123),Z3762⟩,⟨⟨Z1044,(R Z5371 u90 90),Z1044,Z1044⟩,⟨Z1928,(R Z6842 u28 28),Z1928,Z1928⟩,(R u57 Z2944 57),(R Z4084 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4832 u76 76),Z161,Z161⟩,⟨(R (R Z1310 u28 28) u30 30),Z5746,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z7150,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3372⟩,⟨⟨(R u71 Z368 71),(R Z4996 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1643,Z6074,Z1643,Z1643⟩,⟨(R Z2505 u108 108),(R Z7742 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3595⟩,⟨⟨(R u65 Z843 65),(R (R Z5183 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u67 67),Z6602,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2695,Z3806⟩,⟨⟨Z1095,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨Z1969,(R Z6880 u108 108),Z1969,Z1969⟩,(R u57 Z3019 57),(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,(R Z5785 u117 117),Z1461,Z1461⟩,⟨(R u109 Z2330 109),Z7499,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3437⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z5037 u78 78),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z6310 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R Z7808 u108 108),Z2581,Z2581⟩,Z3644⟩,⟨⟨Z897,Z5248,Z897,Z897⟩,⟨Z1833,Z6710,Z1833,Z1833⟩,(R u62 Z2777 62),Z3866⟩,⟨⟨Z1126,(R (R Z5614 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z6899,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3181 62),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),Z5670,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z7067,Z2061,Z2061⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4917 u78 78) u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1553,(R Z5871 u117 117),Z1553,Z1553⟩,⟨Z2411,(R Z7591 u28 28),Z2411,Z2411⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z6418,Z1744,Z1744⟩,Z2635,Z3725⟩,⟨⟨Z974,(R (R Z5336 u90 90) u117 117),Z974,Z974⟩,⟨(R Z1868 u108 108),(R Z6814 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2873 u117 117) u120 120),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5714 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2147,Z7105,Z2147,Z2147⟩,Z3322⟩,⟨⟨(R u7 Z340 7),(R Z4968 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,(R Z6014 u108 108),Z1606,Z1606⟩,⟨Z2472,(R Z7663 u108 108),Z2472,Z2472⟩,Z3550⟩,⟨⟨Z783,(R Z5146 u84 84),Z783,Z783⟩,⟨Z1765,(R Z6518 u108 108),Z1765,Z1765⟩,Z2669,Z3776⟩,⟨⟨Z1070,(R (R Z5378 u90 90) u117 117),Z1070,Z1070⟩,⟨Z1952,(R Z6847 u28 28),Z1952,Z1952⟩,(R u57 Z2948 57),(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z4842 u76 76),Z165,Z165⟩,⟨(R u91 Z1369 91),(R (R Z5751 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2255,(R Z7163 u108 108),Z2255,Z2255⟩,Z3382⟩,⟨⟨Z440,(R Z5006 u78 78),Z440,Z440⟩,⟨Z1652,Z6111,Z1652,Z1652⟩,⟨(R u57 Z2512 57),(R Z7752 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z6638 u108 108),Z1821,Z1821⟩,(R (R Z2714 u84 84) u120 120),Z3825⟩,⟨⟨Z1103,Z5535,Z1103,Z1103⟩,⟨Z1974,Z6887,Z1974,Z1974⟩,(R Z3092 u64 64),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1471 u30 30),Z5842,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7512 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3446⟩,⟨⟨Z564,(R Z5041 u78 78),Z564,Z564⟩,⟨(R u65 Z1704 65),Z6338,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2586,Z3651⟩,⟨⟨(R Z913 u84 84),Z5266,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,Z6734,Z1837,Z1837⟩,(R u62 Z2790 62),Z3875⟩,⟨⟨(R u7 Z1132 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6955 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3200 126),Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6980,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z270,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z270,Z270⟩,⟨Z1485,(R (R Z5854 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2364 62),Z7521,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩,⟨⟨(R Z621 u45 45),(R Z5050 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1724,Z6358,Z1724,Z1724⟩,Z2607,Z3670⟩,⟨⟨(R Z938 u27 27),Z5275,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1848,(R Z6744 u108 108),Z1848,Z1848⟩,Z2825,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4755 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,Z5691,Z1182,Z1182⟩,⟨(R Z2077 u120 120),(R Z7078 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z4931 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1578 u27 27),Z5966,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z7596 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R Z5120 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z6442,Z1752,Z1752⟩,Z2651,Z3750⟩,⟨⟨Z983,(R Z5357 u90 90),Z983,Z983⟩,⟨(R Z1895 u45 45),(R Z6829 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u57 Z2935 57),(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4793 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z5735 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2161,(R Z7124 u108 108),Z2161,Z2161⟩,Z3341⟩,⟨⟨(R u71 Z361 71),(R Z4980 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1634,Z6030,Z1634,Z1634⟩,⟨Z2489,(R Z7696 u28 28),Z2489,Z2489⟩,Z3568⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5155 u84 84),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R Z1791 u43 43),(R Z6550 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2680,Z3786⟩,⟨⟨Z1076,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨Z1960,(R Z6859 u108 108),Z1960,Z1960⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4861 u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 (R u75 Z1379 75) 91),Z5772,(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2260,(R Z7322 u28 28),Z2260,Z2260⟩,Z3390⟩,⟨⟨Z459,(R Z5014 u78 78),Z459,Z459⟩,⟨Z1657,(R Z6130 u28 28),Z1657,Z1657⟩,⟨(R u121 Z2547 121),(R (R Z7764 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨Z864,(R (R (R Z5205 u56 56) u90 90) u120 120),Z864,Z864⟩,⟨Z1826,(R Z6674 u108 108),Z1826,Z1826⟩,Z2732,Z3858⟩,⟨⟨Z1113,(R (R Z5574 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3118 u108 108) u123 123),(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4724 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),Z5657,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z6993 u28 28),Z2041,Z2041⟩,(R u126 Z3209 126)⟩,⟨⟨Z292,(R (R Z4904 u78 78) u84 84),Z292,Z292⟩,⟨(R Z1496 u125 125),(R (R Z5861 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7566,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3471⟩,⟨⟨Z657,(R (R (R Z5055 u56 56) u78 78) u120 120),Z657,Z657⟩,⟨Z1734,Z6374,Z1734,Z1734⟩,Z2612,Z3692⟩,⟨⟨(R Z943 u27 27),(R (R Z5300 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1856,(R Z6796 u28 28),Z1856,Z1856⟩,Z2843,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,(R (R Z5699 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2081 u120 120),Z7083,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4942 u78 78) u90 90),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u91 Z1586 91),Z5986,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2433 107),(R Z7633 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3525⟩,⟨⟨Z771,(R Z5131 u84 84),Z771,Z771⟩,⟨Z1757,(R Z6478 u108 108),Z1757,Z1757⟩,(R Z2660 u123 123),Z3756⟩,⟨⟨Z1023,(R Z5368 u90 90),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6838,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2941 57),(R Z4079 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4798 u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5741,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2185 u105 105) u108 108),(R Z7136 u28 28),(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,Z3355⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1640,Z6054,Z1640,Z1640⟩,⟨(R Z2502 u108 108),Z7732,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3591⟩,⟨⟨(R u1 Z817 1),(R Z5178 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),Z6574,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2689 u56 56),Z3801⟩,⟨⟨Z1088,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1088,Z1088⟩,⟨Z1965,(R Z6874 u108 108),Z1965,Z1965⟩,(R u126 (R u121 Z2992 121) 126),Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1427 91),Z5782,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2266 u43 43),(R Z7424 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3420⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z5019 u78 78),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R u1 Z1666 1),Z6286,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,(R Z7799 u108 108),Z2572,Z2572⟩,Z3635⟩,⟨⟨Z882,(R (R Z5232 u56 56) u120 120),Z882,Z882⟩,⟨Z1830,(R Z6694 u108 108),Z1830,Z1830⟩,Z2744,Z3862⟩,⟨⟨Z1123,(R (R Z5584 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4741 u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1165 71),Z5666,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u56 56),Z7017,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R Z4911 u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u126 Z1535 126),(R (R Z5867 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),(R Z7588 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1740,Z6394,Z1740,Z1740⟩,Z2623,Z3710⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5309 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1865 u108 108),Z6807,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2868,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1210,Z5710,Z1210,Z1210⟩,⟨Z2138,Z7096,Z2138,Z2138⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1594,Z6002,Z1594,Z1594⟩,⟨Z2459,(R Z7650 u28 28),Z2459,Z2459⟩,Z3545⟩,⟨⟨Z779,(R Z5138 u84 84),Z779,Z779⟩,⟨Z1762,Z6506,Z1762,Z1762⟩,(R Z2665 u123 123),Z3763⟩,⟨⟨Z1046,(R Z5375 u90 90),Z1046,Z1046⟩,⟨Z1931,(R Z6843 u28 28),Z1931,Z1931⟩,(R u57 Z2945 57),(R Z4093 u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z4834 u76 76) u117 117),Z162,Z162⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R Z7154 u108 108),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123)⟩,Z3373⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1646,Z6078,Z1646,Z1646⟩,⟨(R Z2506 u108 108),(R Z7743 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3606⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z6614 u108 108),Z1818,Z1818⟩,Z2700,Z3821⟩,⟨⟨(R Z1097 u30 30),(R (R Z5518 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1971,Z6883,Z1971,Z1971⟩,(R u57 Z3020 57),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1464,(R (R Z5786 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u109 Z2336 109),Z7500,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3441⟩,⟨⟨Z557,(R (R Z5038 u78 78) u117 117),Z557,Z557⟩,⟨(R u65 Z1695 65),Z6322,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z7811,Z2582,Z2582⟩,Z3645⟩,⟨⟨Z909,(R (R Z5255 u56 56) u120 120),Z909,Z909⟩,⟨Z1834,Z6713,Z1834,Z1834⟩,(R u62 Z2780 62),Z3868⟩,⟨⟨Z1127,Z5616,Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3182 62),(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4749 u76 76) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),Z5671,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,Z7068,Z2067,Z2067⟩,Z3257⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1557,(R (R Z5872 u56 56) u120 120),Z1557,Z1557⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7592 u28 28),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R (R Z5086 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6422,Z1746,Z1746⟩,Z2642,Z3726⟩,⟨⟨Z976,(R (R (R Z5337 u56 56) u90 90) u120 120),Z976,Z976⟩,⟨(R Z1869 u108 108),Z6816,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4782 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5715,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2151,Z7107,Z2151,Z2151⟩,Z3326⟩,⟨⟨(R u7 Z341 7),(R Z4969 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1614,Z6018,Z1614,Z1614⟩,⟨(R Z2477 u64 64),(R Z7683 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3551⟩,⟨⟨Z804,(R Z5150 u84 84),Z804,Z804⟩,⟨(R Z1787 u43 43),Z6526,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2670,Z3778⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1953,(R Z6852 u108 108),Z1953,Z1953⟩,(R u121 Z2951 121),(R Z4119 u78 78)⟩⟩,⟨⟨⟨Z166,(R Z4843 u76 76),Z166,Z166⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5768,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2256,Z7165,Z2256,Z2256⟩,Z3384⟩,⟨⟨Z446,(R (R Z5008 u78 78) u117 117),Z446,Z446⟩,⟨Z1653,Z6114,Z1653,Z1653⟩,⟨(R u57 Z2518 57),(R Z7753 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z6642,Z1822,Z1822⟩,(R (R Z2715 u84 84) u120 120),Z3830⟩,⟨⟨Z1105,(R (R Z5539 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1975,Z6888,Z1975,Z1975⟩,(R (R Z3093 u28 28) u64 64),Z4371⟩⟩,⟨⟨⟨Z247,(R (R (R Z4891 u56 56) u76 76) u120 120),Z247,Z247⟩,⟨(R Z1472 u30 30),(R (R Z5844 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7514,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3451⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R (R Z5044 u56 56) u78 78) u120 120),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R Z1706 u105 105),Z6342,(R Z1706 u105 105),(R Z1706 u105 105)⟩,Z2589,Z3653⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5267,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,Z6735,Z1838,Z1838⟩,(R u62 Z2792 62),Z3876⟩,⟨⟨(R u7 Z1135 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6957,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126),(R (R Z4663 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4716 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6982 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z271,(R (R Z4900 u76 76) u117 117),Z271,Z271⟩,⟨Z1487,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R (R Z7527 u28 28) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3458⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨Z1726,Z6359,Z1726,Z1726⟩,Z2608,Z3689⟩,⟨⟨Z940,Z5276,Z940,Z940⟩,⟨Z1850,Z6746,Z1850,Z1850⟩,Z2836,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4756 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,Z5693,Z1183,Z1183⟩,⟨Z2078,Z7080,Z2078,Z2078⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1579 u27 27),Z5970,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u109 Z2429 109),Z7607,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3519⟩,⟨⟨Z758,(R (R (R Z5124 u56 56) u84 84) u120 120),Z758,Z758⟩,⟨Z1753,Z6450,Z1753,Z1753⟩,Z2652,Z3752⟩,⟨⟨Z986,(R (R (R Z5360 u56 56) u90 90) u120 120),Z986,Z986⟩,⟨(R Z1897 u45 45),Z6831,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z2938 57),(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),Z5736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2162,Z7126,Z2162,Z2162⟩,Z3351⟩,⟨⟨(R u71 Z362 71),(R Z4981 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1635,Z6031,Z1635,Z1635⟩,⟨Z2495,Z7707,Z2495,Z2495⟩,Z3569⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5156 u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u107 Z1793 107),(R (R Z6554 u28 28) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2681,Z3789⟩,⟨⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨Z1961,Z6862,Z1961,Z1961⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4862 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z5776 u56 56) u120 120),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2261,(R Z7360 u28 28),Z2261,Z2261⟩,Z3412⟩,⟨⟨Z462,(R Z5015 u78 78),Z462,Z462⟩,⟨Z1658,Z6138,Z1658,Z1658⟩,⟨(R u121 Z2548 121),(R Z7766 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨Z875,(R Z5206 u90 90),Z875,Z875⟩,⟨Z1827,Z6678,Z1827,Z1827⟩,Z2735,Z3859⟩,⟨⟨Z1114,(R (R Z5578 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u123 123),(R (R Z4412 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4727 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),(R (R Z5660 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z6995 u28 28),Z2052,Z2052⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1497 u125 125),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7568 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3472⟩,⟨⟨Z663,(R Z5062 u84 84),Z663,Z663⟩,⟨Z1735,Z6378,Z1735,Z1735⟩,Z2613,Z3694⟩,⟨⟨(R u91 Z954 91),Z5301,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1857,Z6798,Z1857,Z1857⟩,(R Z2847 u56 56),(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4768 u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2082 u120 120),Z7084,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨Z334,(R (R Z4945 u78 78) u90 90),Z334,Z334⟩,⟨Z1588,(R Z5990 u28 28),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2439 107) 109),(R Z7639 u108 108),(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3528⟩,⟨⟨Z772,(R (R Z5134 u84 84) u117 117),Z772,Z772⟩,⟨Z1758,Z6486,Z1758,Z1758⟩,(R Z2661 u123 123),Z3759⟩,⟨⟨Z1032,(R (R Z5369 u90 90) u117 117),Z1032,Z1032⟩,⟨Z1924,(R Z6840 u28 28),Z1924,Z1924⟩,(R u57 Z2942 57),(R Z4081 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4822 u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),Z5742,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2186 u105 105) u108 108),Z7146,(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,Z3357⟩,⟨⟨(R u71 Z366 71),(R Z4990 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1641,Z6058,Z1641,Z1641⟩,⟨(R Z2503 u108 108),(R Z7739 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3593⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R Z6586 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2691 u56 56),Z3803⟩,⟨⟨Z1089,(R (R Z5414 u90 90) u117 117),Z1089,Z1089⟩,⟨Z1966,(R Z6878 u108 108),Z1966,Z1966⟩,(R u126 (R u121 Z2996 121) 126),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4866 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z7490,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3433⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R Z5020 u78 78),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z6294,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z7803,Z2576,Z2576⟩,Z3641⟩,⟨⟨Z884,Z5241,Z884,Z884⟩,⟨Z1831,(R Z6698 u108 108),Z1831,Z1831⟩,Z2745,Z3863⟩,⟨⟨Z1124,(R (R Z5595 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z6897 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3129 57) 62),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4745 u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R Z5668 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z7032 u108 108),Z2057,Z2057⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z4914 u78 78) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),(R Z7589 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨(R Z677 u30 30),(R Z5071 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1741,Z6406,Z1741,Z1741⟩,Z2632,Z3713⟩,⟨⟨Z971,(R (R Z5310 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1866 u108 108),(R Z6808 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2869,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4777 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1222,Z5711,Z1222,Z1222⟩,⟨Z2140,(R Z7097 u28 28),Z2140,Z2140⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R (R Z4950 u78 78) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1597 91),Z6006,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2461,(R Z7651 u28 28),Z2461,Z2461⟩,Z3546⟩,⟨⟨Z780,(R Z5141 u84 84),Z780,Z780⟩,⟨Z1763,Z6510,Z1763,Z1763⟩,Z2666,Z3764⟩,⟨⟨Z1051,(R Z5376 u90 90),Z1051,Z1051⟩,⟨Z1937,(R (R Z6844 u28 28) u108 108),Z1937,Z1937⟩,(R u57 Z2946 57),(R Z4095 u78 78)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4835 u56 56) u76 76) u120 120),Z163,Z163⟩,⟨(R Z1312 u28 28),(R Z5749 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z7156,Z2253,Z2253⟩,Z3375⟩,⟨⟨(R u71 Z370 71),(R Z5002 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1649,Z6094,Z1649,Z1649⟩,⟨Z2507,(R Z7746 u28 28),Z2507,Z2507⟩,Z3610⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6622,Z1819,Z1819⟩,Z2706,Z3823⟩,⟨⟨(R Z1101 u30 30),Z5520,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1972,Z6885,Z1972,Z1972⟩,(R u57 Z3029 57),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4885 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1469 u30 30),(R (R Z5787 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z7508 u108 108),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3443⟩,⟨⟨Z559,(R (R (R Z5039 u56 56) u78 78) u120 120),Z559,Z559⟩,⟨(R u65 Z1698 65),Z6330,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,(R Z7814 u108 108),Z2584,Z2584⟩,Z3647⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5258,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z6721 u28 28),Z1835,Z1835⟩,(R u62 Z2781 62),Z3873⟩,⟨⟨Z1128,Z5632,Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z6922 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3191 62),(R (R Z4579 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4750 u76 76) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),Z5687,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z7069,Z2069,Z2069⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4919 u78 78) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1563,Z5947,Z1563,Z1563⟩,⟨(R Z2425 u45 45),(R (R Z7593 u28 28) u108 108),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R (R Z5111 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z6426,Z1749,Z1749⟩,Z2645,Z3727⟩,⟨⟨Z977,(R Z5342 u90 90),Z977,Z977⟩,⟨Z1871,Z6817,Z1871,Z1871⟩,(R (R Z2875 u117 117) u120 120),(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4783 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1232 u120 120),Z5716,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2157,(R Z7108 u28 28),Z2157,Z2157⟩,Z3328⟩,⟨⟨(R u7 Z342 7),(R Z4972 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6022,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R Z7691 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3563⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z5152 u84 84),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1788,Z6530,Z1788,Z1788⟩,Z2674,Z3780⟩,⟨⟨(R Z1073 u117 117),(R Z5380 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,(R u121 Z2953 121),(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z180,(R (R (R Z4846 u56 56) u76 76) u120 120),Z180,Z180⟩,⟨(R u91 Z1372 91),Z5769,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2257,(R Z7168 u108 108),Z2257,Z2257⟩,Z3385⟩,⟨⟨Z452,(R (R (R Z5009 u56 56) u78 78) u120 120),Z452,Z452⟩,⟨Z1654,Z6118,Z1654,Z1654⟩,⟨(R u121 Z2535 121),(R Z7754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨(R u65 Z854 65),(R Z5197 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z6646,Z1823,Z1823⟩,(R (R Z2717 u84 84) u120 120),Z3833⟩,⟨⟨Z1107,(R Z5547 u117 117),Z1107,Z1107⟩,⟨Z1976,Z6889,Z1976,Z1976⟩,(R (R Z3094 u28 28) u64 64),Z4380⟩⟩,⟨⟨⟨Z267,(R Z4893 u76 76),Z267,Z267⟩,⟨Z1475,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1475,Z1475⟩,⟨Z2348,Z7517,Z2348,Z2348⟩,Z3452⟩,⟨⟨(R Z572 u28 28),(R Z5045 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,Z6345,Z1712,Z1712⟩,Z2590,Z3661⟩,⟨⟨(R Z915 u90 90),Z5270,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1844,Z6737,Z1844,Z1844⟩,(R u126 Z2815 126),Z3877⟩,⟨⟨(R u7 Z1137 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z6961 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3202 126),(R (R Z4683 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4721 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1146 7),Z5653,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6988 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z286,(R (R (R Z4901 u56 56) u76 76) u120 120),Z286,Z286⟩,⟨Z1490,(R Z5859 u117 117),Z1490,Z1490⟩,⟨(R u62 Z2367 62),(R Z7529 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3469⟩,⟨⟨Z653,(R (R Z5053 u78 78) u117 117),Z653,Z653⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,Z2610,Z3690⟩,⟨⟨(R Z941 u27 27),(R (R Z5295 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1851,Z6793,Z1851,Z1851⟩,Z2839,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4762 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R (R Z5695 u56 56) u120 120),Z1187,Z1187⟩,⟨(R Z2079 u120 120),Z7081,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z326 71),(R Z4935 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1580 91),Z5974,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u109 Z2430 109),(R Z7608 u108 108),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3521⟩,⟨⟨Z761,(R Z5127 u84 84),Z761,Z761⟩,⟨Z1754,Z6462,Z1754,Z1754⟩,Z2655,Z3753⟩,⟨⟨Z989,(R Z5363 u90 90),Z989,Z989⟩,⟨(R u109 Z1899 109),(R Z6835 u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z2939 57),(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1245 57),Z5737,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,(R (R Z7133 u28 28) u108 108),Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u71 Z363 71),(R Z4985 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1637,Z6046,Z1637,Z1637⟩,⟨Z2500,(R Z7708 u108 108),Z2500,Z2500⟩,Z3570⟩,⟨⟨Z811,(R (R Z5174 u84 84) u117 117),Z811,Z811⟩,⟨(R u107 Z1796 107),(R Z6562 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2682,Z3799⟩,⟨⟨Z1079,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨Z1962,Z6864,Z1962,Z1962⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4863 u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z5777,(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z2262,(R Z7401 u28 28),Z2262,Z2262⟩,Z3413⟩,⟨⟨Z464,(R (R Z5017 u78 78) u117 117),Z464,Z464⟩,⟨Z1659,(R Z6154 u108 108),Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z7768 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3632⟩,⟨⟨Z877,(R Z5207 u90 90),Z877,Z877⟩,⟨Z1828,Z6682,Z1828,Z1828⟩,Z2740,Z3860⟩,⟨⟨Z1115,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6894,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u108 108) u123 123),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4734 u76 76) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),Z5661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),(R Z6996 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3211⟩,⟨⟨(R Z295 u78 78),(R (R Z4908 u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1498 u125 125),(R Z5865 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7578 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3491⟩,⟨⟨(R Z673 u30 30),(R Z5063 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1736,Z6382,Z1736,Z1736⟩,Z2619,Z3696⟩,⟨⟨(R u91 Z958 91),Z5302,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1860,Z6804,Z1860,Z1860⟩,(R Z2848 u56 56),(R (R Z3975 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4771 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1206 u56 56),(R (R Z5705 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2093 57),(R Z7085 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4946 u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1590 91),Z5994,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u107 Z2444 107),Z7641,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3530⟩,⟨⟨Z774,(R (R (R Z5135 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨Z1759,(R Z6494 u28 28),Z1759,Z1759⟩,(R Z2663 u123 123),Z3760⟩,⟨⟨Z1038,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1038,Z1038⟩,⟨Z1925,(R Z6841 u28 28),Z1925,Z1925⟩,(R u57 Z2943 57),(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,(R (R Z5744 u56 56) u120 120),Z1296,Z1296⟩,⟨(R Z2187 u105 105),Z7147,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3359⟩,⟨⟨(R u71 Z367 71),(R Z4992 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1642,(R Z6062 u28 28),Z1642,Z1642⟩,⟨Z2504,(R Z7741 u28 28),Z2504,Z2504⟩,Z3594⟩,⟨⟨(R u65 Z840 65),(R Z5181 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),Z6594,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2694,Z3805⟩,⟨⟨Z1092,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1092,Z1092⟩,⟨Z1968,(R Z6879 u108 108),Z1968,Z1968⟩,(R u126 (R u121 Z2997 121) 126),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4867 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1447,(R Z5784 u117 117),Z1447,Z1447⟩,⟨(R u109 Z2325 109),(R Z7491 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z5036 u78 78),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z6306,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z7804 u108 108),Z2579,Z2579⟩,Z3642⟩,⟨⟨Z887,(R (R Z5244 u56 56) u120 120),Z887,Z887⟩,⟨Z1832,Z6702,Z1832,Z1832⟩,Z2772,Z3864⟩,⟨⟨Z1125,Z5598,Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4747 u76 76) u78 78) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R (R Z5669 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z7058 u28 28),Z2058,Z2058⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4915 u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2401,(R Z7590 u28 28),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R Z678 u30 30),(R (R Z5078 u84 84) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1743,(R Z6410 u28 28),Z1743,Z1743⟩,Z2634,Z3715⟩,⟨⟨Z973,(R (R Z5311 u56 56) u120 120),Z973,Z973⟩,⟨Z1867,Z6810,Z1867,Z1867⟩,(R (R Z2872 u117 117) u120 120),(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4778 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1229 u84 84),(R Z5713 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2143,(R Z7103 u108 108),Z2143,Z2143⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R (R Z4951 u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1603 u79 79),Z6010,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2463,Z7662,Z2463,Z2463⟩,Z3547⟩,⟨⟨Z782,(R (R (R Z5145 u56 56) u84 84) u120 120),Z782,Z782⟩,⟨Z1764,Z6514,Z1764,Z1764⟩,Z2668,Z3775⟩,⟨⟨Z1054,(R Z5377 u90 90),Z1054,Z1054⟩,⟨Z1951,(R Z6846 u28 28),Z1951,Z1951⟩,(R u57 Z2947 57),(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z164,(R Z4839 u76 76),Z164,Z164⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5750 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z7158,Z2254,Z2254⟩,Z3380⟩,⟨⟨(R u1 Z392 1),(R Z5005 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,Z6098,Z1650,Z1650⟩,⟨(R u57 Z2509 57),(R Z7749 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R u65 Z849 65),(R (R Z5189 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z6626,Z1820,Z1820⟩,(R Z2713 u120 120),Z3824⟩,⟨⟨(R Z1102 u30 30),(R (R Z5529 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1973,Z6886,Z1973,Z1973⟩,Z3071,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1470 u30 30),(R (R Z5840 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7510,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3445⟩,⟨⟨Z561,(R Z5040 u78 78),Z561,Z561⟩,⟨(R u65 Z1701 65),(R Z6334 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,(R Z7823 u108 108),Z2585,Z2585⟩,Z3649⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z6733,Z1836,Z1836⟩,(R u62 Z2789 62),Z3874⟩,⟨⟨Z1129,(R Z5634 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z6936 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4580 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z4751 u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u71 Z1175 71),(R Z5689 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z7071,Z2071,Z2071⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R Z4921 u78 78) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1574 u27 27),Z5954,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2426 u43 43),(R Z7594 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3509⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z6430,Z1750,Z1750⟩,Z2646,Z3729⟩,⟨⟨Z980,(R (R (R Z5349 u56 56) u90 90) u120 120),Z980,Z980⟩,⟨(R Z1893 u45 45),(R Z6819 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2876 u120 120),(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4788 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5732,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2159,(R Z7114 u108 108),Z2159,Z2159⟩,Z3333⟩,⟨⟨(R u7 Z343 7),(R (R Z4975 u78 78) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R (R Z7693 u28 28) u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3564⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z5153 u84 84) u117 117),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R Z1789 u43 43),(R Z6538 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2675,Z3782⟩,⟨⟨(R Z1074 u117 117),(R Z5381 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z6857,Z1957,Z1957⟩,(R u121 Z2962 121),(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4847 u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5770 u117 117),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z2258,(R Z7169 u108 108),Z2258,Z2258⟩,Z3386⟩,⟨⟨Z453,(R Z5010 u78 78),Z453,Z453⟩,⟨Z1655,Z6126,Z1655,Z1655⟩,⟨(R u121 Z2541 121),(R Z7757 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩,⟨⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z6650,Z1824,Z1824⟩,(R (R Z2718 u84 84) u120 120),Z3835⟩,⟨⟨Z1108,(R (R Z5548 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1977,Z6890,Z1977,Z1977⟩,(R (R Z3097 u28 28) u64 64),Z4383⟩⟩,⟨⟨⟨Z268,(R (R (R Z4895 u56 56) u76 76) u120 120),Z268,Z268⟩,⟨Z1481,(R (R Z5850 u56 56) u120 120),Z1481,Z1481⟩,⟨(R u62 Z2360 62),(R Z7518 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3454⟩,⟨⟨Z599,(R Z5046 u78 78),Z599,Z599⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,Z2602,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5273 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,(R Z6738 u28 28),Z1845,Z1845⟩,(R u126 Z2816 126),Z3878⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6972 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3203 126),(R Z4696 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27342 ok27342)
