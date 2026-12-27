import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s16041 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 936856480001851400) (lf 90117) (lf 90117)) (lf 14966989007) (lf 210014640652382) (lf 131948912214044)) (node (node (lf 1269787) (lf 7305703377987562766374) (lf 1269787) (lf 1269787)) (lf 122610379350171) (lf 3391835) (lf 8412616112101741101100)) (node (lf 97318390292621) (lf 13134604257418382426148) (lf 9060384796) (lf 1035937872303685696)) (node (lf 6778560579) (lf 132507192090831) (lf 1080987064931844192) (lf 125352379449428))) (node (node (node (lf 319495) (lf 130849266401288) (lf 319495) (lf 319495)) (lf 132506252353681) (lf 3162383) (lf 1080987063388209180)) (node (node (lf 14966579355) (lf 7305703380186586021930) (lf 14966579355) (lf 14966579355)) (lf 15034196186) (lf 3408231) (lf 8634085127377715462188)) (node (lf 12819226795) (lf 135805726957799) (lf 8053391371) (lf 1080981565829988416)) (node (lf 127008023060679) (lf 132507057856689) (lf 117653515862044) (lf 1053962167626055770))) (node (node (node (lf 9664831626) (lf 114355115524118) (lf 9664831626) (lf 9664831626)) (lf 12544308438262509879364) (lf 3309867) (lf 5637668904)) (node (node (lf 55528088969251) (lf 1071984266475061296) (lf 55528088969251) (lf 55528088969251)) (lf 1843297) (lf 3252619) (lf 8053588022)) (node (lf 131953275011216) (lf 13355938164705535475786) (lf 109960223064128) (lf 1080990361923141696)) (node (lf 12101460473106039095364) (lf 811059) (lf 94566053412892) (lf 96764875374624))) (node (node (node (lf 7600842271574581133446) (lf 15569977376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 53332287348821) (lf 3260743) (lf 131949449314344)) (node (node (lf 10994466657705893576714) (lf 8781560015069509140550) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 140752589652176) (lf 3539325) (lf 1080983764853276726)) (node (lf 4362592311) (lf 7315693613) (lf 109960223457352) (lf 8634085142770878251080)) (node (lf 7315529741) (lf 7986798647) (lf 128649974513692) (lf 114354578292744)))) (node (node (node (node (lf 155659) (lf 909835981346619400) (lf 155659) (lf 155659)) (lf 14966972615) (lf 3195139) (lf 1035945568885194780)) (node (node (lf 51129505521677) (lf 1044931881713664038) (lf 51129505521677) (lf 51129505521677)) (lf 1810525) (lf 3277151) (lf 1008900880974118956)) (node (lf 129753983303820) (lf 1062977070778040516) (lf 126452897726492) (lf 119852807913536)) (node (lf 6778691653) (lf 1080995317645164718) (lf 125353386246244) (lf 128650914381908))) (node (node (node (lf 9740061023700435124228) (lf 96760244764694) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080987069898670224) (lf 3162391) (lf 1080989262411497500)) (node (node (lf 53328528793629) (lf 882802289893998640) (lf 53328528793629) (lf 53328528793629)) (lf 6376087639) (lf 3391851) (lf 1026915281094344748)) (node (lf 16040583343) (lf 8781695141208057757862) (lf 1053936877918584839) (lf 1080983764853276736)) (node (lf 8486466157489704943750) (lf 132506789224625) (lf 8053391388) (lf 1035951067651424352))) (node (node (node (lf 1187979) (lf 130857453862934) (lf 1187979) (lf 1187979)) (lf 52232775720983) (lf 3522861) (lf 1026930672914726952)) (node (node (lf 56628540153895) (lf 999903577189843006) (lf 56628540153895) (lf 56628540153895)) (lf 53332689952801) (lf 3449251) (lf 1026930672914726966)) (node (lf 34638307581975) (lf 1071986469458690250) (lf 117656804573248) (lf 131949449314368)) (node (lf 114362699792580) (lf 1859795) (lf 117653515976732) (lf 2416099336))) (node (node (node (lf 3288604689) (lf 127554489204772) (lf 3288604689) (lf 3288604689)) (lf 66526963769431) (lf 3375437) (lf 1080958476085542956)) (node (node (lf 15772016811) (lf 8781587036667273412678) (lf 15772016811) (lf 15772016811)) (lf 7181492323) (lf 3441023) (lf 1080987063388209206)) (node (lf 1441187619047702576) (lf 15906726061) (lf 123154362794068) (lf 1026930674257133640)) (node (lf 1695823) (lf 206716307161204) (lf 963880277192015900) (lf 891803990382395400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127556636950536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 6510223433) (lf 3482023) (lf 1026940568519524380)) (node (node (lf 10478164998020239958028) (lf 7674737338654227218470) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 6241869853) (lf 3490145) (lf 94566053740588)) (node (lf 7449485359) (lf 129757943210180) (lf 9060220968) (lf 128649974677568)) (node (lf 125357748953282) (lf 1657386792662171696) (lf 126453166309478) (lf 1026938370838528086))) (node (node (node (lf 352267) (lf 891809487940616214) (lf 352267) (lf 352267)) (lf 5839167571) (lf 3391773) (lf 1080992560946429980)) (node (node (lf 10625612834976808796176) (lf 891809489148756016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 123710025195735) (lf 3539307) (lf 1053936878858616876)) (node (lf 62126769446957) (lf 132506789404901) (lf 109960223064118) (lf 1053965465221333056)) (node (lf 40136939708425) (lf 9445818464107209818288) (lf 94563637493788) (lf 8855491123045232099428))) (node (node (node (lf 1695889) (lf 96760244764704) (lf 1695889) (lf 1695889)) (lf 103367511432038939215151126) (lf 3375425) (lf 8053751848)) (node (node (lf 1035923583015338118) (lf 1044943978355015748) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12986944728738332016672) (lf 3187075) (lf 123151745450038)) (node (lf 1556634) (lf 7584194667) (lf 128652189450304) (lf 1053952271081701448)) (node (lf 1663051) (lf 958549) (lf 8053506076) (lf 5905760264))) (node (node (node (lf 14026940557) (lf 107758045659172) (lf 14026940557) (lf 14026940557)) (lf 66526426865737) (lf 3391829) (lf 963864884029161516)) (node (node (lf 26941055131685) (lf 1044957172628963398) (lf 26941055131685) (lf 26941055131685)) (lf 15369789603) (lf 9060220939) (lf 126451891093558)) (node (lf 13356277955) (lf 1957999) (lf 981902375571374166) (lf 1008923970718318676)) (node (lf 7449747535) (lf 892989) (lf 1080973869248479260) (lf 891806189405683720)))) (node (node (node (node (lf 2483101701) (lf 127557308121096) (lf 2483101701) (lf 2483101701)) (lf 123709085573321) (lf 3211529) (lf 119854821228572)) (node (node (lf 4228112407) (lf 936839987864404006) (lf 4228112407) (lf 4228112407)) (lf 761941) (lf 3424613) (lf 963864886311043116)) (node (lf 11879702695) (lf 13208400242012121219110) (lf 123154362794024) (lf 1008923970718318656)) (node (lf 1630279) (lf 141303419363561) (lf 131949449314315) (lf 1008926171352268890))) (node (node (node (lf 1400971) (lf 936857579513495574) (lf 1400971) (lf 1400971)) (lf 14430134467) (lf 3244321) (lf 94563637493800)) (node (node (lf 11476983971) (lf 936845485422542896) (lf 11476983971) (lf 11476983971)) (lf 123710025162911) (lf 3457393) (lf 117653516058678)) (node (lf 132503030833297) (lf 128108541542600) (lf 125353386082358) (lf 1053967664244621376)) (node (lf 48933703852101) (lf 958515) (lf 1026915279751708700) (lf 1080990362460094566))) (node (node (node (lf 1695879) (lf 936857579513495584) (lf 1695879) (lf 1695879)) (lf 122060220809414) (lf 3522881) (lf 123153356161064)) (node (node (lf 22542605918217) (lf 127556502880324) (lf 22542605918217) (lf 22542605918217)) (lf 1153045214564942032) (lf 3416479) (lf 8053751862)) (node (lf 4362575901) (lf 7584194661) (lf 963880280480464968) (lf 8634040106774604464200)) (node (lf 981897982089117834) (lf 8121147447) (lf 119852807749660) (lf 108856349032456))) (node (node (node (lf 3422740499) (lf 999907975236206628) (lf 3422740499) (lf 3422740499)) (lf 52232909840411) (lf 3359063) (lf 1035922479140831276)) (node (node (lf 90673421238059478307651620) (lf 999913472794493008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15772442819) (lf 9060139036) (lf 109956800512064)) (node (lf 13624729795) (lf 7449960551) (lf 119854821228555) (lf 1053965465221333076)) (node (lf 7449731143) (lf 2105565) (lf 123151745450012) (lf 127555160375304))))) (node (node (node (node (node (lf 155653) (lf 107758045659144) (lf 155653) (lf 155653)) (lf 16040730831) (lf 210014640652350) (lf 8053751836)) (node (node (lf 14698143899) (lf 7674638259462424887334) (lf 14698143899) (lf 14698143899)) (lf 999920078253867210) (lf 3473755) (lf 8633977040986658373676)) (node (lf 130304007577771) (lf 107598678076771388835266596) (lf 117656804573212) (lf 1080973869248479296)) (node (lf 5704851525) (lf 1080995317913796814) (lf 123154362990688) (lf 1053968763756265556))) (node (node (node (lf 581639) (lf 130857453862920) (lf 581639) (lf 581639)) (lf 1080987069898670280) (lf 3244303) (lf 123153356161052)) (node (node (lf 14966841503) (lf 7453376411968333201450) (lf 14966841503) (lf 14966841503)) (lf 1826911) (lf 3424615) (lf 1008900882584829996)) (node (lf 16040452267) (lf 131407277777095) (lf 9329115176) (lf 117655797940288)) (node (lf 7896134315035445444742) (lf 132507057660081) (lf 123151745089564) (lf 1080983765390327898))) (node (node (node (lf 94567664820362) (lf 122052099637270) (lf 94567664820362) (lf 94567664820362)) (lf 12544308438262711230532) (lf 3391789) (lf 117653516058664)) (node (node (lf 55528357437477) (lf 891817185730150462) (lf 55528357437477) (lf 55528357437477)) (lf 53332690051105) (lf 3375481) (lf 109956800512054)) (node (lf 3691405331) (lf 13355938164705535475754) (lf 5637668871) (lf 126451891093568)) (node (lf 12101460473106039078920) (lf 13651122103079349665842) (lf 4295409692) (lf 130849736343584))) (node (node (node (lf 2214731785) (lf 792724797103849508) (lf 2214731785) (lf 2214731785)) (lf 48934106603593) (lf 3408201) (lf 94562295398444)) (node (node (lf 11745468587) (lf 936857580050448454) (lf 11745468587) (lf 11745468587)) (lf 1859683) (lf 3359103) (lf 119854821228598)) (node (lf 12819218590) (lf 892973) (lf 109960491892808) (lf 1008916275747618888)) (node (lf 12249124504285802479684) (lf 16577781975) (lf 131948912050204) (lf 5905874952)))) (node (node (node (node (lf 548875) (lf 936857579513495560) (lf 548875) (lf 548875)) (lf 16040714439) (lf 3227907) (lf 1053959967663112220)) (node (node (lf 10478164998020239958042) (lf 8781442903887011250214) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 6510321755) (lf 3318163) (lf 1026915279752036396)) (node (lf 129754184654988) (lf 129757943210210) (lf 131950455947292) (lf 123151745450048)) (node (lf 6778560517) (lf 1076488969238724782) (lf 125352379449355) (lf 131949449314388))) (node (node (node (lf 9740205138888510980100) (lf 5905874966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8855446076609906933904) (lf 3227927) (lf 125352379449372)) (node (node (lf 35736342732817) (lf 1044942877501194288) (lf 35736342732817) (lf 35736342732817)) (lf 6376054863) (lf 3441003) (lf 8855473077860397006892)) (node (lf 1450033) (lf 9076843046387410583718) (lf 1053936877918584843) (lf 119854821228608)) (node (lf 1646665) (lf 141303419117745) (lf 94561624227868) (lf 1053965466160939104))) (node (node (node (lf 1187975) (lf 1044942876024799258) (lf 1187975) (lf 1187975)) (lf 48934106488855) (lf 3424567) (lf 109959216431144)) (node (node (lf 88858040197222780681601030) (lf 7674737355146901635140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53332287299617) (lf 3473785) (lf 1053952271081603126)) (node (lf 11437512784544503578662) (lf 1071986469458690218) (lf 123154362794048) (lf 963880277192114248)) (node (lf 127556839325892) (lf 16510632146) (lf 123151745204252) (lf 91262015422472))) (node (node (node (lf 5436088337) (lf 891809487940616228) (lf 5436088337) (lf 5436088337)) (lf 66526426882121) (lf 3457357) (lf 94566053494828)) (node (node (lf 15771984035) (lf 999907975236354118) (lf 15771984035) (lf 15771984035)) (lf 15504023779) (lf 3473791) (lf 123153356161078)) (node (lf 1441187619047702560) (lf 16175177957) (lf 131950455947348) (lf 1035937873511891016)) (node (lf 5436465227) (lf 1693419988264583256) (lf 1008916274136809500) (lf 936839987327189000)))) (node (node (node (node (lf 1597575) (lf 1071965570347876360) (lf 1597575) (lf 1597575)) (lf 7583965257) (lf 3514795) (lf 1035947767908483100)) (node (node (lf 2214846487) (lf 891803991590617126) (lf 2214846487) (lf 2214846487)) (lf 6510321749) (lf 3514795) (lf 8265105209906579554348)) (node (lf 7449468971) (lf 1892455) (lf 109960223064104) (lf 131948912214080)) (node (lf 125357748953282) (lf 13577312605488510795824) (lf 128650914381835) (lf 1035945570093285462))) (node (node (node (lf 614411) (lf 96762929217558) (lf 614411) (lf 614411)) (lf 6107603027) (lf 3473693) (lf 128650914381852)) (node (node (lf 2617548835) (lf 8191246178216592326704) (lf 2617548835) (lf 2617548835)) (lf 123710025195727) (lf 3285391) (lf 1080958476622889004)) (node (lf 62126769446953) (lf 128108608659657) (lf 9060384822) (lf 1080987063388209216)) (node (lf 48933703852103) (lf 9445818463007429755056) (lf 963864884028997660) (lf 1053967665184194660))) (node (node (node (lf 1433739) (lf 792724797103849504) (lf 1433739) (lf 1433739)) (lf 103367511405016791359471638) (lf 3408193) (lf 117655797940264)) (node (node (lf 126455045701766) (lf 1044946177378304068) (lf 126455045701766) (lf 126455045701766)) (lf 12986944727638820388896) (lf 3219847) (lf 126450682986550)) (node (lf 12752076954) (lf 7315742821) (lf 131950455947328) (lf 1080973869248577608)) (node (lf 7181393995) (lf 991351) (lf 109955995140124) (lf 2416181256))) (node (node (node (lf 14027202705) (lf 909835981346619428) (lf 14027202705) (lf 14027202705)) (lf 66526963769417) (lf 3424597) (lf 981879282807078956)) (node (node (lf 33538393350187) (lf 8781650087062056714310) (lf 33538393350187) (lf 33538393350187)) (lf 15772475619) (lf 117656804573195) (lf 1080992560946430006)) (node (lf 13624713411) (lf 62129856929895) (lf 1008923973335646294) (lf 1053959967663112276)) (node (lf 6375989323) (lf 761917) (lf 109959216431132) (lf 891809487940616200)))) (node (node (node (node (lf 4630585349) (lf 1071971067906097160) (lf 4630585349) (lf 4630585349)) (lf 132506252353743) (lf 3227913) (lf 1026943867054456860)) (node (node (lf 6375596055) (lf 999890383050309670) (lf 6375596055) (lf 6375596055)) (lf 6241820701) (lf 3457381) (lf 8855419034664868462636)) (node (lf 12819243183) (lf 13208400238163494748198) (lf 125353386082344) (lf 1026938369496236096)) (node (lf 56630687899719) (lf 132507192074449) (lf 94560953106460) (lf 8634103167064992415834))) (node (node (node (lf 1663115) (lf 108857557303318) (lf 1663115) (lf 1663115)) (lf 14698569923) (lf 3162407) (lf 1026915279751708712)) (node (node (lf 15235080355) (lf 999895880608448560) (lf 15235080355) (lf 15235080355)) (lf 122610245099679) (lf 3482023) (lf 123151745286198)) (node (lf 97318457409680) (lf 131957033582792) (lf 126452897726518) (lf 1080989262411497536)) (node (lf 44535120437257) (lf 974947) (lf 1035922479140667420) (lf 1080992561483350122))) (node (node (node (lf 1433759) (lf 108857557303328) (lf 1433759) (lf 1433759)) (lf 135254830145746) (lf 3547567) (lf 125352379449384)) (node (node (lf 26940786663433) (lf 1044957172494745668) (lf 26940786663433) (lf 26940786663433)) (lf 123709958095056) (lf 3441021) (lf 1008923970718318646)) (node (lf 4094009373) (lf 925805) (lf 1008916276754251848) (lf 963880279473832008)) (node (lf 1053955576127045770) (lf 974951) (lf 123151745286172) (lf 114354578259976))) (node (node (node (lf 47832446984211) (lf 1071965570347876388) (lf 47832446984211) (lf 47832446984211)) (lf 12765570287955625001034) (lf 3490135) (lf 1053936877918748716)) (node (node (lf 90673421238059478307651596) (lf 127557308186704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15772442787) (lf 9060220956) (lf 963880277192015936)) (node (lf 15235342531) (lf 7449960527) (lf 1026943869403299936) (lf 123153356161108)) (node (lf 7449862223) (lf 1941725) (lf 125351037141020) (lf 1071953475719790600))))) (node (node (node (node (node (lf 286725) (lf 999906875724562440) (lf 286725) (lf 286725)) (lf 13893198023) (lf 210014640521278) (lf 1008923970718318620)) (node (node (lf 119857371897994) (lf 792724799788285990) (lf 119857371897994) (lf 119857371897994)) (lf 999920078253867162) (lf 3490139) (lf 900814491527741484)) (node (lf 96768634470540) (lf 13134604257418382180388) (lf 123154362794012) (lf 109959216431168)) (node (lf 6778593349) (lf 1080995317913796782) (lf 123153356161035) (lf 126451891093588))) (node (node (node (lf 1368199) (lf 108856349032470) (lf 1368199) (lf 1368199)) (lf 1008921229322158224) (lf 3260687) (lf 1035953265466703900)) (node (node (lf 122058542669978) (lf 7305766433879904206896) (lf 122058542669978) (lf 122058542669978)) (lf 6510338139) (lf 3457383) (lf 8634103141776224976940)) (node (lf 12819226791) (lf 131407277777063) (lf 900814492534374444) (lf 1026940568519524416)) (node (lf 8486430125394151096454) (lf 141303419314385) (lf 128649974317084) (lf 8634103170363527299168))) (node (node (node (lf 11543879818) (lf 15569977366) (lf 11543879818) (lf 11543879818)) (lf 1761367) (lf 3457325) (lf 123151745286184)) (node (node (lf 55528088969221) (lf 8191246185913173721150) (lf 55528088969221) (lf 55528088969221)) (lf 53332690018385) (lf 3408249) (lf 963880277192015926)) (node (lf 34638307680279) (lf 13355929156955920744490) (lf 9060384832) (lf 1080992560946430016)) (node (lf 114912455614661) (lf 2023651) (lf 109955995058204) (lf 936845487368699952))) (node (node (node (lf 3288473609) (lf 891803990382395428) (lf 3288473609) (lf 3288473609)) (lf 66526426882133) (lf 3457353) (lf 1026915279751790636)) (node (node (lf 11611234467) (lf 8191291226307494019142) (lf 11611234467) (lf 11611234467)) (lf 6913040483) (lf 3383707) (lf 1035951066443415606)) (node (lf 35738356162593) (lf 16175177963) (lf 117656804573268) (lf 8634103157169387765832)) (node (lf 12249124504285399777292) (lf 16577773782) (lf 8053587996) (lf 15569551368)))) (node (node (node (node (lf 286739) (lf 108857557303304) (lf 286739) (lf 286739)) (lf 16040845519) (lf 3285391) (lf 1080981565829988380)) (node (node (lf 85837127663781805736280076) (lf 882796792335859750) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6241869909) (lf 3408225) (lf 1053936877918912556)) (node (lf 3288719403) (lf 127558718603460) (lf 9060679708) (lf 125351037141056)) (node (lf 125907571876035) (lf 1974385) (lf 125353654681700) (lf 981902374564741206))) (node (node (node (lf 106507) (lf 792724797103849494) (lf 106507) (lf 106507)) (lf 1080987069898621072) (lf 3277079) (lf 1080990361923141660)) (node (node (lf 53328528777233) (lf 7453376415266868084784) (lf 53328528777233) (lf 53328528777233)) (lf 6376054815) (lf 3457387) (lf 1035922480349102124)) (node (lf 35737416605737) (lf 9076870068535266164902) (lf 94566053412875) (lf 1026943867054456896)) (node (lf 44535120453701) (lf 9445818464107210014928) (lf 94562295316508) (lf 1080987063925211232))) (node (node (node (lf 1302673) (lf 8781541976481743814682) (lf 1302673) (lf 1302673)) (lf 52232641372183) (lf 3522871) (lf 128649974677544)) (node (node (lf 88859811084653856798556166) (lf 891820484265033796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12986944728738600517712) (lf 3506553) (lf 109959216431158)) (node (lf 12819194011) (lf 1062978719843958954) (lf 125353386082368) (lf 1008916274136907848)) (node (lf 127557309112518) (lf 991349) (lf 125351036895260) (lf 96760244649992))) (node (node (node (lf 5436219409) (lf 96762929217572) (lf 5436219409) (lf 5436219409)) (lf 53332287332425) (lf 3490125) (lf 900814488306450476)) (node (node (lf 8633859947400709554314) (lf 127556637098054) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15772459235) (lf 3506559) (lf 1053967664244621366)) (node (lf 1441187618913386528) (lf 16175177901) (lf 9060679764) (lf 1053952272021405768)) (node (lf 5436465223) (lf 206716307144792) (lf 1026930672914726940) (lf 91265370996744)))) (node (node (node (node (lf 1597603) (lf 114355115524104) (lf 1597603) (lf 1597603)) (lf 7584096337) (lf 3547567) (lf 1053962166686400540)) (node (node (lf 6375612447) (lf 8191246172719034187814) (lf 6375612447) (lf 6375612447)) (lf 794717) (lf 3375461) (lf 8412679162496524402732)) (node (lf 4228243495) (lf 61029808136231) (lf 9060384808) (lf 8053751872)) (node (lf 15302435010) (lf 1657386792661942320) (lf 128652189565034) (lf 1053959968602800214))) (node (node (node (lf 1155211) (lf 1071953475719790614) (lf 1155211) (lf 1155211)) (lf 6107619411) (lf 3490077) (lf 131949449314332)) (node (node (lf 2885984291) (lf 1044943977012838448) (lf 2885984291) (lf 2885984291)) (lf 123710025195679) (lf 3375473) (lf 109955995140150)) (node (lf 62125695639569) (lf 132506789404873) (lf 117656804573238) (lf 123153356161088)) (node (lf 44535120453641) (lf 958563) (lf 981879282806915100) (lf 1080989262948466788))) (node (node (node (lf 1302663) (lf 91265370996768) (lf 1302663) (lf 1302663)) (lf 122609976631495) (lf 3440961) (lf 1080983764853276712)) (node (node (lf 126455515504774) (lf 936856480538820676) (lf 126455515504774) (lf 126455515504774)) (lf 123710025212113) (lf 3375485) (lf 128649974677558)) (node (lf 1392794) (lf 893035) (lf 9060679744) (lf 109959216529480)) (node (lf 129207314800843) (lf 8121147495) (lf 5637668892) (lf 91262015504392))) (node (node (node (lf 114361021636748) (lf 936857579513495588) (lf 114361021636748) (lf 114361021636748)) (lf 12691900407449987498056) (lf 3473749) (lf 1008900880973955116)) (node (node (lf 33538124898341) (lf 1071984267951456326) (lf 33538124898341) (lf 33538124898341)) (lf 15504007363) (lf 123154362793995) (lf 128650914381878)) (node (lf 14161584323) (lf 7584211051) (lf 1080981567373705302) (lf 117655797940308)) (node (lf 7449731147) (lf 1711431637323710524) (lf 117653516222492) (lf 936845484885409800)))) (node (node (node (node (lf 73735) (lf 122052099637256) (lf 73735) (lf 73735)) (lf 132506252353737) (lf 3293449) (lf 1035951066443415580)) (node (node (lf 6375858207) (lf 1071947978161979430) (lf 6375858207) (lf 6375858207)) (lf 761885) (lf 3506533) (lf 981879284820557868)) (node (lf 16040468655) (lf 131407277777123) (lf 131950455947304) (lf 1035945568885194816)) (node (lf 98530627489893313900199942) (lf 132507192074417) (lf 4295295004) (lf 1026940569861783642))) (node (node (node (lf 1155085) (lf 999907975236206614) (lf 1155085) (lf 1155085)) (lf 102762974726248130400632900) (lf 3309863) (lf 94566053412904)) (node (node (lf 15235113123) (lf 127555160703024) (lf 15235113123) (lf 15235113123)) (lf 1008928926440472734) (lf 3359091) (lf 125351036977206)) (node (lf 131953275027628) (lf 131957033566408) (lf 131950455947318) (lf 125352379449408)) (node (lf 48933166948361) (lf 974931) (lf 1053936877918584860) (lf 76973665943564))) (node (node (node (lf 1695903) (lf 1071965570347876384) (lf 1695903) (lf 1695903)) (lf 135254360342726) (lf 3162439) (lf 126451891093544)) (node (node (lf 26940786647049) (lf 7674755370644922777670) (lf 26940786647049) (lf 26940786647049)) (lf 140752589668572) (lf 3473789) (lf 1035945568885194806)) (node (lf 1564735) (lf 7584194605) (lf 1026930675263766600) (lf 8634058121173113978952)) (node (lf 1053962173398212746) (lf 974935) (lf 125351036977180) (lf 5905842184))) (node (node (node (lf 10256632915856606773254) (lf 114355115524132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12765570287955625000986) (lf 3342681) (lf 1080958476085624876)) (node (node (lf 90673421238057828838834188) (lf 1071971067906162768) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1876069) (lf 109960223064092) (lf 1008916274136809536)) (node (lf 14161633475) (lf 7449960495) (lf 1035951068658057312) (lf 1053967664244621396)) (node (lf 14027448523) (lf 17181802716) (lf 126450682986524) (lf 104459510726664))))) (node (node (node (node (node (lf 548869) (lf 127556502716424) (lf 548869) (lf 548869)) (lf 14966972619) (lf 17248952545) (lf 1026938369496236060)) (node (node (lf 33537319477261) (lf 8191147093527231856678) (lf 33537319477261) (lf 33537319477261)) (lf 999919527894007962) (lf 3539291) (lf 963864884029325356)) (node (lf 129754184655018) (lf 128108474425541) (lf 125353386082332) (lf 117653516222528)) (node (lf 55531042054213) (lf 1080995317913600174) (lf 123154631426144) (lf 1080992560946430036))) (node (node (node (lf 1630343) (lf 91262015537174) (lf 1630343) (lf 1630343)) (lf 1080978823360086160) (lf 3293455) (lf 1053967664244621340)) (node (node (lf 35736342749213) (lf 855780692129726512) (lf 35736342749213) (lf 35736342749213)) (lf 6510338135) (lf 3359083) (lf 8855464070661142249516)) (node (lf 16040452263) (lf 9076870068535266394310) (lf 1008900883591462956) (lf 1053962166686400576)) (node (lf 8486466157489772093574) (lf 141303419314353) (lf 131948911853596) (lf 1026943868396666976))) (node (node (node (lf 81605370723245044590002182) (lf 130849266401302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 52232775721031) (lf 3506477) (lf 8053588008)) (node (node (lf 56628003282983) (lf 936853182003937342) (lf 56628003282983) (lf 56628003282983)) (lf 53332690018337) (lf 3424633) (lf 1008916274136809526)) (node (lf 30239992635415) (lf 131407411765419) (lf 9328820288) (lf 128650914381888)) (node (lf 1044949476249747652) (lf 2023635) (lf 5637586972) (lf 1071961172771455038))) (node (node (node (lf 5435957257) (lf 91265370996772) (lf 5435957257) (lf 5435957257)) (lf 53332287348809) (lf 3490121) (lf 1053936877918666796)) (node (node (lf 15772000427) (lf 1044949476047454278) (lf 15772000427) (lf 15772000427)) (lf 7181475939) (lf 3408255) (lf 1053965465221333046)) (node (lf 35738221944865) (lf 15906726117) (lf 119855827861588) (lf 8855464086054305038408)) (node (lf 12249124504285802430476) (lf 1693419988264583256) (lf 109956800512028) (lf 792724797103849480)))) (node (node (node (node (lf 548883) (lf 999907975236206600) (lf 548883) (lf 548883)) (lf 1712209) (lf 3318163) (lf 117655797940252)) (node (node (lf 10478164998020038606860) (lf 7453376409769309945894) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 761947) (lf 3440993) (lf 1080958476085788716)) (node (lf 3288719399) (lf 129757741859012) (lf 8053293067) (lf 126450682986560)) (node (lf 13423386818) (lf 1657386792662171728) (lf 126452897874022) (lf 1008923972329013334))) (node (node (node (lf 221195) (lf 855780690384781334) (lf 221195) (lf 221195)) (lf 1728595) (lf 3293463) (lf 126451891093532)) (node (node (lf 53330676293661) (lf 7674737344151785357360) (lf 53330676293661) (lf 53330676293661)) (lf 105784551419033653416149022) (lf 3506539) (lf 8855491092258906521644)) (node (lf 62125695672361) (lf 9076870067985174806694) (lf 9060220982) (lf 1035951066443415616)) (node (lf 48933166964805) (lf 9445818464107210014896) (lf 900814488306286620) (lf 1035953266674679908))) (node (node (node (lf 1433745) (lf 91262015537184) (lf 1433745) (lf 1433745)) (lf 103367511432038939215151174) (lf 3350935) (lf 131948912214056)) (node (node (lf 95668720124038) (lf 8191246189211708604484) (lf 95668720124038) (lf 95668720124038)) (lf 12986944728738600517664) (lf 3539321) (lf 117653516222518)) (node (lf 1556650) (lf 1941613) (lf 126452897726528) (lf 1026930672914825288)) (node (lf 127557309112516) (lf 958565) (lf 128649974431772) (lf 108856348950536))) (node (node (node (lf 11879456909) (lf 127555160375332) (lf 11879456909) (lf 11879456909)) (lf 66526963769429) (lf 3375445) (lf 94563637657644)) (node (node (lf 1417261) (lf 1071965570348023878) (lf 1417261) (lf 1417261)) (lf 15369789635) (lf 3539327) (lf 125352379449398)) (node (lf 4765294659) (lf 15906676909) (lf 8053751819) (lf 1080973869785677896)) (node (lf 6376005711) (lf 893021) (lf 1035937872303685660) (lf 127554489204744)))) (node (node (node (node (lf 106663500660870) (lf 999913472794427400) (lf 106663500660870) (lf 106663500660870)) (lf 62128917192777) (lf 3178761) (lf 1080983764853276700)) (node (node (lf 2080595991) (lf 8781541983078813581350) (lf 2080595991) (lf 2080595991)) (lf 6510321693) (lf 3391845) (lf 8634040091381441675308)) (node (lf 11879702699) (lf 13208400242012121219142) (lf 117656804573224) (lf 981902372551442496)) (node (lf 15302459589) (lf 1657386792527724592) (lf 131950456012912) (lf 1080981566367072342))) (node (node (node (lf 1269899) (lf 104459510726678) (lf 1269899) (lf 1269899)) (lf 14698602707) (lf 3522845) (lf 94562295316520)) (node (node (lf 2886000675) (lf 8781541988576371720240) (lf 2886000675) (lf 2886000675)) (lf 123710025162959) (lf 3408241) (lf 5637668918)) (node (lf 132503030849709) (lf 132506789388489) (lf 123154362794038) (lf 1035953265466703936)) (node (lf 48933166964745) (lf 958547) (lf 1008900880973791260) (lf 1053968764695822438))) (node (node (node (lf 1433735) (lf 891809487940616224) (lf 1433735) (lf 1433735)) (lf 1108007568553951430) (lf 3473729) (lf 119854821228584)) (node (node (lf 26940786663461) (lf 999906875724726340) (lf 26940786663461) (lf 26940786663461)) (lf 141302345490641) (lf 3391869) (lf 131948912214070)) (node (lf 4362575917) (lf 7315742765) (lf 8053587979) (lf 8265105225299742343240)) (node (lf 129207314768067) (lf 8121147479) (lf 117653516058652) (lf 96760244731912))) (node (node (node (lf 1812127763) (lf 108857557303332) (lf 1812127763) (lf 1812127763)) (lf 1794139) (lf 3490133) (lf 1026915279751872556)) (node (node (lf 33538393350181) (lf 8191291228506517274698) (lf 33538393350181) (lf 33538393350181)) (lf 15504007331) (lf 9060024348) (lf 131949449314358)) (node (lf 15235326147) (lf 7584211047) (lf 117656804851798) (lf 119854821228628)) (node (lf 6375989319) (lf 2105581) (lf 119852807913500) (lf 96762929217544)))) (node (node (node (node (lf 188423) (lf 15569977352) (lf 188423) (lf 188423)) (lf 123709085524113) (lf 3326217) (lf 1053965465221333020)) (node (node (lf 12819095707) (lf 1071984265803972646) (lf 12819095707) (lf 12819095707)) (lf 15101305051) (lf 3359079) (lf 8412724198492798189612)) (node (lf 11745452199) (lf 128108608643239) (lf 9060679720) (lf 1053959967663112256)) (node (lf 98531217785703672605851654) (lf 132507057856721) (lf 5637472284) (lf 1035947769116541018))) (node (node (node (lf 3020136461) (lf 1071965570347876374) (lf 3020136461) (lf 3020136461)) (lf 12544308438262711230546) (lf 3244331) (lf 8053506088)) (node (node (lf 124256223805603) (lf 1071953475720118320) (lf 124256223805603) (lf 124256223805603)) (lf 1004422578034032798) (lf 3391859) (lf 128649974513718)) (node (lf 131953275027600) (lf 61030076604459) (lf 9060679734) (lf 1053968763756265536)) (node (lf 48933703852041) (lf 811091) (lf 1080958476085461020) (lf 792710508083281932))) (node (node (node (lf 1695919) (lf 114355115524128) (lf 1695919) (lf 1695919)) (lf 135254830145734) (lf 3227975) (lf 128650914381864)) (node (node (lf 1400875) (lf 8191264204709729747014) (lf 1400875) (lf 1400875)) (lf 140752589668560) (lf 3506557) (lf 1053962166686400566)) (node (lf 35738356211759) (lf 893029) (lf 1080973870792310856) (lf 981894677983346760)) (node (lf 7315480645) (lf 974903) (lf 126450682822684) (lf 108856349065224))) (node (node (node (lf 10256777031044682629126) (lf 130857453862948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12765561280206010400794) (lf 3359067) (lf 94566053576748)) (node (node (lf 90673421238059478307602444) (lf 127558247759960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 13134604257418382426180) (lf 5637373959) (lf 1026930672914726976)) (node (lf 1613893) (lf 132507192090855) (lf 1053965467167572064) (lf 1080989262411497556)) (node (lf 14027448519) (lf 7449862207) (lf 128649974677532) (lf 891820483057057800))))))
set_option maxRecDepth 524288 in
private def p16041 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf6c20144e389c6130a182c305133b24541f444198832018401b8154929b0f341f581571299266e0ab813112392426484834293330e4422ec4110995113e23984aa883f11740ce427584ea113c20f4421804e096220cc03902420182204c4090831082600f8420834f08240d341a5840a06924cbc343132b05744c9c0df029d05061dd8400827b0504027813c93230ddc1c8498f87e62634153846f1216100249ac3f304c224d24c6c23104c208fa4c5c231131513b624884ec9317098449c823f08e613a2142c237050926261ba8402930f04840b1498586ca0ff20d2c1790349260e1b783fc93030bfc4bfc493095525f64bb824288d311a40f2497b897a25e6208839692ef11dc26b490f86a6243a4bac471092e0bfc1df823c92e70cdc1844971880e0874170496f897a129c1a2496d898e252a4b5c4c707d125a6176834888d3127c234496788e608fa4b2c15d02a1258e26283e6891f12342478471098e08fc1de83e692c30bc41778016920f0a5c4834423826e108a272c28d09c925464a8816a92bf04c407d495d81ce0d2a4adc28907f9256621b83f4927f25341f3493181ce053a487c033006222a2484c4c70955241e017802d11ef0564046c0af0119237626383e691530b9c1a244e5846609fa270c2f30691067e00d81b1033e117622e802a87f306c40db88a885bf0b7c1fc82da89bf08dc14f82b1050513261b384c885f30bec17c44dd89ba07bc0fb88dc89bb23dc0f688de89b705dc0c7422980be08a226cc1ff03490036039800c89ab0bb418443ab823a04ea1d1c3ab07460ff21a6c2f30699134e14c83f489930bb41a6439f874a0e7c1fe44c182e2063a105c20b02e206920d4c1ff035112ee22c83f4896708741d94303924a0c0a256c3f508b205aa214c12902c500860108428885b024c216400581260012014c01d005100ae00e802a86070f3c18140cb8042032a0cfc023033d0676011819c819b0084066407f803e01fa121c3d1048509061e88240847f0f4411f43e9879a0fa21f6c3cd07d908f61e8823c894724244834305879e0c1217fc3cf05fd0c061e7830089331324251444b8992112a249c4c90931116e26c84d488871364221443189b210c2008c4c10021116622d84588893116c224443788b610da248c49309211216249848488f7124c23d4477892611da236c49308d9119e2498466886b124c21a44a7897612b2252c4bb094911ae25d846a88cb12ec232449b8976126a1e1c4e50785127e27284a688fb139424f444f889e11f2244c4b309111026269840887eb13841fa44d789be0fd226ac4d707e9134626a83f4897b13741fa440b89b60fd21e1c4bd0785004620580108813102400840b180c6007405844bf807224c20ecc03b03b1011601a8044819f009406741db8076076a069c02501a5034601280d081ab009406a40ed807203b20d2c0270349010601a8040808700d40214085806e02120d3c027034d068e01381a2878f05e41e340b1816200a217cc2f9002d06a601381a88953068412e442582460e2a023c425008d117e04c800288bb117420b442f807610ba215c3cd121d108e09c80608843011c215807e800f011c210842309a2130420b845f0056001c0ce448b89521364103c4e70801077601d820703b9080610082be80070524001443d80a204fa217c1fd03b910a649f80cc883b136425f83c2801b0ea409f400580c6036c0878003803a000c245843d0196003400284288007007420e842f00051106245844092af04741c54955823a0eb221cc95102d902c621c80b081c300c4070494b879a252a4a9c157025a05b24a8c4c708a9253e1f4894d87ea131426c84d68827104c23b494b87a60fa2240c4d9090125260998168898f13242634427884e011a238c4d908e124e61ee82a70809138e27284e3127110e621c841b8982106a4a3c03b03b92516202891987ea246427146ab86ea1aaa49ec423008d01f6260845e80ef01dc20640038052000c03e440d881a011a215c42b0982108a206c40d084910b600f801900c600a4023893d082d1036206842d00f910ee268843a88bb134422e4943809a04ea214c07d005210a42688416881f103c21e494189b212a249fc43d008e103c213493d89a2108225cc3910823104425c490d87a6100c48683e6921f0f4c487444d84e6085c4974415882a113249dc0bb0795104e20984cc92730f4c2024937825605a249ac2cf07a208c42478473047d24ce1ef840488e71324239447f89ca11fa23cc4e508f124c608f80ec925f0f9c166822d898e1324247422384460144116492d87a2098c118823c9257009c0d283e3034524a6259842c924f0f3c182892587ea126426484da878f009c10281a284bf0eb41d9811d041a01820bbc17502ee0f2a12cc25f078e0962491c2d712430b541fe491f807605cc48f41c583fe009c0e281710349247e0fe81d8923b0fd40b484d709b2114a48dc28f03a60d5413d83f508fe246627284d4922f0f341f48301122b131424bc4d9092d244e07c844587ea111425d84dc92230a3c0e9827e8433086410f8060921f0fa4201890d8986242e27284e287d70f341ec83ea921305640ad867c920f178c0ab85be920b0d7409883969207240c134826b0df9240e37d82730e31240648086c504e61b6a480c26904d61b1a1f3c3cd07cd) (q (ReplayFast.packedGroup 6 0x27940df88390492159203fc2a305be10840d5807f13ca091c2b2407f85461084012807f036a2264420824d10fa036428b400580060a8c2108025000a06c40dd81bd03ee06443fb88150fa21fb4036810f049a13cc21387e3081e02cc06b80cb0292089c3fe4191837a0a8c21081b3048e0b6c0c88572837b009c1518421101620343e782c504920b6c2b941bb8546108401381bd087607bc0df8839115e09240dd41ef804e10ec15188e3116220ec0f780db021e10a416d885b059213d421641bd8546108401281b7036a226442081bd1171089e02b805502c506f612681bb81b6145a0d8c9ef00060a8c16b840705b906be2ba851683230b1c3ed40058006009c0c881af07f20e9c002841710210016002881f036620620d7c05700960e8c09f4191854606ac01383fd05ba278c1fc8191074206bc20b800c835f06bc002c1b7000906be403807f854610843ee88150fa20b241268572801b0a8c21080270fb2203416587cf049215ca002c1b511f5000e0d58003035e00340da81b1036e00144f588d705aa2352002c1af001a000c00282e1036e06c40d5805900960ff4113807f11b100360d781ab004e00340dd81bd037e27ac46541bb804e06ac47181bb13d62332006c027001a117c476400d835e06f4001800d05aa00140d5802708be23441fe822780b2012c0c8822688bf06bc001800d05aa118216bc1ab00b2012c11341b984d6098c2b6400d8356009c47581bd13d6233a002c057004e101c00281b908be0b5c459800d11e1117e01383f9115e06fc45841b9880e015c0da81b703720b5c1fc88b8837322ec47c4005880e06ac02c804b004a06e40da81b708be001411388f8800b015c02a82d710be2104002814902c6231a22fc89b05ae22620dcc027004a06e444a82d7087506e608780db0372019422f84e30a3d06e6013883b107a06fc16b8838835f06ac0138467035e203440581b913d61ffa0d7c1ab035e20540d689eb100506be0d581b3035e27ac40044e389c6252a233c00308ce201402581ab00b2089c40781ab0096016411381911245203e1cf8807804e20440d78806873f0b541cf4805809606ac02c822705aa0e7c40f47ef86da0ff2010c0d70041119e0d58027103a203c0d789eb100911860d58059009601fa1fcc057009604fa115c28d136501fe1cf82268007118400185830356016402580250ad209c403f87ed08ce200c0d68187102a207c2bd83f90455119e0d589ea87f3270419888fd0af901fe00185830ad209c423081ab0026063c0d881b503560164025802511b22354446822b075201fc1fc44618006119c1078583004e15a413884610875119e00185830ad209c402c804b0356119c1158027101a23b401289f50a31119e0138025112201f44054461901a01f603e84288877009c012889313ce2242214c877037e21d220bc8e7037e23b203fc0db0a3101f606c85188013118403e8929127a002403f40038582000a196c2e706a60c02168c2eb061509761e483c504b902c64ee87ee8007000c4f780b0822b119c26640cd8a1a02bc2aa40b1842227cc40a4003865a08440d589f1036e27dc1f684cd099e124422c82d1059a0fcc1448297004a10a44fa839f00c60094420889910fa024c00c80b3005202c420b843b019a05a408a80028853018c02c805700960094115889910fa006406c80b30052105c21d80cd027e22e2066c025113221040878005085203324fbc9f1036e08440d58059009600944fb822b113221f406c851e93ef27c40db832d0422009428f89f593ea036406e8899075222124fac86710fa036c1d4886c93e327cc1968211035601640258027004a238c449822b075222c406d851f004e27c447149f384e609b42b6432d84220cb40d580590096009c11288e6865b06dc0d580590096084411288fa86530cb41e2832893e30fb42668491059a0a241cf49ef8356278a4f6c3d308010646009836b032127ae009818e8813102401549e988e2123414982ce904f08c411e419f8496209a0b7c16f033d15d62a481330ae9219643280dd1101279e0138025036606fc3f449e593ca0984136855893cb156c131857291ff035c06c87f691fb009c4108315101910a602a80271082238c0a48315118e10a447e48bb91fe003445d49e380b2012c11249e182c224cc4efc16909df116427749dd81ae1fe24edc36f06212766175832a93af1fec18a87f29383016402589c08043043c01049d58c0e09a430d49d380a2013c1c54427803e026c2134483894e120a4e6c4c5092e0bfa0e7c35f139906a60e581a9039d27460c389cf85ce0bfa4e6c18505fd122e245834093170a4c4c549cb82b60d8c01f89c9897a11ac0f3498186b20dd417389810681271e1b982e9068106360c68016869b00ec01c834c938b0de418c49c384260e3a4e0c39b045526fe4858402937b11dc11e49bb86d60ff24dcc45b098a0fb201ac03500720dbc084494f879a253a4dbc2e7060126d60e9827a936708cc11f49b183a60d1218ec31d079526be25e8411071d12e625c84bc935b12f424d82fe923324642014393897a10441c949ab88ee13341f549a9882608fa4d3c4110979259e4b3840a92ef25dc11e49a5879a24fa4d1c11f017203424d0c35706f2116c273899e817b0f2c05e8154902f00c4086842685970b1c1658816933f) (ReplayFast.packedGroup 6 0xc29244198436088420c4a0f85ce0d02506c2a30881071e10e8335038d282e0b081688e2f08cc118871684fb09f42684a0980a20afa4dfc28f05321dda4dbc233046a1dd2241c483122126a60bf81ca85eb0f8c1e582db85ea0b6a49cc3d905ce0d4c47c4839927220e4274468784d209bc343491586a624520e3c1a1038d20ee11c82f512fd03ce1ba80f281eb26a41f640f386c20f3c079845b09a220ec25b849f072203c44ce40f381e612dc24b8941136e03d44ce481d903a26720d8c10d036124561f38915136d2366238823e8ae326fc25a448982c20dd446c42af818620a2023c04709120aba0a0c141068503de099839081e70b9c1c880f301ee15c44cec2e706851aae1bc86aa817b02f44ce4925924a273a4ffc9ff072d2416098890513fe05a2503c2e907c20dcc0648318940b120c1a043b784820edc4e74a0383a6078a352c3550d4928061e7883a93ff104422b4803851a08cc401830e93fb04b41fa891d089203e60ae899301f1103e099840e93f70584215445d88ba0e5a1c9c13102ae0e4a4fcc12f072127de117897e93e7242c4cb44b9826212e213ec47f04f927c60c6830893df0dd440a498782aa261c0a849eb86ea0f7c200420788b6081a4f4c183125925ce17589e4887f0dac4b94327864e038609380ce816b06840e64011816a004421f80e093cf0bac18649e583420c9a403c3d7100d21c61b5887093c7060c059490986c60d5434647b184662442350c35506c61a823c7c90907d1091e1ef82468ee31bac13686cc8e971d2c385474d825a05a23a5c2730df1145e36882710d8d099e3a685170e96099a3abc2930f611d363a687570f1d1d363b8877b04d61d323abc26504e21d5a3c7c76304c61e3a133c77504ce1d524efc2e906e60d0a0a9c0370072054a4cfc3d907ae1ae2076c11701d91abe1aa86ae80ef007c03b499785d20de44cb899e93bb0d541b186b08cd30d5c1a886688807277c20149d19332252a4e6c377071d272e0518150938f116c229816c90cb098443249c182ba2472357c35b06c61aba045c297011526f60b0893893671b8c0b0872a93430a94220428b85161e64148862285170a2c14b8618933b05540a8812101d9263e48a83e6811b00fc046498d86d60bac198830892ff0f8c1e548f186a623c24bbc295053a176a24cc4ab09320c624b2c08112c925be0b0891c92db04b448e496982c226824abc37102560ec24aac353133a273a49fc49d139d24ee0c38467093b26f424e4937846624a6118878c91fb0de41ed840091f706244ba48f98186245a478c3570ced23ae10e82de91cf0a9c200447d88fa130a471c15d126d23764aa83b291b3277c40a47fd92ae0eca23dc49108f611dc1ee8231054e1ff246bc3d112ed024601e809091ab265420148d187aa0fa2467c371076123361b8881491970ba41bc8340918f00fc0f248bb843a0eb2352c35f06c61a9245cc03f09ae11b40f248b3861e0c2c19b818e91630a6414e82950bf122be14e860291530a742ea4895815e12b2446c16102d50b66095810683fb07f416c407180e20102438c2eb06620c2a0dec35f0379219615389e908750c9e1f1832682f305e410281da908302140aa460584ca181241ec0030ab520ee17383530603249418044ed87c60cba166c4ed059920e61e988dc903b12ac24989ce8a83000c2a0475b815e05843ad48198472005a21cc43907cd205e1a988a8902b0f7c0b0840290230f641f4425787c6095a216c2e907aa107440243b788ee127213fc42d076a0edc1a2848304fd10b6268896f08fe10b2407c7ff101b25b4274476184de09c43b0480b82fe0c3a403c265127d201626283e8900705fc1204801810205423ffc3db06ee1002039c073027d1d2e13482730e951ff611e824f035a0b323fbc16113151f463d582a50f411f3e1a9872c8f6309bc121422d85a608b41f6475b92a20faa2bac377133d15c64bf83008acf0f4c4a744fd800613f2045c0af0115159605787488a2f09b413782610eb513d61a883530efd13ce0918386897f0a744e544b387ba263a129c3d704a50b161b482c488cf0d4c4e84461880e12ca22fc351138d11060b0893288770a4c4c6431f86ce25a2113c31f044d10b61df827e885308541664427888a03ea20fc941096e0e42003c11901a9000600380010016107a20bc2ed08270d9c185440f872e11741f643a186b60d541af87b084a709941188252873301cc16f438583121e121c1c5b9031216c216dc2f7002d0b5e05c84be80ff219406d807e8597101c3f742c98706017c1c242c581ce041a123c377080613a4225849902960f0418c4227878a0f2449d811901a107be1af82fe837b0f5417289cd07d106ee0dd856904d215920ddc26f04ca15ca0dcc35f122d02ce1468233047900860598020836303842208816822b25b422a410f8262055c0b6407f81b221aa03ec39907f900361bb8161133d001608a81c080070014144800305461084006829f00fa01fc08782a90acd06460cd8892821f000c1518421000a0a24006829f0356004c0c7807d00fe0094118823f08ee1334065851f0306200c44680d910e1032e1eb83e680ff15942b885770a6a08cc1f58183082608f203ec1b90aca09c42bb400d93de000c1518421004e0b7c03f800d0876032c471885b059201f2065c1ab004e))) (q (ReplayFast.packedGroup 6 0x2e40a78155024a027c0b1448383a6120c1a0432586ce1b1a141c325050519d60ad81590ce921461e8897c909f0dd44ce4425866e105a1dbc189076d07fe15b82df03fe0962094c4250252053a3ebc96111a11f561b1869c8fa71f4c3ea87d701b2214a3eac0dd01ae1f523e9c8510fa6036c427489f913e21fc06c882291f306240f748f58342276224cc8cb05d2126245cc15b06c622e2471c35113bd23461b7830e914b25ac22a44d586ce03ac0c684d4913705843a6488d84ca08f2445c0e709c108f61188189053208f243ac26904de1c1a0d1c17103450a061408084812707b404981b3049621d4005800e90eb06cc049824b00111b1e176830e833b0da408540098012067200cc06500310c76190831c88fb1cb4137870c8413234423e82e5063502ee38485190e0d005600a80bb0d8e0652007c2090012003c0ce486f82aa027c0a745af82ae05642d748698462099411f484983a60d54502827a90870a7c1fe483d86ba266a41cc0af138d0c561ba83148a970d5414e845a89f7152c14b84fa8ffb263c4e7403b807200ec26442c581ce0b143fdc10900de01023f2c35113491f860ad829708b51e3e0c489ce82df0d641c8406780ce05ba182c359060918e617289ac8b070d4c492458187b21ff21a5c2f3069515fe17483730f1d15f608388e3029d0b6606f82d88af725d44b145758fc206dc43a457386de0b422b4c36f0615156e10983968a6f02844e5417d846e05f2058c53701621f9229bc53701b60364437453790d2037444445358c7204cc347452788ce09c44c74519846a26d2282c375068513861798a2088570dfc270402987a20a6c22d4019803200a2015c0190055047e13b80848053037401440cf87b20f5c36240b98172047c0674227844e0c3a209c36708250ace1fb81068507049c06a41fd856607f4141431784d220e207ac23104ca03d204ec159111901b625284ea800b00141f3402386ea0f4c174894b0856203418a84c5099602744a084a508220c5c011806c88c70f3414e8159137110fe132853707d910a61af87b288270bb41a5431988e2118a127c2f3036106ee01382590a6906e6012889b0292210a0d4c295085102de118824e813314642c184130afa026405b81a90a9606e409583d507d2133c22c84c51282000c2ad83370af606ec21f816902b214120ddc42b02ba053c06f80e7133a15fa0dcc0030ab6026405b83370af6104c2be83d505ca06ec18c81b9004e035c06c89d68633000c2ad8099016e0cdc2bd81a9082615f41ea83e909961294172831906f20b142bf443f82ba053c1bc80e70afd06ee001855b013202dc19b857b0352104c2be83d507d213141b8836d037615fc215815d126106ee4a0899d01be041a0d4c4130afa000c2ad8099016e0cdc2bd82e507aa149c1b088f8816f104c2be83d5100a06a421082a3016e138a0d4c4130afa0f541f484c3121611c4001855b0132016402b80270ae606a42bd81bb05da15fc1c5837911fa212412688f48353104c2be843f0826000c2ad8013035110fe172849702fe07ba0ddc573087e05fc2b481bb0532209a209c413013114de2628471104d104e01380250006156c19a832906e210ac05bc53702c2152a04cc5370b02160c05b857b06b202641b883d907d2132c20883910266152a05bc0b708260ccc41e4413816e0bac04c805900ae104c1c340b78132016402b838880db0ddc1ea835108be0ba41a189cd13a207cc18c80b700d90c56097835d13a106c61b4895c80db01b40d840998b02015c025854b027e04cc04c8025004e0ca4001855b066615ec1ac85831296130c4e8890b06ea15fc4528536813316042a581330096015c09f857d062a222c063858306760f540d583e90996130c208890b004e1ffc1bb8575116e20d43fd8395013209340fb8a1c911715f42c0854b0266012c02b813f004a0ddc4454315804e009446088b5062a2222452c54b00ae0154013802505e613b42b98163105f058422088a5049a20ba045c1590115076615181d894430d945104a0f86a6283a4cec3531339273e1a989ce850b0a7c142440d86de289200fc01f0819002600f8008945b0a3c2054a2b8266117622e83e893d304cc48e4951853227a23fec95107d10b3e0578297059d0eb63fe83ac8ec31d843a882730ef128a61aa835b0f75063e188830b05de063a513c23304811d2e15182dc8a2f145c3a54a2585e20c2a511c2f10d8d2846508826504e21bea142c2b1050928861bf834a943f00dc01c81548d8f0dac36349b7807626da504c9f50385014e14982d280930124029813a823b017c5044117822e04741a5494380b6250a1d5c9d307552826028813a844b013c02f822507611e363c681d30f2926de0b980168d8f005445941d983e613720bec17d03b1145e28b82730d8d1d360ab874c809b0134504412982520e2a133c25904cd24a64db89290eed1b1e36186c704de1b32216c3cd08591dc6151880c8e971dc436c46fd8dfa1c1438a826d0e691bf63a5827104de1bf250ec0670003008c0004a1b8c961944131865293db084c4f64a198cb203243d447c58f8a25ea4f6c35b12f5203640689ec921b05844864a178026009c0ca81c8942b004c01381950395284e1ba89fa8eb3284c13882650eb1284e3a8826b0ee5284637c826b0e0d073e17381ce8a4b) (q (ReplayFast.packedGroup 6 0x86200bc001002d05be2d785d302b619b20b6c1d1050d057e44686fa82930a640c481bd07760ef424e81ee822b08c449f40cd91b6234c13c884a81970d7c3b340998eaa06243b4406780020be200dc01b00c6102202bc159052209f202ac4071175012e1188966804f03241234025826605ba010c0d91059004e20389ba80130f54009400386aa253a000c0030002158400180010a6200841ec800902560fa4267845909fa056450540098006000429880090006144c0108525025a055c1ec83e91336133a004c00900960db4020810a80270d441b9899880130004001855f0a62008402b804b004a144c09f88110266130c485800901620cec46682eb000614c4010805700aa009c01284ed02c620bc2ac40098006157c28983d9004e0094009855d03260cf41ac88ab116a22243fc845d03da032403340018012000406580210ad614042b68159053a0d6c049c3d9129d002601080010a020564065856d07b2009428a81bb013202bc3e9812b001100ae1f388fb098900060658027019a00ac08a81af0002142c281825904ba0a8c102880f0a1100060e6802107b205640008009914a05b2000c26f01320f641f48057009604fc01080a7015605640018027004a131426584cf082211640b4815f000220b444080290012024c1a781f71106248c4434001804e05243e688311052000406c81f903da0e5428e41cd8042056402b804b004a0fac267845902d204fc4428149106506be01580cb04ca045406683f900ae01540128885106605240b188a6822b00ac06680cb0042073414d811502ca06bc11ec265135621a20d7c1af004e096415184e2822b032c0158021019a07340ac811502c200820e6c4f70266142a015c0cd0196073411e80210a1a000c02b804b004e009428f813f0192214c41688810fce02bc055888510c6092c13a802a847b165c11e8020839b03340108597039a08f6099851e839b008406680cb0b2e14340ac858f00ae012c012851f027e02c4199858906b200a42298a0a819b06ec04c80cb019a08f4155858f04de0732155c33510e2285211ec0270a1a142411e83351351073601083eb099e116442841bb843a06ea066c0cb07c2009c01281bb043a02640e681cb142a1b1c0bf825d047a15dc066851f04c2032442a423d84de26ac3ab41cd843a02640128337075207343e9851f037a146a0e6c021015e033428381bd86be15ea0ddc027039a0cdc50b40cb8196008427c81590a7e06ec29e829d06b6159a0ddc53f004e08740e681c9066e0cd40bf8539037a14ea065c53303760264130843b08ee1334065853e8377008404c81bb054614fc299829304de123c16784f883730d7c31c4135853610fa02cc835116e092c45f40218372008415e854880430c5c0dc8555071a016402b8027047a00841898377071223bc126884680430aac15683d30a9e00841b883288043009c0108845049a23b2010c54f07ce132c208854109e2009c01283330a9a14441ac816f071e04d410781c902fe0c1401083ff81ba1fb2194c541004e00941948511066615341ac83ff13a2208406d889c87ff0a8c02b8055004e0ffc0b188c3106d08f618b81b90aaa0f4c1f384c3121613142388541004e00943ff84010a9e0dc419483330a9a08f42a243178aaa06e415e854904ca151215ec027084209741518555040a203c2a74205804e009440684ec8373154c0dc85490aaa0f4c15e809909f608141078421054624bc1378544840b150410285548373154c0dc82bd8aaa150410e8205804e27140e48337066a05fc2a681bd0a9d06e602a852f048a016404c82bd054e155418b8269037105f61ad89c2801f1a1c34982650d11002e102817d078d0026007800b001101de0178076919304b409986b2918b0f3c1e887808b3704cc098859a91872314126824911852316462824b1191277e11a8708847708ec1e549d9903212a211dc23b002d12b60b08159095907c60f681f103d623824ebc6610c7a04c4323420d841a0afa0d4c2a3035115fe1ea857e927b08841d848af853222ba086c031021a24f2184c36f066e0c24206818c939b039c209408b81160a5c4ac431986be0d8c35441c184c624b418c81c08b070f3c2c14117822e01ca1cbc215072d0b4619982d08f0f0d543c349cb85d623420b5c5a9026618d208ac11502d50c264b08308938f10344f849c5804e07342a04895852e2252104c3d504112146057809c84db060c13688508f9f1f3c39845658f5a159431a48fb86be23ea4b1c3db12c511ee131847a89530f8c254409380d6024a473c3dd11cd14161a885048a330a3c28c41fd853e07f247bc29711ed087e10f82de88570d94215480787a2201a482c15712090e4e1ae839291670dac459493f86a624fa046c157011920761a9881c85030284140457b852a0624137857a845b0a541af845a82cf059c11649b981920c6a4daca2501a126761f384c508e221a223dc29308f520361b8880c89df02bc2774979888204cc4bc84ea92cf0f444b3499993320fa247dc29911f5266e22c8a0a931f09c44f1497f82b60d74205497d82b227a2277c44109de02724bac9750f720de43dd497586ea0ddc3db496b86a60d8433d496385d22712222c15b007e0a7422280fe92bb0f3c1e8874e8ae315c41c7492585d625fa47ec0eb017d1b1e1b5830a824b) (ReplayFast.packedGroup 6 0x1ee173835307b20fa448b84c500f619cc129847110d20a6c2ec407b87b20fa4262807b08e2125c0af866280f70f641f484c5000a01ec05d82cf0e4102ee1ec800507d2131403d83e9098a11c41a984f7129e21a4297853b07d101ee240821d0c16006c4b882df05120a8c1db80ba80371c5c29840058036240c1ec83cd07ce131426584c3099a129423c807b12ee00142bd81ad129e0d5c2e185ad0cde19b409a814702fe263424e41ad85fa154c23d816e800b0f6400d890307ce131403d8471000a1c6438381ab8eae05fc102400580f60f6400d89770356000c1f8897712060f9c2658465098a11c443482050df21c2c297817f042e1134002845d0386190412680dd105506ae03d83d90036240c1f384c512ee132c252847110e221a405bc6f90e1e0c6c320407b87b2006c48183e7098a125c03d86fb0e36119c383407b92ee0f6400d890307ce130c23c84c508e201ec2a083530f9e1bfc386892d054e02dc0d6892e80f70f6448183e70a4e131200dc01b07b20f341f484c5099612941fc807b03561c842bd836f0c860b4430d41ab92ee0f641f484cb094a131423880c10b5611c44bb80c105fa10ec2a940c190d2091a03dc97707f20f641f484c3121613144a08471079a141c1aa857b129e25dc1f882fd104e05fc4c6859680370f6400d83e9098a0fe431283d907f225dc1f484c508e21624292897707b20fa426285490a75006e1ec83cd07d213141fc89770cf2152c1ec83f907d2131431283d912ee0fa426284710a4a25dc1fc83d907d213144a08497139e0cb4487854905fa1904060854302fe06ac0c081cb03320824387833510c2211440f807b00350826064820883970db40e481cb075201c4085467987d213142eb85490ba919d62ce85e3140e177a31bc0e5010b0554437808482bf18dc233815e8ce719bc49c86408cc718c43864527942211c429386368c4b189438d4639831a2342123c36f0a8e07b412e82470e2619041998a070e1d18de386871b12a21bfa293c471092e18c4293815e8c63073c37c462591f61c1a310c9970e01186e503871c8c170a7c165460986be1df2302c3150b590c9e19983268bd300ac38945db8192258a18dc2e90192066c18d43838832030c23183828bb316b4061859c8b8b00ac32042d985b200222e1c35706a219f22ddc1d30e1116ae4a787e506ae19f22cbc9970a0110e621c86248b1f265c3a0414784620f640a3454f86aa024a29cc4630c0110b60ac81570b61094e2a78538828f0ba4216819b0636051c1294589898a1c4c39982930a9115fe0ac81570b5515ee33885d70e3215de1ab87e0829309bc0a4456d880e24f22b5c3510afd135619984d48ac30ae416f455f879a23122aec3cf0815059e1f98166876f0d7c1db449986f212622acc29d1171120e1aa8482823304644da4219807208621c4c28f10910b161b482c4811b0a5c0464205806a0812134c38904de09a42fa452787e6149c1de893a8aab170c0ad86628aa719d42ed454f8ce2056c2eb454d8bfe21a430545498462236208ac115133e00ac17ec66f02b6175208ac2fd07e6055c0ac85b3070604542d845458a8a19ec0ad85e08a8b055c0ac85bc8a670fa429982cf12aa062429745338a8a0fa4299854902b200ac29d4549805617fa2a2c63102b21d12299c3f10c4e118c39c42038a66080a2a0c9a50126240229fc73b0efe0b6c314453d810a261a29dc2cf0e2114e638380290bad14ce2718387142613da298c9df0e0d13b614e84ec8a5f18040ac87128a4b1c6c434870c8a3f18840ac87328a3b186c0ac872c8a370dd44864515831a081221cc379121902461f38439098a04ac21880910215142628a85090da1145613782690d9d144e374826f0dad0c5e14e8316870f0a7414c85fe862f0a6418b420385320e1a093c97309aa049c10145118bf621a4303450d8e3a0564304432783421034175832709a90e1e14e86008407080c1c3450b829e21bc0b1450984ca1b6a283ca1f04b9140e0d0853704b102ee05d871087af0a6428143d587aa0f5a281c29d0bf5123e19e848f0bb9140627e85bb02ae177a27ec15902b619e227dc6e504de1b4a27cc29505321b4227bc299115113c64b588f10e7113b614a861e89c70a6414e85c688330a6420c44d587c623d225fc29d0bb90f5e1eb83d90db9127639f83570cf1123e0ad8676888b056c0ac8636887f0db40834423880e210a210c70d04e21bfa200c9a3080107f61ad878683b7137c0fe81da88330a742cf440986de042a200c0d10232041a114c04f04510fee339815b0bb10fe643a871904ca1c2a1cac6a104de24221c4c6050bf10cf60ab81590b710ca60c1836311ad0c5e14785f6862705642a5430986aa0d7c3b243058a9628b42fb42b586c611120c9c29f05c20b7415a819285f320544ab8a0a85eb1ad42e286c305b705640144239847207ba167c4c3121613144a0884f057b26544c442ad842a12fa155c18912a909f63a58944847708ec2f34279879e26b213ac3fb021508ee2f982650bd101be1eb894e808701bc0214001800208ea12fc00113b109760008308848f00044e3421980021352102c0010fad07e6000881883ef000416d41ef80020bd20f6c00112c1073600089b6837b000420c418d800206320ddc001084506be000825e80c3000403041938002)))) (q (q (ReplayFast.packedGroup 6 0x50c015848f06d606b2002c00f07d6132c23284c508e20f6407788b1000a22c41b7815901f605641b7807b01e206b429740fb835a17e2078c36f10e2288c200850706de06b40c7859f0bce0814108817f141103be1ec80ef11620012077c003001e0fac26283d907e203bc0af802b02f903be1ec815907d61314238849701de03ec0788611045617ea078c3eb0986242c1ec802b0bf226842fb40ef82b203c4077851c81f708dc07d84a9087103ee50f83d90ffa00ac0bf859f03de072c2fe8199041103be07885fb01de17b2078c1cf0056179a03dc3f100f500461aa82990125003e00183d9001e00441aa8977134a006e1ec82fd07ce287c26284cb08e212940d6836b047e07b44fb813a802325dc00783d907ce1314265841108e20dbc001801101e2006c4bb81ac81e321c451180d312ee0dbc0d6887106de1c2c320870f0df20324108818f13ea1fb2008c3d907ce131426584a508e20dbc2838327035a02da007c3d9001e13c4008872d052a123c4d2401187b225dc002855302920bf2007c3d912ee001400183d907ce131426184711282242c007872d0e1a031439280110dfe03be0c1875680230fc400840c588e208aa008c237132e12a439b400f87b2171401583d90ffa05fc1f384cd0922131424b870b0c6200240e58259035217a2004c19903420824387400586aa2692001c355000a000c004800f0022031409a8167012503160ac8157085a09942d9400f8012000c002800f072a055c044c8b101250046004800307b200141f484c5079a1a94008842d02860f5c2a581928023125c16d808880130f6400283e9098a0f341898003018a09c4132800500120f641f484cb094a00441b7860d047616841a882d1140e143409a40c5800a000c00483d907d2132c252801106de07f409a81590a5e051c2cf82d10177281c2fe401187b20fa426283cd0a0e00441388313047500461ec83e9098a0f3418981468013000c1ec800507d2131424b8009074204d40ac801101130994044401187b20fa4261890b13de14ba004c0ef00060014004860b062e0f641f484c5092e0f340088265062602263c7860680230f641f484c51282130c1e68355129e056427f85f50bf6167c2fb82e712aa245c062823503a6060400883c2801322c400183d9000a0fa4262800906a6253c0ac826880130f3418989d48007001405d80090006022414d83d907d2133c22c80f10a36226c2d340f18a3616fa044c0bb000600241ec800507d2133c22c84c5088604540b480891136193a044c3ef07e6043c098808901fe03c407d41698a361a3a08ac51b0c01000e00481150006059e20382891375002608a80bb000a05a41ec83e9098a1abc0a1894f05b6059c251813d0b3622f400483330a0105a608a80bb0006001402483d902860d540b3c3d907d21314238894f129a0b6c2d789510b65050e484842d129d03c606f814f02ba05a40788534822b04541f780bb07b200141eb87fd0706245208ac0bb07b200143528114817700140a180bb04060f641f484c508e2059c0c5c36f0359059e1b783d907d2132c25281fd129e14e40ac859f081e281c10985fd05a2179a05dc0050286000c283816710e20f641f484c506de11c40d680ba8287000c0a1820302cf0a24165414380060f6400281430742253c0ac81670056146c3144167800a0f641d0894f0a66059a0a1c0ef0c16050c1ec83e9098a11c41e68313005614420a1c3d907d213144a083cd06aa253c0ac85fb0bea13fc2fb82e70ffa245411a81d3083a06040c58011828600420d6ca1f048607b440541938b3e24e42d8416789ea17ec089c1590125000e002811302ce22c41ec83e9098a11c4001815902ae10b42db843b0b65059e01a88b107b20fa42628471040a05fc12181670a9e057e1f881590bf2167c0af853882cf097443880ba82bf0854207411582ce04544a74113800a044c0af417d8a3a01ec29f415f9162153c1ec83e90986242c0ac815e822722c41ec800507d2130c48584c506a6253c0ac88fb0bf226f42fa4011921e283c40b81130021059e352833d129d057e30389bd0a39051e2fa826b047504d6101809281830d5423140bb87b20fa426584a506aa118c2fe859f026a17d42fe819b0bcd01ee10a816708b900161ec807b000a0fa42628471017603042e18253028e057c014895102dd057e389866f062a19020a3c5e30c0a167209dc15f0ce9030605d8a1107b20fa4262847106de030409d82eb061e05fc0a3829b0485051e1f484cb0822006e389801b0df104ee26584a50276051a060c3d907d2131423885d70baa25442e940bb87b20fa426584a5098a11c405d80c10b86094c27b894f10d20bf20afc5c3016e00a42518445140e13f2060c36f05a202dc14d80c1028f1c8430d86428177175c2ea85e30b3a19d413283330ae616b409e812f117902de389870f140e190200dc37502f90016002807b009221c41ec8a1107ce132c25284c50176006c05b867106ae094a05bc3d907ce130c23c84cb094a02dc14d815f134a05bc0a3850082bf0d5c24e81470cd9006e1ec8a1107ce1314238860b003604ec383829b047d04ee26584a5098a11c41ec80b7053621a2024c36b080e087419b850708c22374024813b043e064c026413585d226e205dc59d0bb6177a03dc07b0e361c342ee829b0479) (q (ReplayFast.packedGroup 6 0x11e1e989550312008a007c00309f2003c002402b88e2062a007c00f000600ac284851700360dbc28383270a2613ec16c856a80570fb41f88003098a00ac36886bb05b6172a015c4c508e2003c001801b0356008e35b81590b8d003e00184f906aa159c001800e803715fc2aa400f801e05642e585cd0292171a007c6bb0d7a052435b400586aa159a001c00500060e1a002c3d907d2131c0028003079a1514048800f06c6008a007c00f06d600ac2038003000a006c2a283d907d2133c22c84c31216131423882c10a5614a42de868d00e6091440a8441013a282c17c81fb022202ac10e868304e2060c05980a7008d01ce024807281231abc20540738d1a1a5c4a886828057000c27683d907d21314238800f000a008c1a78909072a06b2011c003000a008a00dc003000a19ec1b18022801f00140018545001e189c00d829b0ef9006e3528092801f0014001801b001d008e2a28092803715141ec83e9099e116426284430d4a006c011802b0e9a04b406180f88057169414d864c804716f414d868c80370f641f484c70ab900161ec8003000a0e1c00d83e9098a0dbc267845908e2008c089802b02b200d42be80e5017207b41028017031a05c403981ad100609c43ac80710eb901ce1ec83e90986242c001864d03fa21c43c180c900e6283412c40738ea21d640c887728057056401a836f07d2133c22c84c508e215f40728205031a1d840c58091015e1de2011c03506de0e1c2ff81ab0c3e15340f680711006185200dc003000a0f641f484c5003600ac304847109020e1c1af80230f4a0e84305879b04660e84115824104e2077c184827b00a7087415182de804705641ec83e9099a12442628431015e09bc029858103c20574011402b800a000c1ec83e9098a006c0ac83870acd008e40088f680370e1c31385ff06be00460c48008800b000c1ec85e1053a003c0028711047a1c7c03887270e2215441b783e9098a11c40624005801e000c1ec8731000a1c42007c0030bc20a7439c835f0e2206241ec83e9098a002624b847105fe0efc120400587d2131423881aa8007000c1ec8009001e1abc10180050022024c0a183e902b2055c25184c50b6a125c23884811282074c3d8822b00e6117c04082710a0205542d782d709a90046007800904061abc1ec894f00220014001800f0012080c17e801b04e2008c0b785030a79004600780050012080c35783d9129e0fec0e98010800b000c002800f0012080c35784df056208dc0bc82570056024c0ab86ab13f500ae0018237000a0ac426f817904ae002400782030d5e0f644a780238946140401184450b39004617e84a3091e06244c0400f800a000c00483d9079a101c007802b07d2131426184c71282242c05b80ef0022153a077c3f110e2165a05bc3d907d2131424b84c7079a1a94039809300230a640084073885a1e3c19e402b80e60014001800909ee0f6417e82ab091e0dac00d827102de0cdc10e846100aa02d41d5400f853e0ac416e400980060014004800f0056080c05b854e818b07b440140b787b20fa403884c31216056440a89ef06f218b419380b680570f6400483e90006003c1b784cf08b2001403884c31216101c28388710056282c17c812b044201ea044c271035900ae1ec83e90986242c26584a5098a11c40ac802b102a0de42f7898f0c2500ae2fe85db0b3d00461aa8304801f0f6400483e90986242c2628497000600441d082030126003c3c789ef0a7d00460048003000a182c044801107b20fa42628481092e05640158471092e1e3c2f6898f0c2100ae0ac821d0ac21e3c01586108113000c002840706da00241aa800f12b6024a007c3d907d2131424b81590bf6003c0e785e680130024039c4f70a9d00260018005001201cc04480bb80e202de01a836f031e18dc0fc81ef06750226039800906de00141ec860b07d221c41f983f1098a130c2388941121602240d682710c4102261f885bb11961c3a039c00907e2000c00283d9064e141c1f484c509862504485807307b20fa4261890b06ea27ac4e882a30256087c03dc041081101ce1f8858e80e3137c158817904b10026002800307b2002403d83e9098a01cc038407b801200141ec860b100a01c624b86630f1e125c3318421018a1c92004c00500060f6403883e9098a125c004894109020fcc039807b0f1e1c9411981d304f6117c15187370342096203dc53b0e1901ce26284970012132c252894109be0ac411b81d102f2095c22f80b70f1e1cda038c003000a182c10e85610a7900ae3d88081130d0026389878f0e750016002800900560e54044402b805605640ab85b704de10b2015c55304de0bf2004c0091162153a004c00500060f64004815907d213142658497094a00ac2fc82710f1e17ac28e85a30a0e0c9c28f8a070c3900ae1ec83e9099612940ac827304de179c2cf800f0bf6141c19380bb0a5d003e0ac859f07b20fc44aa817f001e07240e5820f145614ba007c199034208242fe400987b21bf41f484c50996125c252800904de1e3c322847d0a0e0c9c28f8a070e5d00261ec83e90996129437e800908fa141c19380b6801319042a383d907d2132c2528955001205fc0e481cb045201cc03880b7020a039412f400587b2003c1f584c5000a00ac4588011028500ae23883f302b2055c2db807b0946) (ReplayFast.packedGroup 6 0x2961b681b90f0a0f4420387430b22067409581bb07fa210c144879f036e08cc26b8485138224c43db89111236020415180a4833b0db40dc84070762083c10e81b7033906e63a181590c5d06763c2876b03060a641e8840b09ae2724239846d007a08240f1819d03a21edc26f81b8836f0d7c1aa87af139a1eda0dac77703061d7a010c02100e506ce15382cd11cd01be03781b50fb606cc3ee41b5836a06dc42f406f90b21f640df885a809301bc02440cb8be2032c3b7870302b2159c14d87528197032c03e876e80e301c42ba81bf03661f7a12bc69b025a1952125c355119508ee0ab896c83f31e7c37180c90cad067e061863e804300840cf823b01ae07e412587ca84771f7c12587c8833f01fc06e80db033d008611d824b105200843e6425383020b7a02fc05f0879046e0a7811b0a1508f60d987f4847707e4435422d866a0caa011c65d0cbe0ba401142279436192c32886530c7a08c4194421f825a0ad208ec36f05e20c3a08cc2990ea903464a1811d057d008e32986570046197a00ac36b0232089c00a80d084131dac3c989510f0906e6501879e82770ba41c4411786c6076a087c35d06ee269c4fc41058c8e05642d440fd879e08b207dc3cf053206e204ec09d0f5a08443b740f580b601741c5406786c203ea01bc0e70a15001601b807d000a123c1628002806f001403e83d70ace0d8c01b800307de001403e82c5021e03d434a4037800600dc162807d000a123c1eb8566806f00dc1b180fd058a0fc4002807d0412094c12b875b0cc900de082894b099e116401b82c506c60fc407e800500fa03c4332821f080e282c1328085025604ec11d4037898a10c41f7834f07e201f414282b1053e00dc040808f00ce00f416e82df080e045c0ce80f0820b001403e82c504a503f6001800500fa03f4162848e81fb0b1403e800507a612fc33b8363129d008e154823c803706241204011818603f2002c003000a006c1ec83f307e20fa426282c50022041200dc2c500350016011826904be138c1ec83e9099e116400181610e9a0b14002426989ee008a132c985030223aa12fc25f0832159a12fc00300fa0b1410f425786c61a7a129c3630b71001614c8004849b0bec47e4191866a06420edc29904d9022e0ac808a824f0ccc0934097846e076a03bc09700ed091e14c83b6848b0f6c24c423f92820d0a11ec235071108ee05c8072843f0d7c10f420984121a7a11cc07f03f21f7a115c33313cd05de14e88c682e30e6c48f831e80fb287c00182ed064a105c1b3809311fa073400b818d063e05dc0ba8171063a0f9412c833b030201f2114c03f0d2101561b2837f066a015210fc3630c7504be09789d684171e443ce85190f650826137868a84070dac19b8460832b05dc0ca41fd8b5200fc31e41f980fe1fa406b87f283ef056444a412f91921d24464812e83db1d1c0e9872a826f0d54214412f825e19fa090c36d026e048408341e181ae052a0efc3330ae50226199808881f7030c07d41b9831206e2069c36701a6024c51241cf86c60d6c359418b86ba062a0e5c0e70109072649b824082230a743174099822202620e1c3cf060506ae0e9827e83531a4401f8602834b00d40f6413b827604d20c9c35f07e906461bf82f313c9050e4e9856c81ff03fc0a1867e817f1db40e9875e81230bb405f80908317055c25c41818a6e0a044c3417d853a00fc2134179834a082c1a4416f842624120b4c74702b218ca0b3c78906f21e120afc35b06be1ed20a4c3bb1231051e0a381b3037e204a0a3c81b036e23a20a1c15702b2170209dc31904e2043e1af810e826b0d7c1b18680822b0dd43c541138ff6041a088c18503061e02087c3630d150276109809c820b10b417e40ff82b6055c2f240fb879e0c0207cc1890f1503c61ad835f06c61a9a077c36b061d033e1ef80c9093103161a680a681830f8c0fb832e81770b2444f40ab87c2032405540b7801e197a059c171125502ae0e98498814f08e400b409d8ede08543b1409381720a0c2094091864a07342644089878e0c8c18f407380e623fc3f180db10d901ce44283ff10cd01c63f1887d036a21da037c06f0fd606cc3f4406f836e06fc44840498fda224c0da88988003287c00040478f220aa43ce402b86ea15c2007c1d30cad001614e85b08007000c00285cf053a00ac001800f000a1afc2e7815907a6252c4a784c506c60d6c23886670de6182c28386d50dbe263c365402b8006001437686bf0b9e056414e802386be159a007c003000a1afc2e786e7052e003c01186670daa09bc1b1846280471b5413783ed0daa00ac262400f8006001435f86ed0dce0d7c2e7829702b2159a002c0050006138a002c00306aa01bc0118005001e012405d80468047000c1aa802300df006c2b34023801e0124023803500e218dc28a40058006138c001802300360012011c003008e141c1e9835507d213141e6845b0112008a024c00309c6011c001806f0036012433485668093000c007804700de012400d83550122201c35c85c90d8a09c4231406f86de0d54037807301ea17240ac8463129e09c41ea82d1019d01ce4cf807280df1b3c011806e81130fa4262847106de022417a407380e6267435c40918d6e1b3c2e386c304d60302023c00309c6011a039c6b704ca1ae2023c003000a011c35e81590b99))) (q (q (ReplayFast.packedGroup 6 0x462878557002216144838433094e10dc14b8159006600c405a858b06d601ec2c98355016501ee219846b0a1e00cc16282ed0a5a202c03d40b58a1e155c0088585120e10d414b8159079e0d7c26b40118a1e003c2c580b50af20a7c05b859300220b2c29640b786ca02d42118578816b155c2878159005e00b414880b5090e10dc04740b5805e00cc272856e81670d141da83f48023243c258844906a61484016803102b60042055c355058a164a039c2590166096a038c5f30d9a1c14277876280570f7c015404980e2012406b80d900e608f411c40a58c8e16a4057865880170bcc0058347065d028614c89ec80ef04cc03b409b800a198204ac3df016901fe14180e080370a6400d406d82ae01b203dc36302ed01de1ad839680db0d744af402b86a200aa035c0050c9501a625389f280cb1bfc364816112ba1d3c03286810bda0a6c09a823b0c9101960328769000600de4988121006d019637f86c902c2032c2f6874f12ba0a6c1ad897d0c91018e50c86ea80b70d544d8402387a225ba00ec375036500560cf866a80270b9c0e1400f86d6108c03e802302e20054198807b003a003c3b6819b0f2a06640098258803b0d5400e87770ca202ac36c401d86aa26fc00e81b50306074c32580cf0d9900761aa805b003a07e43718245003207b202dc657003b074c513844f049500661bc85db00da2052007c0130046003c00c83a905bd006600c801500460cc41b5840702f60ec200cc02300260062007c023002605c400781e9128e01ac1cd84dd03b207ac472400f8046004c007801987360b7a007c00f00260b7a007c023066201f400a801302e2083c21783a9001e006445680bf016e00744d1807e803b22dc4df88a1067e01a200cc00f02e210bc03e80130032237c05b80dd10f1006600780230752018c0b8842f00fa0cc403d801300b601944708019111e036c0ce4019803a268c451810d08360064439406580f602dc06e887b06f21e841548064801f008c1d48171085e083c03e8331002a004c4098809017e01dc007833f0fe2268c11c4077937e01a63c481830382019612c878c80c7018c3ec80690fe5018e032806310ad01ae03581f303f62382035c8df03ea23ca02dc09501362092026c63303a61862011c01506d6063a00ac8eb002701340918171066203d41b5840703ca013409180d1066205c407a80a100b6004c19b81a7038a077415183a900fa029401181b9002a24a4076819b10ba23a444b884d107e07c403580c7019201da091c013009a0cc419b81a701a207141518171041a080403e80a5037224a4076819b028d03b603d876d02761d7a026c013143e0dac203804d01a205c41b5840700ba03b40f18573075903b6068817106d6101c1d7857301e903460b880ed13ba004c0e282a306d6101c0688203137e03fc0918331034e01ec1ed81b9035e028c07a83b105aa01640b281b7046a1caa0b2c1650f8e09f20b2c1650f86081a0d7c20d04020ec2091c01301a20dac2038921076503b60e28770809b013410081ae8027004c0b88a1f02460ae451180ed1081004e15b817110e2101c009836b02520ec2091c2b7057205c41b584070376048c110814306620eca091c2b7057206ec1b5840700c2041c1fe812305aa0ec20f2c3af073e0ec20e2c1c5080e094c17041c5838a0b541d141e385aa101c4c18942838b0dc41b584070762004e16a8012837306e43ca417b89b207140bd41bf87b6100a0bdc17b061d051e0a388ee83730ba41ed878d06aa0de424541b78e8e1cac1748379071105c61b582ed080e0ff414f830b061e05c4129419f833e1bba0cec3790cbd049e130804a82030ccc10c40bd82b2160a05dc0050ef5019e1728066816b055c09680b182c2100a04bc07d082e02c405d865f0cc202d408882e906e6040418683c9078a194404b86570466120c04080bc812f01f405d81010622194414c83d107ee0c3417784170cbe198405a811106e602c431e80970cb208541c98646820301f420b80bb016a0444058863d02fe19441e881010b5219842ac81d109be0ab432c4101853205fc32f82e903fa040205ac417016902ee20b80bb016b049c05a40bb8176105c0ce40bb882e06dc16480ba836f02c409e40bb9182208c06e887e816301f420b840d13b615a41b7817f05d6044420080bb0162044a080ca290cbe1984007837308d20d02058c03d1452037c08080b10cbe198432888e3053212bc23681e503ce0744007821509be196205dc36f081a15a4175840100fa0b8c20b8a290812042409580df036e25d405d41b78cc2197c0888373083e0d0a0cec07d12e9038651280e082930f840b083770805044608882c50f6e0d543a1862f00f61ea43c283d102b222544b2808a80f718bc3c2829b07a204443a1815900f61ee432e82c502661edc1a881488223044435683630e861974096862f02b21e141e8814992de1bc203dc36d080e01ec0ae81b90f0a0f4449881510f6e020414c835509a211fc3d888430f3d01ee3c2819d014a0db40a487af031e0e7403d810701ce050a0a4c62f053605220cec62f0f0a0a6c0ce87af02930f3c3a1862f02b202941b8838506be052413c419d8b22097203dc07b06710296203836d0f0a0f440dc80a504360ec409583fd10860a243cf8233036e1d0c26b8485138224c43db88011221) (ReplayFast.packedGroup 6 0x3d40ab8135051a0f4422d8453017e226c08e4071826a01ec08e83df0272058414683d1022e02fc038806f005205a40c4809480e302fc08e813902c2048c4be813a800b00140384029800a00a2015c0050055001e0028006800700140014051800a014203dc00500f5067600281a880db001403640a5800a029200ac0050029018e0028062809b00140264111800a04420cdc005045106660028226820b00140824137800a04da0cac00503d9064e00288c881ff001407f409d800a027207cc00501f102660028098831f00140e74169800a05a2097c005025d05ae002816a830f00142b24185800a22ba0c1c005063106060028a2882f700143e84177800a27720bac0050b0d05ce002877482e300143cb416f800a1cd20b3c0050e91059600285a882bf0014311415b800a18d20a3c0050b8104ee0028632827300143a34135800a1e22091c0050f75047600286f4823300143d54117800a165208ac0050d81043600286d88213001434840fd800a1aca07dc0050d4503de002867e81eb001435840ef800a1baa076c0050cd5038600286f681bb00142f240db800a1a6206cc0050c79035e002864681ab001431f40d1800a183a067c0050ba1032e00286508193001430140c7800a1e2a05fc0050cbd02de00286b306ea1ac2023c263001900a639e862b016e02fc01481cb026d00a62c680bf016e157c3c0802d0522056401484d109ce11fc24f86370396005c3d98997022220ec023820a817f1aa418c855f016e00b414881590976031a05bc0bf016e18ac0ac865b0f02157c14d82db08a6031c354860b0f6a04cc4b786ee818f196c44d86ee817f02fc0b086ee817f1e9c31580bf0abe07da05fc137058a0c6205bc29f02be0b2c18c40a1826627fc4a4408d831202d203fc0050e4501ce1b3807f00e501f605b881480ab061c006402d800a1cac0028657011a1e741e78619005a00dc34e402d800a02343ce83cf0c3200b43cc835f136607da016c005011a1e741e780a100fa26fc1af802d0816116424980bf0f461ddc07d878f022201543d040bf879e116c25b8657129203dc0ae837512621e82059c3dd04921012050c00d000a02343ce872b13661b8c03e89bf07be195c0c28095879e0d7c016891d04f2249c20a83c103c10236046803506de001404a80010f45025600280b3012a00341ad877700fa023404bc3d10426060c05089c9025600f4204409586b602540028776812b02340ef80b3000a01f41e8845b096e195c0888377072204cc395408d800a01f404a808d0d3a195c3d1835d137e1ddc1e8840b021e11cc0888333012e08ac0bf81c881670a6414e85f6811b00144df800d012a0014046869d136605bc395408d827a1a6c30b809b0dc21ca412b808d007e058411d80b1808a1efa04ac0050cae003c14586190d3a01f43bb83d10faa1cac09680b2811b0d8c34d407d80fa0564002872a80fb001430c406586da041c0848139008100ae015829d0b5100ae323863f02c2026c046807d06b6191c31f8161013600ac32f83df0ae20dc4209809501ce019204ac3d10ca1023604d80878426003203ec3df0136196c1e78359005615c44bd865f06e2093c097407381720d2a038c1150f1101ae108818307e20a4c121847508e211ac24681e7010e0b4a032c1cf025e25ea01bc0c3043d00ce095896e804f0dd401b400d800a00cc065870500d61b3409983df02c2009c08885f302b2122405889490eda0dc4179806503620034342406580661b34065806b0e0a05842f981591292114c032835905b61d5201bc4ab09d22354427403380661d7c01b80710ec500de0398705011a01f40328037023202642f9807b02b209e2046c07d00e6019417382e50eda222c088407d8d9a01cc03283cf0d0a0d84382816100661d7c035828f047501ce007876300661d7c038c2a500e101be1b58000806701bc342806b0d9a1c1444d845902ae0d8c019875480df0db42b1860b0e0a1b343b185f302b2214422980fd00ca0006000804880a302d41308722801b11444858051102a0dc4006811100760d9c192834b063e05cc075801680a3115c208813106ba156c36640038006000431e8105066e01ac0078659022e1942001c36b0a46000c024c40d06160bbc00b4003882e000a003c00f025a02540df85d10dd60574057815112a6020422984310119000e00780030222001c1e880490bca19fc39a86470d821d1c2bb84a10bb50126007800711620f4400180ff0222012432f863f12d218f2024c0490cd600643584049825a277425e84d112de129c48589970de9001e00180b50db2059c32880950d21000603e83370662003c1b780bf060e001c00083a5074e102402088b3098201440ba84db07ca01cc151807100de0124052400194460cdc05f83070662003c3f782a1000213041f2818104b1001e4d1828301aa001c1598224817f03bc177811d006a005a05bc4eb082203da05ac0050e29007e0ca81c68023004400f40b38f3220e439540ab8ad218e419d407b826e003c514406d8c6a0dd4319403387a2134a018c5db094212944a084eb132d00be1a8845a80230014008402d879e064a008c50f053a155c00885990a1e0564017802d006200cc296806d088e10d4047403380f602ac019407b87a215ba019c5570a1e05644ac85570a1e0564017802d011d)) (q (ReplayFast.packedGroup 6 0x35c25681611266014c052400d800a063c0c183630212002e00780fb0002036c02e88648013000c0004005830a001401483cf00060db400482c500ae0d4c005801702a20204006815f02de05641fa8437011e00f4085803301dd003600481510102005c02b8019003a00a41738353079e0614006808b00fe01441ee82a7046210ec025898b08de24d42598479078602a4056837b06fa09440a280790021007600c800902a20204014805706a6054c1e7806b0116035c014835303de0444018811480330074035816501ba002402b815303de044400c80ce803b032406e80d10fee033a00bc0710595002e0018009029e037c0058081000a00a4162805705ce007400b815900b612bc24287b1019100760018009029e037c0058081000a00a4162805706a600d200bc05b095e12143d880b4801b032405a808b0175002e01c80038006039c1b481070006039c08d4003801600141d08057001a0dd4082800302b201f406740038052015c17383a10006124c00b82fe801b002c002802900ae0b9c1d083cf030a12f426884a71216141406f8185029e00340ae83df019e04544be80d4802f005c0ac808c802f0624064400b800a0e840c28029079e059c0ad8159097a104407c800a800b06141b78a1f058a01bc089820503020694072818d002e02ac41d800502b6031c0b3817102b200fa002c1a5143e01bc1b7811301ca02ac00b883b009208140c684db0642130406f82c500ae061400f800500da05ac068801d00b1007e0d28a1f00de0dbc08980e50156005c41d8205031a130409282c500ae01fc06b801d004100160c08159005604cc04380048017061402b89cf0b06124c082800302b2056c03680248007059c01381148003000c0c280ff0002031c1e8816701fa04bc070836312dd00060018001003e0f440c7800a803f000c09780ff0002044405a801582920432005c12f0222061407f84bd08222642000c00b124a01ac027800106ce03ac0624001800604f409780ff00162494035804f01be287c0c286af05ae135401587d3000207fc27980c104aa0b7c1078005018e03840118166800b015c020897b07a20012005c003030a00a42af80f1002a015c07f84bd0016104407980d9016e009407b401590760f8c17983cb00d6013c0758a1f002d002e04d80fd02ce001e06189fc8007000c00383e30856064417984e1079602e400540078006001c176802d06ca1094192817904b214dc08f8986800f04440c280ff030600a4172855f097a126c47c80cb00ce0422001c003001e01ec003801f022203fc02f400780ae00a41738185013203fc13c400380ae061407f800310e200a42af86a5000e160c5008055002a02d40b0804c800f049450f800310760f8c0d0822d05ee005a001c0ff0222017c02b8003000e0d5c076801901ed001e07f805f00ae0de4018800680bf015c0c2855f0d4a12f403484d0803f0f8c00f40138026015a013c3df004d013e437811f02a9011e0978390808b0dd40c540398012054200ec0df06ea04ac1a88103072212dc4a084b5121605041518505077e11c44e5817f05a203940718039071a061402f813f014e09040d1839904ce05cc05d809d003900fe023804a807700fc076402d807600b4027804500ee005c075850a808b00b404b803b00de0114030400781fe03b4003811480c30c7c1ce839b00e900b60168381010a0c7a016c06500d600ec192824d012207340748061010601cc016409785da1b1a04ac1d108560442016c287005902160ea802c8107020c016407783ae00b2039c2bb005901c614f802c80d708dc016406580e6034a031c293024d01064d7838f076a08fc25b4035851e06aa006c2bd0a0900060208187014a0034000803501fe017403181db0169018e057812d019e278444d82c308a6116c1e880c880030dac052817501de05bc0af800107be05840ac80fb1136114c22a844b1162116c1dc814b10e2018a020c0a5001a0d6c02080ef02de057c0b081590426028202ec147015e03da020c035071a04f409780a5001a085c07f8041015e02840b080ce80830e344bb82230f8900d6052800d006a0dbc00088b1030e010402e8065016a0374035809680cb0dbc0578077019212dc23881ac80bb003410b86fd0a2e0b1c4bc404186b6061a004c0650072002403780288013010445880e700ae053406f815d079e0d4c0268247001208cc016404d809a02ea004c18906a600243c7824709ce125411783bd080a127c151816d102d013605a81f7019101061b682cb00e2013402e8095066a0214073827502860102042c36d0846021204ac07106da003c04c810700e201341b684070242003c01480df01ce015c0de88cf103901761b68407024206f41d9404d80e20db4211800f0052101c02e843f01be039c04a821d0132015c18b89cf092a127c40b804d017a065204ac05700520ecc1d883710252207419a809880e301c4051809f00ba0db4211802d001e0b144a388eb0132065c16f83a9019901c6090816280af025402b802d026a0f4409c813b070e0b6c229807101ea04740b088510232182c05f897d024501c609a813902760b6c229811d0272226c05f4057826a01c404a827702f6046411983d1027204ec02b896503ed025609b818102ee0d3c08b800080e301c404a86a5001e1aba04ac13900e2) (ReplayFast.packedGroup 4 0x5001a00040c28003018e056c0b3815907a2026c0c9896f01c1000e00780b5019604cc064815900060054088400380160614000800f016a03240ac80cb00060424003813d001200440b94007801a00a42af800680230bcc1b3830b01260224010400f8002061400683d1001e03740b5800301fe25bc067400f80160004006800f01ae0f440c28003001203dc07f813d025e01fc087897f022211cc1e88231007e012c120817f002205740a780df12260404061802880230f4422d84e7016608ac1578028801f0f440c28001001a000c007897d07a220f406c400f82ba05440408001000604bc0c2800d02b20f444b783f5086e00ec047400b80ae002c05a80010006042409880c90336061409e80b10089002e02b800d00020dd40c283d1000603fc01784b7008d0006002800d0022061407f800b0052157c007800101ee03740c480c300ce156404a80128003003407f81850016157c26b8477002200a400780070002036c118801a801f042405a80370191002e07f8011001a003c0058109016a03240ce80bb025a005c05787c100861ef2005c00f01fe0044006800b02de0004031807e801703fc1e8800b002f061422d8453113608ec096815d019e264c0be401181960f4400680d701b2055c14c845b09ce00040cc80d502ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16041 : (runProg 6 (evenMask 217) (s16041,get4 s16041 0) p16041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u75 := (R u92 (R u76 (R u74 Z575 74) 76) 92)
  have u80 := (R u92 (R u76 (R u74 Z584 74) 76) 92)
  have u68 := (R u92 (R u76 (R u74 Z586 74) 76) 92)
  have u108 := (R u92 (R u76 (R u74 Z588 74) 76) 92)
  have good : Claims4 f s16041 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6858 u68 68),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z2012 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5018 u78 78) u106 106)⟩,⟨⟨Z599,Z7581,Z599,Z599⟩,Z2325,Z3735,Z5252⟩,⟨Z1105,(R Z2582 u52 52),(R (R Z4082 u78 78) u106 106),(R Z5593 u96 96)⟩,⟨(R u38 Z1718 38),Z2854,Z4662,(R (R Z5777 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6880 u68 68) u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2076,Z3382,(R Z5039 u78 78)⟩,⟨⟨(R u71 Z746 71),Z7636,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z2396 u78 78) u102 102) u106 106),Z3786,Z5294⟩,⟨(R u71 Z1169 71),Z2644,(R (R Z4183 u84 84) u124 124),(R Z5622 u96 96)⟩,⟨Z1799,Z2917,(R (R Z4912 u78 78) u84 84),(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z7283 u75 75) u108 108),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,(R Z2161 u10 10),Z3524,(R (R (R Z5117 u84 84) u96 96) u106 106)⟩,⟨⟨Z868,(R Z7732 u52 52),Z868,Z868⟩,Z2454,Z3854,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z2740 u61 61),(R Z4422 u96 96),(R Z5644 u96 96)⟩,⟨(R Z1839 u52 52),(R u57 Z2946 57),(R (R Z4935 u78 78) u124 124),(R Z6305 u80 80)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R (R (R Z7484 u52 52) u80 80) u108 108),(R u71 Z333 71),(R u71 Z333 71)⟩,Z2243,Z3647,(R (R Z5190 u84 84) u124 124)⟩,⟨⟨(R Z1044 u29 29),Z7822,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z2506 u80 80) u108 108),Z3879,(R Z5485 u91 91)⟩,⟨(R u63 Z1560 63),(R u62 Z2790 62),(R Z4506 u124 124),Z5689⟩,⟨(R u38 Z1940 38),(R u57 Z3033 57),(R (R Z4987 u78 78) u96 96),(R (R Z6801 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6863 u68 68),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z2021 71),Z3319,(R Z5024 u78 78)⟩,⟨⟨Z667,(R Z7586 u52 52),Z667,Z667⟩,Z2348,Z3754,(R Z5270 u106 106)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z2607 u122 122),(R Z4102 u78 78),(R (R Z5609 u96 96) u106 106)⟩,⟨(R u38 Z1729 38),(R Z2876 u127 127),(R Z4686 u124 124),(R (R Z5784 u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z7204 u75 75) u82 82),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z2080 u102 102),Z3422,(R Z5044 u78 78)⟩,⟨⟨Z762,(R Z7708 u108 108),Z762,Z762⟩,(R u63 Z2413 63),Z3803,(R Z5301 u124 124)⟩,⟨(R u71 Z1175 71),Z2662,Z4237,(R Z5629 u96 96)⟩,⟨Z1817,Z2923,(R (R (R Z4919 u78 78) u84 84) u124 124),(R Z5845 u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z7292 u52 52) u75 75),(R u71 Z318 71),(R u71 Z318 71)⟩,Z2196,Z3534,(R Z5132 u84 84)⟩,⟨⟨Z926,(R Z7791 u108 108),Z926,Z926⟩,Z2463,Z3861,(R Z5448 u91 91)⟩,⟨Z1358,(R Z2766 u125 125),(R Z4434 u96 96),(R (R Z5650 u96 96) u124 124)⟩,⟨(R (R Z1866 u68 68) u108 108),(R u121 Z2961 121),(R (R Z4957 u78 78) u91 91),(R (R (R Z6750 u68 68) u75 75) u82 82)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7499 u52 52) u82 82),(R u7 Z342 7),(R u7 Z342 7)⟩,Z2248,Z3671,(R Z5219 u91 91)⟩,⟨⟨(R u93 Z1064 93),Z7826,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u57 Z2518 57),Z3883,(R Z5491 u91 91)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u126 Z2807 126),(R Z4562 u106 106),(R Z5696 u124 124)⟩,⟨Z1977,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4993 u78 78),(R Z6811 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6867 u52 52) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u38 Z2041 38),Z3335,(R Z5030 u78 78)⟩,⟨⟨(R Z678 u10 10),Z7613,(R Z678 u10 10),(R Z678 u10 10)⟩,(R u62 Z2358 62),Z3762,(R (R Z5275 u106 106) u124 124)⟩,⟨(R u7 Z1139 7),(R (R Z2612 u82 82) u122 122),(R (R Z4138 u84 84) u96 96),(R (R Z5613 u96 96) u106 106)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z2900 u52 52) u64 64),(R Z4704 u124 124),(R Z5805 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7241 u75 75),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u57 Z2086 57),Z3452,(R Z5051 u78 78)⟩,⟨⟨(R Z779 u12 12),(R Z7714 u108 108),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2428,Z3809,(R Z5308 u124 124)⟩,⟨Z1197,Z2693,(R Z4322 u91 91),(R Z5634 u96 96)⟩,⟨Z1822,Z2928,(R (R Z4927 u78 78) u106 106),Z5857⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7400 u80 80) u82 82),(R u71 Z322 71),(R u71 Z322 71)⟩,Z2212,Z3614,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z7801 u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2479 u64 64),Z3866,(R (R Z5466 u91 91) u106 106)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u62 Z2774 62),(R Z4456 u96 96),(R Z5668 u106 106)⟩,⟨Z1871,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4964 u78 78) u91 91) u124 124),(R (R (R Z6760 u68 68) u75 75) u108 108)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z7542 u82 82) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z2256,Z3708,(R Z5238 u96 96)⟩,⟨⟨Z1077,(R Z7830 u52 52),Z1077,Z1077⟩,(R u121 Z2542 121),(R Z3923 u96 96),(R (R Z5501 u91 91) u124 124)⟩,⟨(R u65 Z1689 65),Z2825,Z4590,(R Z5754 u106 106)⟩,⟨(R u7 Z1987 7),(R u62 Z3192 62),(R Z4999 u78 78),(R Z6822 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6876 u52 52) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,Z2061,Z3352,(R (R Z5034 u78 78) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7623 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u62 (R u38 Z2365 38) 62),Z3778,(R Z5283 u124 124)⟩,⟨(R u71 Z1161 71),(R Z2635 u52 52),(R Z4162 u84 84),(R Z5618 u96 96)⟩,⟨Z1765,Z2909,(R Z4723 u124 124),(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7273 u75 75),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z2123 121),Z3471,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z7723 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2434,Z3829,(R (R Z5434 u91 91) u96 96)⟩,⟨Z1224,(R (R Z2716 u84 84) u124 124),(R Z4346 u91 91),(R Z5639 u96 96)⟩,⟨Z1829,(R u57 Z2937 57),(R Z4931 u78 78),(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7469 u80 80),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z2237 u75 75) u108 108),Z3619,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z973,(R (R Z7813 u52 52) u108 108),Z973,Z973⟩,(R Z2501 u108 108),Z3875,(R (R (R Z5471 u91 91) u106 106) u124 124)⟩,⟨(R u62 Z1516 62),(R u62 Z2783 62),Z4478,Z5676⟩,⟨(R Z1919 u102 102),(R u57 Z3022 57),(R (R Z4983 u78 78) u96 96),(R (R Z6786 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u1 Z401 1),(R Z7549 u82 82),(R u1 Z401 1),(R u1 Z401 1)⟩,Z2310,Z3716,(R Z5242 u96 96)⟩,⟨⟨Z1098,(R Z7843 u108 108),Z1098,Z1098⟩,(R u121 Z2550 121),(R (R Z4062 u78 78) u91 91),(R (R Z5588 u96 96) u106 106)⟩,⟨(R u65 Z1698 65),(R u63 Z2836 63),(R Z4643 u124 124),(R Z5770 u106 106)⟩,⟨(R u7 Z1996 7),(R u126 Z3202 126),(R (R Z5014 u78 78) u106 106),(R (R Z6837 u52 52) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6859 u68 68) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z2013 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5019 u78 78) u106 106) u124 124)⟩,⟨⟨(R u93 Z641 93),Z7583,(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z2342 u125 125),Z3738,Z5254⟩,⟨Z1106,Z2585,(R Z4086 u78 78),(R Z5595 u96 96)⟩,⟨(R u38 Z1723 38),(R Z2872 u127 127),(R Z4666 u124 124),(R Z5779 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6883 u52 52) u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z2077 u102 102),Z3385,(R (R Z5040 u78 78) u124 124)⟩,⟨⟨(R u71 Z751 71),Z7667,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2401,Z3787,(R Z5296 u124 124)⟩,⟨(R u71 Z1171 71),Z2645,(R (R Z4184 u84 84) u124 124),(R (R Z5623 u96 96) u124 124)⟩,⟨Z1813,Z2920,(R (R Z4914 u78 78) u84 84),(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z7287 u75 75) u108 108),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R Z2162 u10 10),Z3528,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z877,(R Z7778 u108 108),Z877,Z877⟩,Z2458,Z3858,(R (R Z5444 u91 91) u106 106)⟩,⟨(R u57 Z1251 57),(R Z2741 u61 61),(R (R Z4429 u96 96) u106 106),(R (R Z5645 u96 96) u124 124)⟩,⟨(R Z1844 u52 52),(R (R u57 Z2948 57) u61 61),(R (R (R Z4953 u78 78) u91 91) u96 96),(R Z6345 u80 80)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7490 u82 82),(R u7 Z339 7),(R u7 Z339 7)⟩,Z2244,Z3653,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨(R u93 Z1051 93),(R Z7823 u108 108),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2507,Z3880,(R (R Z5486 u91 91) u124 124)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R u62 (R u38 Z2792 38) 62),(R Z4508 u124 124),(R Z5691 u124 124)⟩,⟨(R u38 Z1945 38),(R u121 Z3058 121),(R (R Z4988 u78 78) u96 96),(R (R (R Z6802 u68 68) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6864 u68 68),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z2022 71),Z3321,(R Z5025 u78 78)⟩,⟨⟨(R Z675 u10 10),Z7587,(R Z675 u10 10),(R Z675 u10 10)⟩,(R u62 Z2351 62),Z3756,(R Z5271 u106 106)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z2608 u82 82) u122 122),(R Z4110 u78 78),(R (R Z5610 u96 96) u106 106)⟩,⟨(R u38 Z1731 38),(R Z2877 u127 127),(R Z4687 u124 124),(R (R Z5786 u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z7211 u75 75) u82 82) u108 108),(R Z163 u12 12),(R Z163 u12 12)⟩,Z2081,Z3425,(R (R Z5045 u78 78) u124 124)⟩,⟨⟨Z772,(R Z7710 u52 52),Z772,Z772⟩,(R u63 Z2418 63),Z3805,Z5304⟩,⟨Z1182,Z2663,Z4239,(R (R Z5630 u96 96) u124 124)⟩,⟨Z1818,Z2924,(R (R Z4922 u78 78) u91 91),(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7375 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z2198,Z3575,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨Z938,Z7798,Z938,Z938⟩,Z2472,Z3862,(R Z5450 u91 91)⟩,⟨(R Z1363 u28 28),(R Z2767 u125 125),(R Z4442 u96 96),(R Z5663 u106 106)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4959 u78 78) u91 91),(R (R Z6751 u68 68) u75 75)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7515 u82 82),(R u7 Z343 7),(R u7 Z343 7)⟩,Z2250,Z3675,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R u93 Z1067 93),(R Z7827 u108 108),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u121 Z2535 121),Z3884,(R (R Z5492 u91 91) u124 124)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u126 Z2809 126),(R Z4578 u106 106),(R Z5700 u124 124)⟩,⟨(R u7 Z1981 7),(R (R Z3094 u28 28) u64 64),(R Z4995 u78 78),(R Z6813 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6868 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u38 Z2042 38),Z3337,(R Z5031 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z7614 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u62 Z2360 62),Z3763,Z5278⟩,⟨(R u7 Z1145 7),Z2613,(R Z4142 u84 84),(R (R Z5614 u96 96) u106 106)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z2902 u64 64),(R Z4715 u124 124),(R Z5809 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7244 u75 75) u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u57 Z2089 57),Z3455,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨(R u1 Z814 1),Z7715,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2429,Z3823,(R Z5310 u124 124)⟩,⟨Z1200,Z2695,(R (R Z4330 u91 91) u106 106),(R Z5635 u96 96)⟩,⟨Z1823,Z2930,(R Z4928 u78 78),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7412 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,Z2213,Z3615,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z7806 u52 52),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R Z2480 u64 64),Z3868,(R (R Z5468 u91 91) u106 106)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R u62 Z2777 62),(R Z4458 u96 96),(R Z5669 u106 106)⟩,⟨(R u38 Z1879 38),(R u63 (R u57 Z3019 57) 63),(R (R Z4979 u78 78) u96 96),(R (R (R Z6779 u68 68) u80 80) u82 82)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7546 u82 82),(R u71 Z370 71),(R u71 Z370 71)⟩,Z2259,Z3710,(R Z5239 u96 96)⟩,⟨⟨Z1078,Z7831,Z1078,Z1078⟩,(R u121 Z2544 121),Z3939,(R Z5503 u91 91)⟩,⟨(R u65 Z1692 65),Z2826,Z4594,(R Z5757 u106 106)⟩,⟨(R u7 Z1992 7),(R u62 Z3193 62),(R (R Z5000 u78 78) u124 124),(R Z6832 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6877 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,Z2064,Z3353,(R Z5036 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z7627 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u62 Z2367 62),Z3780,Z5289⟩,⟨(R u71 Z1163 71),(R Z2637 u52 52),(R Z4166 u84 84),(R Z5619 u96 96)⟩,⟨Z1773,Z2910,(R (R Z4904 u78 78) u84 84),Z5824⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7274 u75 75) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z2126 121),Z3498,(R Z5067 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z7727 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2440,Z3830,(R (R Z5436 u91 91) u96 96)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z2717 u84 84) u124 124),(R Z4350 u91 91),(R Z5640 u96 96)⟩,⟨Z1831,(R u57 Z2939 57),(R Z4932 u78 78),(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7470 u80 80) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z2238 u75 75) u108 108),Z3620,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z976,(R Z7815 u52 52),Z976,Z976⟩,(R (R Z2502 u80 80) u108 108),Z3876,(R Z5474 u91 91)⟩,⟨(R u62 Z1520 62),(R u62 (R u38 Z2786 38) 62),Z4486,(R Z5678 u124 124)⟩,⟨(R Z1920 u102 102),(R u63 (R u57 Z3029 57) 63),(R (R Z4984 u78 78) u96 96),(R (R Z6788 u68 68) u80 80)⟩⟩,⟨⟨⟨Z509,(R Z7551 u82 82),Z509,Z509⟩,(R Z2316 u61 61),Z3722,(R Z5243 u96 96)⟩,⟨⟨Z1100,(R (R Z7844 u52 52) u108 108),Z1100,Z1100⟩,(R u121 Z2551 121),(R (R Z4070 u78 78) u96 96),(R Z5589 u96 96)⟩,⟨(R u65 Z1701 65),(R u63 Z2839 63),Z4650,(R (R Z5772 u106 106) u124 124)⟩,⟨(R u7 Z1997 7),(R u126 Z3207 126),(R (R Z5015 u78 78) u106 106),(R Z6838 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6860 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z2016 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5022 u78 78)⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R Z7584 u108 108),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,(R Z2344 u125 125),Z3739,(R Z5256 u124 124)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z2586 u52 52),(R Z4094 u78 78),(R (R Z5596 u96 96) u124 124)⟩,⟨(R u38 Z1724 38),(R Z2873 u127 127),(R Z4667 u124 124),(R (R Z5781 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7195 u75 75) u80 80),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z2078 u102 102),Z3386,(R Z5042 u78 78)⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z7698,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u63 Z2404 63),Z3789,Z5299⟩,⟨(R u71 Z1172 71),Z2646,Z4206,(R Z5626 u96 96)⟩,⟨Z1814,Z2921,(R (R Z4917 u78 78) u84 84),Z5839⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z7288 u52 52) u75 75) u108 108),(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,Z2189,Z3531,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z880,Z7779,Z880,Z880⟩,Z2459,Z3859,(R Z5445 u91 91)⟩,⟨Z1353,(R Z2744 u61 61),(R (R Z4430 u96 96) u106 106),(R Z5647 u96 96)⟩,⟨Z1845,(R u121 Z2955 121),(R (R Z4954 u78 78) u91 91),Z6513⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7494 u82 82),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2245,Z3656,(R Z5216 u91 91)⟩,⟨⟨(R u93 Z1054 93),Z7824,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u57 Z2509 57),Z3881,(R Z5489 u91 91)⟩,⟨Z1614,(R u126 Z2800 126),(R Z4554 u106 106),Z5694⟩,⟨(R u38 Z1949 38),(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z4989 u78 78) u96 96) u124 124),(R (R (R Z6804 u52 52) u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6865 u68 68) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z2023 71),Z3324,(R Z5026 u78 78)⟩,⟨⟨Z676,(R Z7608 u108 108),Z676,Z676⟩,(R u62 Z2354 62),Z3759,(R Z5273 u106 106)⟩,⟨(R u7 Z1132 7),(R (R Z2610 u82 82) u122 122),(R (R Z4114 u78 78) u124 124),(R (R Z5611 u96 96) u106 106)⟩,⟨Z1741,Z2878,(R Z4688 u124 124),(R Z5794 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7216 u75 75),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z2082 u102 102),Z3427,(R Z5048 u78 78)⟩,⟨⟨Z773,Z7712,Z773,Z773⟩,(R u63 Z2420 63),Z3806,(R Z5305 u124 124)⟩,⟨Z1193,Z2664,(R Z4247 u124 124),(R Z5632 u96 96)⟩,⟨Z1819,Z2925,(R (R Z4924 u78 78) u96 96),(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7382,(R u71 Z320 71),(R u71 Z320 71)⟩,Z2207,Z3579,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨Z940,(R Z7799 u108 108),Z940,Z940⟩,(R Z2475 u64 64),Z3863,(R (R Z5452 u91 91) u124 124)⟩,⟨(R u93 Z1487 93),(R Z2770 u125 125),(R Z4446 u96 96),(R Z5665 u106 106)⟩,⟨(R (R Z1869 u68 68) u108 108),(R u62 (R u57 Z2966 57) 62),(R (R Z4960 u78 78) u91 91),(R (R Z6753 u68 68) u75 75)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7518 u82 82) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z2253,Z3677,(R Z5235 u96 96)⟩,⟨⟨Z1072,(R (R Z7828 u52 52) u108 108),Z1072,Z1072⟩,(R u121 Z2538 121),Z3885,(R Z5495 u91 91)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u126 Z2813 126),(R (R Z4582 u106 106) u124 124),(R Z5703 u124 124)⟩,⟨(R u7 Z1984 7),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4996 u78 78),(R (R Z6814 u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6874 u68 68) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u38 Z2044 38),Z3339,(R Z5032 u78 78)⟩,⟨⟨(R u7 Z714 7),Z7615,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u62 (R u38 Z2362 38) 62),Z3775,Z5279⟩,⟨(R u7 Z1146 7),Z2632,(R (R Z4150 u84 84) u106 106),(R (R (R Z5615 u96 96) u106 106) u124 124)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R Z2903 u52 52) u64 64),(R Z4716 u124 124),(R Z5812 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7247 u75 75),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u57 Z2095 57),Z3456,(R (R Z5054 u78 78) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z7716 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2431,Z3826,(R (R Z5431 u91 91) u96 96)⟩,⟨Z1201,Z2698,(R Z4334 u91 91),(R (R Z5636 u96 96) u124 124)⟩,⟨Z1825,(R u57 Z2935 57),(R Z4929 u78 78),(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z7419 u80 80) u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,Z2226,Z3616,(R Z5169 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z7808 u108 108),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2482,Z3873,(R (R Z5469 u91 91) u106 106)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u62 (R u38 Z2780 38) 62),(R (R Z4462 u96 96) u124 124),(R (R Z5670 u106 106) u124 124)⟩,⟨Z1911,(R u57 Z3020 57),(R (R (R Z4981 u78 78) u96 96) u106 106),(R (R Z6780 u68 68) u80 80)⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u80 80),(R Z7547 u82 82),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,(R Z2267 u12 12),Z3712,(R Z5240 u96 96)⟩,⟨⟨Z1081,(R Z7832 u52 52),Z1081,Z1081⟩,(R u121 Z2547 121),Z3947,(R (R Z5504 u91 91) u124 124)⟩,⟨(R u65 Z1694 65),(R u63 Z2827 63),Z4610,(R (R Z5759 u106 106) u124 124)⟩,⟨(R u7 Z1993 7),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5012 u78 78) u106 106),(R Z6834 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6878 u68 68) u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z2073,Z3357,(R Z5037 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z7629 u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u62 (R u38 Z2368 38) 62),Z3782,(R Z5290 u124 124)⟩,⟨(R u71 Z1165 71),Z2640,(R Z4178 u84 84),(R Z5620 u96 96)⟩,⟨Z1787,Z2911,(R (R (R Z4908 u78 78) u84 84) u96 96),(R Z5826 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z7275 u75 75),Z247,Z247⟩,Z2157,Z3505,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z7728 u52 52) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2452 u127 127),Z3833,(R (R Z5437 u91 91) u96 96)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z2718 u84 84) u124 124),(R Z4358 u91 91),(R (R Z5641 u96 96) u124 124)⟩,⟨Z1833,(R u57 Z2940 57),(R Z4933 u78 78),(R Z6041 u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7473 u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z2239 u75 75) u108 108),Z3642,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z982,Z7818,Z982,Z982⟩,(R (R Z2503 u80 80) u108 108),Z3877,(R Z5476 u91 91)⟩,⟨Z1553,(R u62 Z2787 62),Z4490,Z5683⟩,⟨(R Z1921 u102 102),(R u63 (R u57 Z3030 57) 63),(R (R Z4985 u78 78) u96 96),(R (R (R Z6789 u68 68) u80 80) u108 108)⟩⟩,⟨⟨⟨(R Z514 u12 12),(R (R Z7557 u82 82) u108 108),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z2318 u61 61),Z3732,(R Z5244 u96 96)⟩,⟨⟨Z1101,(R Z7845 u108 108),Z1101,Z1101⟩,Z2560,(R Z4074 u78 78),(R Z5591 u96 96)⟩,⟨(R u65 Z1703 65),(R u63 Z2840 63),Z4654,(R Z5775 u106 106)⟩,⟨(R u71 Z2007 71),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z5016 u78 78) u106 106),(R (R Z6852 u68 68) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6861 u52 52) u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z2018 71),(R u126 Z3304 126),(R Z5023 u78 78)⟩,⟨⟨Z666,Z7585,Z666,Z666⟩,(R Z2347 u125 125),Z3741,(R Z5268 u106 106)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2589,(R Z4098 u78 78),(R (R Z5608 u96 96) u106 106)⟩,⟨Z1726,(R Z2875 u127 127),(R Z4668 u124 124),(R Z5783 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7202 u75 75) u82 82),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z2079 u102 102),Z3388,(R Z5043 u78 78)⟩,⟨⟨Z761,(R Z7701 u108 108),Z761,Z761⟩,(R u63 Z2407 63),Z3801,Z5300⟩,⟨(R u71 Z1174 71),Z2660,Z4226,(R Z5628 u96 96)⟩,⟨Z1816,Z2922,(R (R Z4918 u78 78) u84 84),(R Z5841 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z7289 u75 75) u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,Z2194,Z3533,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨Z924,(R Z7787 u108 108),Z924,Z924⟩,Z2461,Z3860,(R Z5447 u91 91)⟩,⟨Z1355,Z2761,(R (R Z4432 u96 96) u106 106),(R (R Z5648 u96 96) u124 124)⟩,⟨(R Z1865 u108 108),(R u121 Z2956 121),(R (R (R Z4956 u78 78) u91 91) u106 106),Z6597⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z7497 u82 82) u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,Z2247,Z3658,(R Z5218 u91 91)⟩,⟨⟨(R u93 Z1058 93),(R Z7825 u52 52),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u57 Z2512 57),Z3882,(R Z5490 u91 91)⟩,⟨Z1620,(R u126 Z2803 126),(R Z4558 u106 106),Z5695⟩,⟨(R u38 Z1950 38),(R (R Z3092 u52 52) u64 64),(R (R Z4992 u78 78) u106 106),(R Z6807 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6866 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,Z2030,Z3326,(R (R Z5027 u78 78) u124 124)⟩,⟨⟨(R Z677 u10 10),Z7612,(R Z677 u10 10),(R Z677 u10 10)⟩,(R u62 (R u38 Z2356 38) 62),Z3760,(R Z5274 u106 106)⟩,⟨(R u7 Z1135 7),(R (R Z2611 u82 82) u122 122),(R (R Z4115 u78 78) u124 124),(R (R Z5612 u96 96) u106 106)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R Z2899 u52 52) u64 64),(R Z4702 u124 124),(R Z5800 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7239 u75 75),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z2083,Z3428,(R (R Z5049 u78 78) u124 124)⟩,⟨⟨Z774,Z7713,Z774,Z774⟩,Z2423,Z3808,Z5307⟩,⟨Z1195,Z2665,(R (R Z4318 u91 91) u96 96),(R Z5633 u96 96)⟩,⟨Z1820,Z2926,(R Z4925 u78 78),(R Z5855 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7398 u80 80) u82 82),(R u71 Z321 71),(R u71 Z321 71)⟩,Z2210,Z3613,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7800,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R Z2477 u64 64),Z3864,(R (R Z5464 u91 91) u106 106)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2772,(R Z4450 u96 96),(R Z5666 u106 106)⟩,⟨(R (R Z1870 u68 68) u108 108),(R u62 (R u57 Z2970 57) 62),(R (R Z4962 u78 78) u91 91),(R (R Z6757 u68 68) u75 75)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7520 u52 52) u82 82),(R u71 Z363 71),(R u71 Z363 71)⟩,Z2254,Z3707,(R (R Z5237 u96 96) u106 106)⟩,⟨⟨Z1076,(R Z7829 u108 108),Z1076,Z1076⟩,(R u121 Z2541 121),Z3886,(R (R Z5497 u91 91) u124 124)⟩,⟨(R u1 Z1663 1),(R u126 Z2816 126),(R (R Z4583 u106 106) u124 124),(R Z5705 u124 124)⟩,⟨(R u7 Z1986 7),(R u62 Z3191 62),(R Z4997 u78 78),(R (R Z6816 u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z6875 u68 68),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z2047,Z3351,(R Z5033 u78 78)⟩,⟨⟨(R u7 Z716 7),Z7617,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u62 Z2364 62),Z3776,Z5281⟩,⟨(R u71 Z1158 71),(R Z2634 u52 52),(R Z4154 u84 84),(R Z5617 u96 96)⟩,⟨(R (R (R Z1764 u66 66) u102 102) u106 106),(R (R Z2904 u52 52) u64 64),(R Z4722 u124 124),(R Z5814 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7261 u75 75) u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z2121 121),Z3458,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u1 Z823 1),Z7717,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2432,Z3827,(R (R (R Z5433 u91 91) u96 96) u106 106)⟩,⟨Z1212,Z2704,(R Z4342 u91 91),(R Z5638 u96 96)⟩,⟨Z1827,(R u57 Z2936 57),(R Z4930 u78 78),(R Z5864 u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z7437 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z2236 u108 108),Z3617,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨Z971,(R Z7812 u108 108),Z971,Z971⟩,Z2488,Z3874,(R (R Z5470 u91 91) u106 106)⟩,⟨(R u62 Z1515 62),(R u62 Z2781 62),(R (R Z4463 u96 96) u124 124),Z5673⟩,⟨Z1914,(R u57 Z3021 57),(R (R Z4982 u78 78) u96 96),(R (R Z6782 u68 68) u80 80)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z7548 u82 82) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2295,Z3713,(R Z5241 u96 96)⟩,⟨⟨Z1087,Z7834,Z1087,Z1087⟩,(R u121 Z2548 121),(R (R Z4050 u78 78) u84 84),(R (R Z5506 u91 91) u124 124)⟩,⟨(R u65 Z1695 65),(R u63 Z2830 63),(R Z4614 u124 124),(R (R Z5766 u106 106) u124 124)⟩,⟨(R u7 Z1995 7),(R u126 Z3201 126),(R (R Z5013 u78 78) u106 106),(R (R Z6835 u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2074,Z3359,(R Z5038 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z7632 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 Z2377 126),Z3784,Z5292⟩,⟨(R u71 Z1167 71),Z2643,(R (R Z4182 u84 84) u124 124),(R Z5621 u96 96)⟩,⟨Z1788,Z2916,(R (R (R Z4911 u78 78) u84 84) u106 106),(R Z5830 u124 124)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7277 u75 75),(R u38 Z267 38),(R u38 Z267 38)⟩,(R Z2159 u10 10),Z3521,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z7729 u108 108),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R Z2453 u127 127),Z3835,(R (R Z5439 u91 91) u96 96)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2735,(R (R Z4362 u91 91) u124 124),(R Z5643 u96 96)⟩,⟨Z1836,(R u57 Z2945 57),(R Z4934 u78 78),Z6057⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7479 u80 80) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z2240 u75 75) u108 108),Z3645,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1023,Z7820,Z1023,Z1023⟩,(R (R Z2505 u80 80) u108 108),Z3878,(R Z5484 u91 91)⟩,⟨Z1558,(R u62 (R u38 Z2789 38) 62),Z4502,(R Z5685 u124 124)⟩,⟨(R u38 Z1930 38),(R u63 (R u57 Z3031 57) 63),(R (R Z4986 u78 78) u96 96),(R (R Z6799 u68 68) u82 82)⟩⟩,⟨⟨⟨(R Z515 u12 12),(R (R Z7566 u52 52) u82 82),(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z2320 u61 61),Z3733,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨Z1102,(R (R Z7849 u52 52) u108 108),Z1102,Z1102⟩,(R Z2581 u52 52),(R (R Z4081 u78 78) u106 106),(R Z5592 u96 96)⟩,⟨Z1712,Z2852,Z4658,(R Z5776 u106 106)⟩,⟨(R u71 Z2010 71),(R u63 Z3231 63),(R (R Z5017 u78 78) u106 106),(R Z6856 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16041 ok16041)
