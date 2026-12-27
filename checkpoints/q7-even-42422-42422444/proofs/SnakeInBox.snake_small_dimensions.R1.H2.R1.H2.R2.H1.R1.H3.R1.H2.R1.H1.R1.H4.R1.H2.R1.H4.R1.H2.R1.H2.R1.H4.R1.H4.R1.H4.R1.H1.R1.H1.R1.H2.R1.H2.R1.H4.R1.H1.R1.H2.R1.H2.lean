import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s19602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949679992520732) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 8855491124144743727206) (lf 130303739076749) (lf 130303739076749)) (lf 50033349713947) (lf 3244301)) (node (node (lf 1138699) (lf 119860189937736) (lf 1138699) (lf 1138699)) (node (lf 14161633475) (lf 909828288926007304) (lf 14161633475) (lf 14161633475)) (lf 7181459523) (lf 3375445)) (node (node (lf 10403111059) (lf 9150566939844758159404) (lf 10403111059) (lf 10403111059)) (node (lf 58829979607107) (lf 5903651739295679725588) (lf 58829979607107) (lf 58829979607107)) (lf 131407546245323) (lf 117656804573208)) (node (node (lf 2080595991) (lf 981894675970031688) (lf 2080595991) (lf 2080595991)) (node (lf 53331750395977) (lf 7453223284083444187168) (lf 53331750395977) (lf 53331750395977)) (lf 1007735) (lf 1026930675532202056))) (node (node (node (lf 1138823) (lf 8855355975473992138780) (lf 1138823) (lf 1138823)) (node (lf 1369155862660497424) (lf 5682227753418909384712) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 6241869909) (lf 3440925)) (node (node (lf 81000834017453136398098442) (lf 15301640276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1026930679425286276) (lf 5682263784414951669772) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130307497681061) (lf 3342687)) (node (node (lf 84022336846697872777953286) (lf 1035937872303685686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535388921925) (lf 7453376399873705295892) (lf 44535388921925) (lf 44535388921925)) (lf 7584194605) (lf 1026906486276390940)) (node (node (lf 2885984291) (lf 8855464086054305038408) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353737) (lf 7453232293481722200100) (lf 132506252353737) (lf 132506252353737)) (lf 958549) (lf 1026943869671735392))) (node (node (node (lf 1409392645) (lf 9150666010240467468316) (lf 1409392645) (lf 1409392645)) (node (lf 12349489316) (lf 8191020976244990836744) (lf 12349489316) (lf 12349489316)) (lf 1826911) (lf 3244331)) (node (node (lf 1695879) (lf 126458870415456) (lf 1695879) (lf 1695879)) (node (lf 118211393151171) (lf 6493929530858903093260) (lf 118211393151171) (lf 118211393151171)) (lf 127008828350631) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 1117012562409111606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 121509793800333) (lf 6494019608349008805910) (lf 121509793800333) (lf 121509793800333)) (lf 62129856929895) (lf 15033491552)) (node (node (lf 15369347237) (lf 8855446073854818779212) (lf 15369347237) (lf 15369347237)) (node (lf 14698569923) (lf 7674737338654227218470) (lf 14698569923) (lf 14698569923)) (lf 16712122552) (lf 15301640216))) (node (node (node (lf 188423) (lf 14630469686) (lf 188423) (lf 188423)) (node (lf 1515681) (lf 6272631650169745866760) (lf 1515681) (lf 1515681)) (lf 53332689952801) (lf 3547567)) (node (node (lf 14026940557) (lf 900814488306401324) (lf 14026940557) (lf 14026940557)) (node (lf 44535120437257) (lf 7453223273088327909388) (lf 44535120437257) (lf 44535120437257)) (lf 8121016393) (lf 3416479)) (node (node (lf 33537319477269) (lf 1035937872303685690) (lf 33537319477269) (lf 33537319477269)) (node (lf 7449731143) (lf 7231844337501482516506) (lf 7449731143) (lf 7449731143)) (lf 16040911055) (lf 1008900883859898412)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967038103) (lf 936857586492899398) (lf 14967038103) (lf 14967038103)) (lf 3195139) (lf 1117024657037197336)))) (node (node (node (node (lf 155659) (lf 1116978477548388380) (lf 155659) (lf 155659)) (node (lf 1062944631225090188) (lf 666609718919331852) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610379350219) (lf 3211535)) (node (node (lf 614411) (lf 128656283091016) (lf 614411) (lf 614411)) (node (lf 46734412161093) (lf 7453367386077380771848) (lf 46734412161093) (lf 46734412161093)) (lf 15369789603) (lf 3490133)) (node (node (lf 14161240211) (lf 8634112148975479734316) (lf 14161240211) (lf 14161240211)) (node (lf 99740291233317385788735498) (lf 6272613642368306118676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071986469458690250) (lf 126452897726488)) (node (node (lf 53328528777241) (lf 1117002666804412488) (lf 53328528777241) (lf 53328528777241)) (node (lf 101553901283135817486237712) (lf 7305703374689027883040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1007699) (lf 1026932874555457612))) (node (node (node (lf 1204363) (lf 1026906483659014172) (lf 1204363) (lf 1204363)) (node (lf 132503030833297) (lf 6493884492663606050824) (lf 132503030833297) (lf 132503030833297)) (lf 6510321741) (lf 3277089)) (node (node (lf 112711552966797) (lf 16643981396) (lf 112711552966797) (lf 112711552966797)) (node (lf 56629748359235) (lf 6272559594774731063308) (lf 56629748359235) (lf 56629748359235)) (lf 125909249589412) (lf 3514795)) (node (node (lf 117657878806662) (lf 1026932871938015286) (lf 117657878806662) (lf 117657878806662)) (node (lf 100344827939109294114947140) (lf 8191264177221939052564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175177963) (lf 11543863340)) (node (node (lf 11476983971) (lf 9150620998433449492552) (lf 11476983971) (lf 11476983971)) (node (lf 8855446076609906966728) (lf 7305793448880598712356) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121147447) (lf 1035953267681312868))) (node (node (node (lf 9463472261) (lf 112161729380396) (lf 9463472261) (lf 9463472261)) (node (lf 1396180759362289686) (lf 7231799291609604079624) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 12913153249393488019486) (lf 3211569)) (node (node (lf 2214731789) (lf 128658162139236) (lf 2214731789) (lf 2214731789)) (node (lf 8486430125394151096454) (lf 6051225687487578062860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805189808295) (lf 3506547)) (node (node (lf 85772310036618) (lf 1053967664244621366) (lf 85772310036618) (lf 85772310036618)) (node (lf 8707854109071898132620) (lf 909828289865531414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110620845065368920025317422) (lf 15436144742)) (node (node (lf 10847144907794593103878) (lf 9150611993433217990732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12544308438262509879316) (lf 7453367404769078444074) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 893021) (lf 1116987273641295896))) (node (node (node (lf 1237127) (lf 15704342582) (lf 1237127) (lf 1237127)) (node (lf 1597507) (lf 7231871349203642138632) (lf 1597507) (lf 1597507)) (lf 1585320401323032608) (lf 3227975)) (node (node (lf 11879587985) (lf 8043681230626878980140) (lf 11879587985) (lf 11879587985)) (node (lf 13490512069) (lf 7453277316283856453644) (lf 13490512069) (lf 13490512069)) (lf 8121098313) (lf 3539325)) (node (node (lf 85837127663780156267462668) (lf 1117004865827602490) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14966989007) (lf 6493992588950267789338) (lf 14966989007) (lf 14966989007)) (lf 7584210993) (lf 112159514787894)) (node (node (lf 128654404575370) (lf 9150621006130030886998) (lf 128654404575370) (lf 128654404575370)) (node (lf 135804653068487) (lf 7453376426261984362564) (lf 135804653068487) (lf 135804653068487)) (lf 3293443) (lf 109961632350236)))) (node (node (node (node (lf 548883) (lf 8265042150715703230492) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 909811794976522266) (lf 7449485359) (lf 7449485359)) (lf 122610245001371) (lf 3326223)) (node (node (lf 1663115) (lf 119860458373196) (lf 1663115) (lf 1663115)) (node (lf 46734412128261) (lf 7453376393276635529224) (lf 46734412128261) (lf 46734412128261)) (lf 15772442819) (lf 3359067)) (node (node (lf 46731190542357) (lf 9150666019036560490540) (lf 46731190542357) (lf 46731190542357)) (node (lf 129207314784459) (lf 6493992585651732906004) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946) (lf 10470088732)) (node (node (lf 10625756950164884619280) (lf 8634058121173113978952) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 123709085573321) (lf 7305793446681575456800) (lf 123709085573321) (lf 123709085573321)) (lf 2023635) (lf 123154631229524))) (node (node (node (lf 1597587) (lf 8265123215508996046876) (lf 1597587) (lf 1597587)) (node (lf 3959840803) (lf 5682263782215928414216) (lf 3959840803) (lf 3959840803)) (lf 6241755165) (lf 3162407)) (node (node (lf 7527046286980775231620) (lf 131955757547606) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56630687883331) (lf 7305577262904345001996) (lf 56630687883331) (lf 56630687883331)) (lf 7449927751) (lf 3441003)) (node (node (lf 18143619768329) (lf 125351037141046) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912724082885) (lf 7453178242589612261398) (lf 114912724082885) (lf 114912724082885)) (lf 16175177957) (lf 13422878792)) (node (node (lf 15235113123) (lf 981896874993287244) (lf 15235113123) (lf 15235113123)) (node (lf 8855446076609772716176) (lf 7674755351953225105444) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2040055) (lf 1080992562758418538))) (node (node (node (lf 10000375941) (lf 126455380754476) (lf 10000375941) (lf 10000375941)) (node (lf 32439015923739) (lf 5903651732698609958920) (lf 32439015923739) (lf 32439015923739)) (lf 123710025162959) (lf 3424567)) (node (node (lf 3288473609) (lf 131956831289446) (lf 3288473609) (lf 3288473609)) (node (lf 1646665) (lf 7231817308207136849932) (lf 1646665) (lf 1646665)) (lf 1108012517094375590) (lf 3424633)) (node (node (lf 119857170497674) (lf 1080992560946430006) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436465227) (lf 7674728322658879438870) (lf 5436465227) (lf 5436465227)) (lf 132507192090855) (lf 16107044871)) (node (node (lf 126455045701766) (lf 9150639015030982262860) (lf 126455045701766) (lf 126455045701766)) (node (lf 52232641470535) (lf 7453367408067613327408) (lf 52232641470535) (lf 52232641470535)) (lf 1941725) (lf 136347495383064))) (node (node (node (lf 79791760533807327459983364) (lf 688186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 5033746499) (lf 6494019600652427411464) (lf 5033746499) (lf 5033746499)) (lf 15101305041) (lf 3342667)) (node (node (lf 1204243) (lf 8855337969871575646252) (lf 1204243) (lf 1204243)) (node (lf 14027399365) (lf 7305793435686459179020) (lf 14027399365) (lf 14027399365)) (lf 59930565173291) (lf 85770966892568)) (node (node (lf 720662262378037388) (lf 1053967664244621370) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040714443) (lf 7453250302382673575962) (lf 16040714443) (lf 16040714443)) (lf 132507192107217) (lf 125353654517814)) (node (node (lf 26941055131685) (lf 9150612001129799385178) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950551) (lf 7674755370644922777670) (lf 16711950551) (lf 16711950551)) (lf 3514795) (lf 125354795368476)))) (node (node (node (node (lf 1138821) (lf 9150485866255372320796) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 111063023394890) (lf 1450033) (lf 1450033)) (lf 990912328639266970) (lf 3277079)) (node (node (lf 42334217805837) (lf 128656551526476) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907571875973) (lf 7674755336560062316552) (lf 125907571875973) (lf 125907571875973)) (lf 7315693637) (lf 3490139)) (node (node (lf 10537312389) (lf 136347495383094) (lf 10537312389) (lf 10537312389)) (node (lf 8634058124478226456714) (lf 7453277320681902964756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7315742797) (lf 918820095219302428)) (node (node (lf 15100813457) (lf 8634085142770878251080) (lf 15100813457) (lf 15100813457)) (node (lf 114912724066449) (lf 7674737335355692335136) (lf 114912724066449) (lf 114912724066449)) (lf 1728691) (lf 1008926172627337306))) (node (node (node (lf 872488965) (lf 8855446047466539712540) (lf 872488965) (lf 872488965)) (node (lf 12416606373) (lf 7231790284410349322248) (lf 12416606373) (lf 12416606373)) (lf 15101305037) (lf 3309863)) (node (node (lf 1187979) (lf 128657491050586) (lf 1187979) (lf 1187979)) (node (lf 98531217821735768159698950) (lf 8781316788803793485836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029808136231) (lf 3285391)) (node (node (lf 50031738724379) (lf 1080981565829988406) (lf 50031738724379) (lf 50031738724379)) (node (lf 130306155323589) (lf 6272631657866327261206) (lf 130306155323589) (lf 130306155323589)) (lf 15906676909) (lf 1138772)) (node (node (lf 10773348923200854310916) (lf 8265123241897275113548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107619411) (lf 7453277330577507614758) (lf 6107619411) (lf 6107619411)) (lf 16577781975) (lf 1116978477548142616))) (node (node (node (lf 13221666949) (lf 13422362678) (lf 13221666949) (lf 13221666949)) (node (lf 4094124077) (lf 828750301493461000) (lf 4094124077) (lf 4094124077)) (lf 14967070935) (lf 3473723)) (node (node (lf 5436219409) (lf 136355548954736) (lf 5436219409) (lf 5436219409)) (node (lf 5436416071) (lf 828750301761896460) (lf 5436416071) (lf 5436416071)) (lf 8121016421) (lf 3187075)) (node (node (lf 33537319477275) (lf 963880277192015930) (lf 33537319477275) (lf 33537319477275)) (node (lf 5302214727) (lf 8191246163922941165590) (lf 5302214727) (lf 5302214727)) (lf 16175194319) (lf 94567328563244)) (node (node (lf 32438613270563) (lf 1026943867054456916) (lf 32438613270563) (lf 32438613270563)) (node (lf 14967038163) (lf 891820490707484740) (lf 14967038163) (lf 14967038163)) (lf 1958111) (lf 1117012562409111576))) (node (node (node (lf 900799099506311300) (lf 16107044922) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15235326147) (lf 7305703361494888349704) (lf 15235326147) (lf 15235326147)) (lf 6913040483) (lf 3211601)) (node (node (lf 10134659219) (lf 8855355984270085161004) (lf 10134659219) (lf 10134659219)) (node (lf 936859236700815496) (lf 8191264172823892541452) (lf 936859236700815496) (lf 936859236700815496)) (lf 109412288176133265261609002) (lf 109960223064088)) (node (node (lf 990879889489035404) (lf 918844280784126024) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1712209) (lf 936849887898239002) (lf 1712209) (lf 1712209)) (lf 132507124990128) (lf 131950724382774)) (node (node (lf 24741897609229) (lf 9150621013826612281444) (lf 24741897609229) (lf 24741897609229)) (lf 136354475983048) (lf 3227913) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 900805692213379100) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 9150666050922397696102) (lf 792728653582860428) (lf 792728653582860428)) (lf 104576584825608357357961290) (lf 3260685)) (node (node (lf 106507) (lf 123158724870216) (lf 106507) (lf 106507)) (node (lf 15235375299) (lf 936849886690279432) (lf 15235375299) (lf 15235375299)) (lf 15504023779) (lf 3391829)) (node (node (lf 12013723795) (lf 9150593961442522431532) (lf 12013723795) (lf 12013723795)) (node (lf 99739700883462732043010058) (lf 6272586620770541846548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411962059) (lf 119855827861528)) (node (node (lf 6375596059) (lf 1008916274136907848) (lf 6375596059) (lf 6375596059)) (node (lf 62127843418185) (lf 7305658338692754096160) (lf 62127843418185) (lf 62127843418185)) (lf 974947) (lf 112159514853452))) (node (node (node (lf 1204359) (lf 9150503880653881835548) (lf 1204359) (lf 1204359)) (node (lf 1369155862660481040) (lf 5903588682303826657288) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 6241869901) (lf 3522845)) (node (node (lf 95118293082253) (lf 15435874388) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026932878448541828) (lf 5903624713299868942348) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130307497435301) (lf 3408225)) (node (node (lf 84023517438318590189256710) (lf 1080973869248479286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 44535388921869) (lf 7674737328758622568468) (lf 44535388921869) (lf 44535388921869)) (lf 7315693645) (lf 1035913685262712860)) (node (node (lf 2886000675) (lf 9150611991234194735176) (lf 2886000675) (lf 2886000675)) (node (lf 123709085524113) (lf 7453250307880231714852) (lf 123709085524113) (lf 123709085524113)) (lf 2023543) (lf 1035951068658057312))) (node (node (node (lf 2483134469) (lf 11543167020) (lf 2483134469) (lf 2483134469)) (node (lf 12349489300) (lf 6124994647185017716744) (lf 12349489300) (lf 12349489300)) (lf 53332690034775) (lf 3260715)) (node (node (lf 113259362467974) (lf 131956428636256) (lf 113259362467974) (lf 113259362467974)) (node (lf 127008023044291) (lf 7231799293808627335180) (lf 127008023044291) (lf 127008023044291)) (lf 135805726941383) (lf 3359091)) (node (node (lf 85232590831888008332066826) (lf 1026943867054456886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 130305886822541) (lf 7453250300183650320406) (lf 130305886822541) (lf 130305886822541)) (lf 62129856929839) (lf 15033524320)) (node (node (lf 15369281669) (lf 9150593979034708475980) (lf 15369281669) (lf 15369281669)) (node (lf 14698569875) (lf 7674755353052736733222) (lf 14698569875) (lf 14698569875)) (lf 1007723) (lf 15704342552))) (node (node (node (lf 319495) (lf 15033172022) (lf 319495) (lf 319495)) (node (lf 1450145) (lf 6493992579054663139336) (lf 1450145) (lf 1450145)) (lf 53332555735073) (lf 3178821)) (node (node (lf 10805715081) (lf 1116987273641410604) (lf 10805715081) (lf 10805715081)) (node (lf 4899512329) (lf 7453232280287582666764) (lf 4899512329) (lf 4899512329)) (lf 8121098341) (lf 3441021)) (node (node (lf 51129505521685) (lf 1053952271081603130) (lf 51129505521685) (lf 51129505521685)) (node (lf 7449862223) (lf 7305631313796454940698) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796814) (lf 1026915282369413164)) (node (node (lf 90068884532267569981440010) (lf 1080992560946430036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16577650887) (lf 999907981276201030) (lf 16577650887) (lf 16577650887)) (lf 3227907) (lf 94568469331996)))) (node (node (node (node (lf 286731) (lf 7527172387765978988572) (lf 286731) (lf 286731)) (node (lf 1062946280693858444) (lf 675616917771436044) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 121510733373595) (lf 3244303)) (node (node (lf 1155211) (lf 131954818023496) (lf 1155211) (lf 1155211)) (node (lf 55530505183301) (lf 7674728314962298044424) (lf 55530505183301) (lf 55530505183301)) (lf 15772475619) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 8855473077860397006892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 113813212455107) (lf 828750302298767380) (lf 113813212455107) (lf 113813212455107)) (lf 1071986469458690218) (lf 128652189450264)) (node (node (lf 10625473221738958618640) (lf 8265123239698251857992) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101553901350691461298487312) (lf 7453277327278972731424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 811059) (lf 1053954472319729740))) (node (node (node (lf 1335435) (lf 1035913683047972892) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 828739306377019400) (lf 16174686353) (lf 16174686353)) (lf 6510321693) (lf 3293473)) (node (node (lf 6346382602072256233604) (lf 119861129461846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56630151028807) (lf 6493920523659648335884) (lf 56630151028807) (lf 56630151028807)) (lf 1062975421309026468) (lf 3506533)) (node (node (lf 14362534022) (lf 1080976068271767606) (lf 14362534022) (lf 14362534022)) (node (lf 100344827939109294114947084) (lf 8781559987581718446100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726117) (lf 1105974)) (node (node (lf 12013854883) (lf 8855491107652069310536) (lf 12013854883) (lf 12013854883)) (node (lf 8265082710607389065360) (lf 7453367401470543560740) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7986798679) (lf 1053967666459263076))) (node (node (node (lf 10000343173) (lf 11543412780) (lf 10000343173) (lf 10000343173)) (node (lf 2039993) (lf 7305586267904576503816) (lf 2039993) (lf 2039993)) (lf 12913148743045081579550) (lf 3244337)) (node (node (lf 3288473613) (lf 131956697071716) (lf 3288473613) (lf 3288473613)) (node (lf 8486466154191170060422) (lf 6272586616372495335436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365720846534) (lf 3252619)) (node (node (lf 981870491076804746) (lf 1117018059967332406) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8707854107422429315212) (lf 936849887629803542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143666798638) (lf 15435874315)) (node (node (lf 10847144912193109417990) (lf 8634112166567665778764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12544308434414017740820) (lf 7453376411968333201450) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 892989) (lf 131948911968280))) (node (node (node (lf 1368199) (lf 16107044918) (lf 1368199) (lf 1368199)) (node (lf 4765294659) (lf 7305658325498614562824) (lf 4765294659) (lf 4765294659)) (lf 15101321437) (lf 3260743)) (node (node (lf 14027071633) (lf 8412616112101741101100) (lf 14027071633) (lf 14027071633)) (node (lf 110514274869385) (lf 882806691430170636) (lf 110514274869385) (lf 110514274869385)) (lf 1621357445350457416) (lf 3383707)) (node (node (lf 88521223348365) (lf 119852807913530) (lf 88521223348365) (lf 88521223348365)) (node (lf 16040730831) (lf 7453223280784909303834) (lf 16040730831) (lf 16040730831)) (lf 62129856716849) (lf 9328820278)) (node (node (lf 1053936882281627786) (lf 9150666042126304673878) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 122609976533143) (lf 7674737355146901635140) (lf 122609976533143) (lf 122609976533143)) (lf 3318163) (lf 112160655638556)))) (node (node (node (node (lf 548899) (lf 8412616103305648078876) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 909811795379175450) (lf 3154468903) (lf 3154468903)) (lf 999920078253867210) (lf 3195157)) (node (node (lf 1155085) (lf 123158993305676) (lf 1155085) (lf 1155085)) (node (lf 97926681079912863791333380) (lf 7674737322161552801800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8634112179769926238370) (lf 3391835)) (node (node (lf 46731190509573) (lf 109955995090998) (lf 46731190509573) (lf 46731190509573)) (node (lf 129207314768067) (lf 7453223277486374420500) (lf 129207314768067) (lf 129207314768067)) (lf 1941613) (lf 10470121500)) (node (node (lf 10805813393) (lf 8855419050058031251528) (lf 10805813393) (lf 10805813393)) (node (lf 132505178595529) (lf 7674728328156437577760) (lf 132505178595529) (lf 132505178595529)) (lf 2023603) (lf 126452897726548))) (node (node (node (lf 1597603) (lf 8855419025868775440412) (lf 1597603) (lf 1597603)) (node (lf 3959840787) (lf 5903624711100845686792) (lf 3959840787) (lf 3959840787)) (lf 15101305051) (lf 3211559)) (node (node (lf 647185) (lf 136353804124246) (lf 647185) (lf 647185)) (node (lf 98530627489893313900199942) (lf 7453151215494289850380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449927719) (lf 3457387)) (node (node (lf 18143619751945) (lf 126450682986550) (lf 18143619751945) (lf 18143619751945)) (node (lf 121510062301387) (lf 828750302432985110) (lf 121510062301387) (lf 121510062301387)) (lf 16175177933) (lf 13691314252)) (node (node (lf 8338730055520019054755) (lf 1008918473160163404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 8191264186018032074788) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 10469212184))) (node (node (node (lf 11074117765) (lf 131952938975276) (lf 11074117765) (lf 11074117765)) (node (lf 11585104750433446281258) (lf 7305604282303086018568) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 15101321431) (lf 3522871)) (node (node (lf 5435957257) (lf 136354877866086) (lf 5435957257) (lf 5435957257)) (node (lf 44535120453701) (lf 7305604284502109274124) (lf 44535120453701) (lf 44535120453701)) (lf 1108016365720617126) (lf 3449251)) (node (node (lf 1286173) (lf 1117021358502264886) (lf 1286173) (lf 1286173)) (node (lf 5436465223) (lf 8191237156723686408214) (lf 5436465223) (lf 5436465223)) (lf 16175194347) (lf 16107266160)) (node (node (lf 15436406918) (lf 9150666036628746534988) (lf 15436406918) (lf 15436406918)) (node (lf 52232641372183) (lf 7453376415266868084784) (lf 52232641372183) (lf 52232641372183)) (lf 1933532) (lf 1026930672914726936))) (node (node (node (lf 9740205138888510980100) (lf 15301640250) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 13356277955) (lf 7305676339897124077576) (lf 13356277955) (lf 13356277955)) (lf 15101206689) (lf 3457357)) (node (node (lf 1543675923) (lf 9150485875051465343020) (lf 1543675923) (lf 1543675923)) (node (lf 114912455598217) (lf 7453367388276404027404) (lf 114912455598217) (lf 114912455598217)) (lf 59930564976683) (lf 85771235328024)) (node (node (lf 990879889489084564) (lf 1053968763756265530) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14966972615) (lf 7453277323980437848090) (lf 14966972615) (lf 14966972615)) (lf 132507191877809) (lf 128652189450294)) (node (node (lf 33538393350187) (lf 9150666044325327929434) (lf 33538393350187) (lf 33538393350187)) (lf 15034138824) (lf 3547567) (lf 126454307012636)))) (node (node (node (node (lf 1204357) (lf 918820091528314908) (lf 1204357) (lf 1204357)) (node (lf 62125695672337) (lf 111063023444042) (lf 62125695672337) (lf 62125695672337)) (lf 999919527894007962) (lf 3293463)) (node (node (lf 80999653353768227677749252) (lf 131955086458956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1026932878649893058) (lf 8191264170624869285896) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 6778560549) (lf 3539291)) (node (node (lf 85771907383428) (lf 109956800512054) (lf 85771907383428) (lf 85771907383428)) (node (lf 8634058123378647646346) (lf 909828289731313684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7315742765) (lf 85771235786780)) (node (node (lf 123156108116112) (lf 9150593976835685220424) (lf 123156108116112) (lf 123156108116112)) (node (lf 132506252353741) (lf 7674755349754201849888) (lf 132506252353741) (lf 132506252353741)) (lf 135255098540210) (lf 1026940571136852058))) (node (node (node (lf 1409359877) (lf 9150593952646429409308) (lf 1409359877) (lf 1409359877)) (node (lf 12416606357) (lf 7305577260705321746440) (lf 12416606357) (lf 12416606357)) (lf 15101304989) (lf 3326247)) (node (node (lf 1187975) (lf 131956025983066) (lf 1187975) (lf 1187975)) (node (lf 127007083520195) (lf 5682272791614206427148) (lf 127007083520195) (lf 127007083520195)) (lf 65427854647335) (lf 3309935)) (node (node (lf 32437673615379) (lf 1117010363385823286) (lf 32437673615379) (lf 32437673615379)) (node (lf 114912724033677) (lf 6493992586751244533782) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301) (lf 14362402902)) (node (node (lf 11611185315) (lf 8855419052257054507084) (lf 11611185315) (lf 11611185315)) (node (lf 14698602707) (lf 909828290939273254) (lf 14698602707) (lf 14698602707)) (lf 2039929) (lf 11543085080))) (node (node (node (lf 13221798021) (lf 13690830902) (lf 13221798021) (lf 13221798021)) (node (lf 4094124061) (lf 7231844327605877866504) (lf 4094124061) (lf 4094124061)) (lf 14967038159) (lf 3506491)) (node (node (lf 9731940489) (lf 900814488306368556) (lf 9731940489) (lf 9731940489)) (node (lf 44535120453641) (lf 7231844329804901122060) (lf 44535120453641) (lf 44535120453641)) (lf 6913040457) (lf 3219847)) (node (node (lf 15944730714125) (lf 981894675969933370) (lf 15944730714125) (lf 15944730714125)) (node (lf 6375989323) (lf 7674755344256643710998) (lf 6375989323) (lf 6375989323)) (lf 16040943847) (lf 918828891312324652)) (node (node (lf 58827831877675) (lf 1035951066443415636) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134471) (lf 909834889216999492) (lf 14430134471) (lf 14430134471)) (lf 16510730462) (lf 1117018059967332376))) (node (node (node (lf 900799099506311300) (lf 16643981370) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 13624729795) (lf 7453277314084833198088) (lf 13624729795) (lf 13624729795)) (lf 7181475939) (lf 3244369)) (node (node (lf 10403094675) (lf 9150503889449974857772) (lf 10403094675) (lf 10403094675)) (node (lf 1663051) (lf 6493929535256949604372) (lf 1663051) (lf 1663051)) (lf 109412288176133265261412394) (lf 112159246352408)) (node (node (lf 2214846491) (lf 8633995070778330677320) (lf 2214846491) (lf 2214846491)) (node (lf 62127843434573) (lf 7305793443383040573466) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919390896) (lf 109960491597896)) (node (node (lf 26941055082509) (lf 8855491123045232099428) (lf 26941055082509) (lf 26941055082509)) (lf 16644833480) (lf 3260681) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 286725) (lf 85767544586268) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 9150666053121420951658) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 104576584825608357357961242) (lf 3293453)) (node (node (lf 221195) (lf 125357748158536) (lf 221195) (lf 221195)) (node (lf 8338874188302428700867) (lf 999900281473581064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772459235) (lf 3424597)) (node (node (lf 14161207443) (lf 8634103141776224976940) (lf 14161207443) (lf 14161207443)) (node (lf 99740291179273090748661770) (lf 828747003763834900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411765419) (lf 123154362794008)) (node (node (lf 6375596055) (lf 1026930672914825288) (lf 6375596055) (lf 6375596055)) (node (lf 62128917192781) (lf 7453232291282698944544) (lf 62128917192781) (lf 62128917192781)) (lf 974931) (lf 981896878281670732))) (node (node (node (lf 1335431) (lf 981870486714220572) (lf 1335431) (lf 1335431)) (node (lf 11879686289) (lf 6051162634893771505672) (lf 11879686289) (lf 11879686289)) (lf 6241869853) (lf 3178785)) (node (node (lf 112710479126669) (lf 15704342612) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026932878649892996) (lf 6051198665889813790732) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 129757741859012) (lf 3440993)) (node (node (lf 84023517546408279781031942) (lf 112155823800374) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 42336231399437) (lf 8191246162823429537812) (lf 42336231399437) (lf 42336231399437)) (lf 7315693613) (lf 1053928084040663068)) (node (node (lf 11208532131) (lf 8634112164368642523208) (lf 11208532131) (lf 11208532131)) (node (lf 132505178546321) (lf 7453277329477995986980) (lf 132505178546321) (lf 132505178546321)) (lf 8121147495) (lf 1053965467436007520))) (node (node (node (lf 4630618117) (lf 11543199788) (lf 4630618117) (lf 4630618117)) (node (lf 11946721428) (lf 6493929528659879837704) (lf 11946721428) (lf 11946721428)) (lf 53332690034767) (lf 3309867)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (node (lf 127008023109831) (lf 7453160222693544607756) (lf 127008023109831) (lf 127008023109831)) (lf 135805726941351) (lf 3391859)) (node (node (lf 85232590957989897410068490) (lf 1080987063388209206) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8117504253868195217548) (lf 7453277321781414592534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856897103) (lf 15301927012)) (node (node (lf 1026915284114751620) (lf 8634103159368411021388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981902380672499858) (lf 7453277332776530870314) (lf 981902380672499858) (lf 981902380672499858)) (lf 1007707) (lf 16107044888))) (node (node (node (lf 581639) (lf 15301640246) (lf 581639) (lf 581639)) (node (lf 12416589985) (lf 7453223270889304653832) (lf 12416589985) (lf 12416589985)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 11879456905) (lf 7527172396562072010796) (lf 11879456905) (lf 11879456905)) (node (lf 5436416009) (lf 828755799320117260) (lf 5436416009) (lf 5436416009)) (lf 7584129097) (lf 3473789)) (node (node (lf 85837127663781805736280084) (lf 1080973869248479290) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027448523) (lf 7453205266386399789082) (lf 14027448523) (lf 14027448523)) (lf 1974385) (lf 1053936880133685292)) (node (node (lf 129204227498147) (lf 1117024657037197396) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430036119) (lf 936859785516154954) (lf 14430036119) (lf 14430036119)) (lf 3252619) (lf 10469425180)))) (node (node (node (node (lf 548875) (lf 900805693018800156) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 909808496441638932) (lf 3288719403) (lf 3288719403)) (lf 122610245066955) (lf 3260687)) (node (node (lf 1269899) (lf 136352864600136) (lf 1269899) (lf 1269899)) (node (lf 55531042054213) (lf 8191237149027105013768) (lf 55531042054213) (lf 55531042054213)) (lf 15504007363) (lf 3408215)) (node (node (lf 1220629) (lf 8855491092258906521644) (lf 1220629) (lf 1220629)) (node (lf 120410416455883) (lf 7305631310497920057364) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458493610) (lf 131950455947288)) (node (node (lf 87046200935750735069642768) (lf 8412697192288196706376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101553901350691461298454544) (lf 891813892027105312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 111830139851395718072385586) (lf 117657073008724))) (node (node (node (lf 1597579) (lf 1080949679992766492) (lf 1597579) (lf 1597579)) (node (lf 131953275011216) (lf 7305541231908302716936) (lf 131953275011216) (lf 131953275011216)) (lf 6241820749) (lf 3195173)) (node (node (lf 7526974222789667537028) (lf 125358687682646) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56630687899719) (lf 828743704692031500) (lf 56630687899719) (lf 56630687899719)) (lf 129757741613220) (lf 3309929)) (node (node (lf 18143619768341) (lf 1117004865827602486) (lf 18143619768341) (lf 18143619768341)) (node (lf 100344827939107644646129676) (lf 5903651740395191353366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726093) (lf 1138742)) (node (node (lf 15235080355) (lf 9150639012831959007304) (lf 15235080355) (lf 15235080355)) (node (lf 8855378520966094717072) (lf 7674728330355460833316) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7986798647) (lf 1080989264223535204))) (node (node (node (lf 11074084997) (lf 119858310889516) (lf 11074084997) (lf 11074084997)) (node (lf 33539064487963) (lf 7453160220494521352200) (lf 33539064487963) (lf 33539064487963)) (lf 123710025195735) (lf 3309873)) (node (node (lf 5435957261) (lf 136354743648356) (lf 5435957261) (lf 5435957261)) (node (lf 8486466157489772093574) (lf 6493947545257412608012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1108016365720846502) (lf 3375481)) (node (node (lf 119857237680266) (lf 1080990361923141686) (lf 119857237680266) (lf 119857237680266)) (node (lf 8707854109071898083468) (lf 7305793441184017317910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143398363182) (lf 15436177510)) (node (node (lf 88859811120685952352403462) (lf 8855473095452583051340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509764628) (lf 7674755355251759988778) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 761917) (lf 136347495350296))) (node (node (node (lf 1630343) (lf 16643981366) (lf 1630343) (lf 1630343)) (node (lf 5033730115) (lf 7453232278088559411208) (lf 5033730115) (lf 5033730115)) (lf 15101321425) (lf 3293511)) (node (node (lf 14027202705) (lf 8486403088396713525292) (lf 14027202705) (lf 14027202705)) (node (lf 14027399367) (lf 909828289194442764) (lf 14027399367) (lf 14027399367)) (lf 1925227) (lf 1105931)) (node (node (lf 121506840682645) (lf 1053962166686400570) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893198023) (lf 7453232287984164061210) (lf 13893198023) (lf 13893198023)) (lf 7583965233) (lf 119856096297014)) (node (node (lf 128654337392778) (lf 9150593986731289870426) (lf 128654337392778) (lf 128654337392778)) (node (lf 9076798001593970114710) (lf 8191246189211708604484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935) (lf 10469670940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486403079600620503068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 909817292534661156) (lf 7449468971) (lf 7449468971)) (lf 999920078253867162) (lf 3162391)) (node (node (lf 24740957921293) (lf 125358016593996) (lf 24740957921293) (lf 24740957921293)) (node (lf 125907571876035) (lf 8191246156226359771144) (lf 125907571876035) (lf 125907571876035)) (lf 1876069) (lf 3440987)) (node (node (lf 10182728842672787832836) (lf 128649974464566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8043708269824413548682) (lf 7453232284685629177876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584194667) (lf 774704907143184412)) (node (node (lf 123705863938193) (lf 9150566955237920948296) (lf 123705863938193) (lf 123705863938193)) (node (lf 123709085556937) (lf 8191237162221244547104) (lf 123709085556937) (lf 123709085556937)) (lf 1859795) (lf 128652189450324))) (node (node (node (lf 7158066364012550996100) (lf 8412724189696705167388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6493920521460625080328) (lf 1466531) (lf 1466531)) (lf 14832853197) (lf 3227943)) (node (node (lf 647199) (lf 125358956118106) (lf 647199) (lf 647199)) (node (lf 98531217785703672605851654) (lf 7674512144379207122956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6912794663) (lf 3162479)) (node (node (lf 1269787) (lf 131948912214070) (lf 1269787) (lf 1269787)) (node (lf 130306155323595) (lf 7305631311597431685142) (lf 130306155323595) (lf 130306155323595)) (lf 16175177901) (lf 13691347020)) (node (node (lf 1351717) (lf 1035940071327039564) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 8781559996377811468324) (lf 5839167571) (lf 5839167571)) (lf 2023655) (lf 1026906483658555416))) (node (node (node (lf 13221601413) (lf 136350985551916) (lf 13221601413) (lf 13221601413)) (node (lf 11585104750433446281242) (lf 7453178234893030866952) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15101321423) (lf 3359035)) (node (node (lf 3288604689) (lf 131957099724906) (lf 3288604689) (lf 3288604689)) (node (lf 4899528773) (lf 7453178237092054122508) (lf 4899528773) (lf 4899528773)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 18143888236565) (lf 1117024657037197366) (lf 18143888236565) (lf 18143888236565)) (node (lf 6376005711) (lf 7453376400973216923670) (lf 6376005711) (lf 6376005711)) (lf 16175194343) (lf 16644104312)) (node (node (lf 126455045701766) (lf 1008926169741606996) (lf 126455045701766) (lf 126455045701766)) (node (lf 12618104422856248672326) (lf 7674737344151785357360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577847519) (lf 1053952271081603096))) (node (node (node (lf 9740205143287027277830) (lf 15435874362) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 13624713411) (lf 7453250292487068925960) (lf 13624713411) (lf 13624713411)) (lf 1013431976714698912) (lf 3490125)) (node (node (lf 1812111379) (lf 8412634126500250615852) (lf 1812111379) (lf 1812111379)) (node (lf 13490495625) (lf 7453376395475658784780) (lf 13490495625) (lf 13490495625)) (lf 61030076604459) (lf 1105944)) (node (node (lf 990879889489084556) (lf 1117021358502264890) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16040714439) (lf 882806692369694746) (lf 16040714439) (lf 16040714439)) (lf 132507057660081) (lf 131950455947318)) (node (node (lf 26941055131661) (lf 9150666047623862812768) (lf 26941055131661) (lf 26941055131661)) (lf 16644833494) (lf 3178761) (lf 128653330300956)))) (node (node (node (node (lf 1335429) (lf 8265060165114212745244) (lf 1335429) (lf 1335429)) (node (lf 1369121227842879504) (lf 909835984232333382) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1810525) (lf 3162395)) (node (node (lf 81000833945388945089052676) (lf 136353133035596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 918844288368394372) (lf 8781559980984648679432) (lf 918844288368394372) (lf 918844288368394372)) (lf 107598678076771388835266596) (lf 3277151)) (node (node (lf 1237015) (lf 981894675969933366) (lf 1237015) (lf 1237015)) (node (lf 8634058124478159274122) (lf 7305793440084505690132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584194661) (lf 981870490002604060)) (node (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 123709085556881) (lf 8191264183819008819232) (lf 123709085556881) (lf 123709085556881)) (lf 991349) (lf 1053962168901124186))) (node (node (node (lf 2483101701) (lf 9150611967044938924060) (lf 2483101701) (lf 2483101701)) (node (lf 12013838485) (lf 7453151213295266594824) (lf 12013838485) (lf 12013838485)) (lf 14832738461) (lf 3162411)) (node (node (lf 1695889) (lf 136354072559706) (lf 1695889) (lf 1695889)) (node (lf 127007486189767) (lf 6051207673089068548108) (lf 127007486189767) (lf 127007486189767)) (lf 131407143526599) (lf 3342703)) (node (node (lf 50031738740763) (lf 1026940568519524406) (lf 50031738740763) (lf 50031738740763)) (node (lf 121510062301325) (lf 7453223278585886048278) (lf 121510062301325) (lf 121510062301325)) (lf 8855504637150434525356) (lf 14630838362)) (node (node (lf 15369281699) (lf 9150566957436944203852) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 7453367402570055188518) (lf 14430134467) (lf 14430134467)) (lf 206716307161204) (lf 442392))) (node (node (node (lf 1105927) (lf 688182) (lf 1105927) (lf 1105927)) (node (lf 4094009373) (lf 7305631303900850290696) (lf 4094009373) (lf 4094009373)) (lf 1008928926708973774) (lf 3522875)) (node (node (lf 10805715085) (lf 1080958476085542956) (lf 10805715085) (lf 10805715085)) (node (lf 4899528713) (lf 7305631306099873546252) (lf 4899528713) (lf 4899528713)) (lf 8121098343) (lf 3375485)) (node (node (lf 33537051025429) (lf 1008916274136809530) (lf 33537051025429) (lf 33537051025429)) (node (lf 7449731147) (lf 6272613645666841002010) (lf 7449731147) (lf 7449731147)) (lf 131407411994831) (lf 94567328809004)) (node (node (lf 58827831894059) (lf 1080987063388209236) (lf 58827831894059) (lf 58827831894059)) (node (lf 14967038151) (lf 936856486981271620) (lf 14967038151) (lf 14967038151)) (lf 3162371) (lf 1117019159478976536))) (node (node (node (lf 109960357789828) (lf 112163608428616) (lf 109960357789828) (lf 109960357789828)) (node (lf 14161600707) (lf 882806691161735176) (lf 14161600707) (lf 14161600707)) (lf 7181492323) (lf 3293521)) (node (node (lf 12013707411) (lf 1116987273641623596) (lf 12013707411) (lf 12013707411)) (node (lf 50032947060803) (lf 828744804740546580) (lf 50032947060803) (lf 50032947060803)) (lf 109412288167125515646877738) (lf 9060384792)) (node (node (lf 2214846487) (lf 8855355999663247949896) (lf 2214846487) (lf 2214846487)) (node (lf 62127843434569) (lf 7674737332057157451802) (lf 62127843434569) (lf 62127843434569)) (lf 132507124760752) (lf 1026930672914726919)) (node (node (lf 97318390292645) (lf 9150639028225121796196) (lf 97318390292645) (lf 97318390292645)) (lf 1794139) (lf 3293449) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 548869) (lf 981870486714007580) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 666609718516678668) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 104576584816600607743361050) (lf 3162383)) (node (node (lf 352267) (lf 126457259802696) (lf 352267) (lf 352267)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 15369789635) (lf 3473749)) (node (node (lf 12013756563) (lf 8855464070661142249516) (lf 12013756563) (lf 12013756563)) (node (lf 99740291233317385855918090) (lf 7453178241490100633620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 129207851638955) (lf 125353386082328)) (node (node (lf 1318945) (lf 1053952271081701448) (lf 1318945) (lf 1318945)) (node (lf 101553310987325458780586000) (lf 7453250305681208459296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974899) (lf 1008918476045942860))) (node (node (node (lf 1597575) (lf 1008892084881096732) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 6272523563778688778248) (lf 16174686381) (lf 16174686381)) (lf 6510321749) (lf 3244321)) (node (node (lf 112711552868493) (lf 16107044948) (lf 112711552868493) (lf 112711552868493)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (lf 129757741858980) (lf 3490145)) (node (node (lf 10134634630) (lf 1008918473160097846) (lf 10134634630) (lf 10134634630)) (node (lf 44535388872717) (lf 7674755343157132083220) (lf 44535388872717) (lf 44535388872717)) (lf 7315497005) (lf 1080949681804935196)) (node (node (lf 11476967587) (lf 8855473093253559795784) (lf 11476967587) (lf 11476967587)) (node (lf 132506252353681) (lf 909828290805055524) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479) (lf 1117015861950873696))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (node (lf 12349374612) (lf 828744803935240200) (lf 12349374612) (lf 12349374612)) (lf 105784551419033653416149022) (lf 3178801)) (node (node (lf 1140957193) (lf 126459138850916) (lf 1140957193) (lf 1140957193)) (node (lf 7896134315035445444742) (lf 7674521151578461880332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407143297191) (lf 3424627)) (node (node (lf 120407060603027) (lf 1035953265466703926) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707800064226900869260) (lf 882806692101259286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13503521126143666995246) (lf 15301959780)) (node (node (lf 10846928735012479320070) (lf 8855464088253328293964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12544308438262509879364) (lf 909828291207708714) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007675) (lf 16643981336))) (node (node (node (lf 1122439) (lf 15435874358) (lf 1122439) (lf 1122439)) (node (lf 12349472928) (lf 828753600028393480) (lf 12349472928) (lf 12349472928)) (lf 1585320401457348640) (lf 3162439)) (node (node (lf 14026940553) (lf 900814489111822380) (lf 14026940553) (lf 14026940553)) (node (lf 114912455614661) (lf 7453250294686092181516) (lf 114912455614661) (lf 114912455614661)) (lf 8121000009) (lf 3506557)) (node (node (lf 85837127663781805736280076) (lf 1117002666804314170) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448519) (lf 6272631660065350516762) (lf 14027448519) (lf 14027448519)) (lf 7584211025) (lf 1080958477897957420)) (node (node (lf 94569476931722) (lf 9150611998930776129622) (lf 94569476931722) (lf 94569476931722)) (node (lf 122609976631495) (lf 999910180299456586) (lf 122609976631495) (lf 122609976631495)) (lf 3260675) (lf 10469457948)))) (node (node (node (node (lf 286739) (lf 8043681221830785957916) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 765696606900404250) (lf 3288719399) (lf 3288719399)) (lf 122610245066907) (lf 3293455)) (node (node (lf 1400971) (lf 13690896460) (lf 1400971) (lf 1400971)) (node (lf 55531042086981) (lf 8781532959386884407304) (lf 55531042086981) (lf 55531042086981)) (lf 15504007331) (lf 3424599)) (node (node (lf 46731190509587) (lf 9150638997438796218412) (lf 46731190509587) (lf 46731190509587)) (node (lf 129206375243971) (lf 7453205263087864905748) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954) (lf 136348502523928)) (node (node (lf 10625756950164884652048) (lf 8486484168583169130568) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912858317001) (lf 909828290536620064) (lf 114912858317001) (lf 114912858317001)) (lf 2023651) (lf 119856096297044))) (node (node (node (lf 1335443) (lf 1116978477548601372) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 7453115184498247565320) (lf 3959873587) (lf 3959873587)) (lf 6241820701) (lf 3227941)) (node (node (lf 7527046280383705464964) (lf 126458199326806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56630151012419) (lf 7231790286609372577804) (lf 56630151012419) (lf 56630151012419)) (lf 1892455) (lf 3359083)) (node (node (lf 13745439023113) (lf 123151745450038) (lf 13745439023113) (lf 13745439023113)) (node (lf 100344827939109294114897932) (lf 6272586621870053474326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726061) (lf 1138746)) (node (node (lf 12013887651) (lf 9150666034429723279432) (lf 12013887651) (lf 12013887651)) (node (lf 8855446076609906933904) (lf 8191246171619522560036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7986667575) (lf 1117019160485757030))) (node (node (node (lf 13221568645) (lf 125355869110316) (lf 13221568645) (lf 13221568645)) (node (lf 33539064422427) (lf 7674521149379438624776) (lf 33539064422427) (lf 33539064422427)) (lf 15101321435) (lf 3359031)) (node (node (lf 2214731785) (lf 128658296356966) (lf 2214731785) (lf 2214731785)) (node (lf 8486466157489704943750) (lf 828747003226963980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071983720075411622) (lf 3408249)) (node (node (lf 981870491076804746) (lf 1117019159478976566) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1695823) (lf 7453367393773962166294) (lf 1695823) (lf 1695823)) (lf 13503516619794991923246) (lf 15704612970)) (node (node (lf 11208507526) (lf 8855491109851092566092) (lf 11208507526) (lf 11208507526)) (node (lf 1761367) (lf 909828291610361904) (lf 1761367) (lf 1761367)) (lf 14020074998952721350716) (lf 109955995090968))) (node (node (node (lf 9739988966106397196292) (lf 13422362682) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6644342851) (lf 7674593206973476683784) (lf 6644342851) (lf 6644342851)) (lf 15101321377) (lf 3342663)) (node (node (lf 7674638256168252833928) (lf 8633977040986658373676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13490512009) (lf 936849886958714892) (lf 13490512009) (lf 13490512009)) (lf 59930565173323) (lf 9328574471)) (node (node (lf 121506572181645) (lf 1117012562409111610) (lf 121506572181645) (lf 121506572181645)) (node (lf 14966972619) (lf 6494019610548032061466) (lf 14966972619) (lf 14966972619)) (lf 13577312605488510795824) (lf 123154631229494)) (node (node (lf 1417261) (lf 8855464095949909688410) (lf 1417261) (lf 1417261)) (node (lf 15101255881) (lf 8191291225207982391364) (lf 15101255881) (lf 15101255881)) (lf 3482023) (lf 119857237147676)))) (node (node (node (node (lf 1106053) (lf 8633977032190565351452) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 909817292937314340) (lf 7449468967) (lf 7449468967)) (lf 999920078253801626) (lf 3227927)) (node (node (lf 24740957888517) (lf 126457528238156) (lf 24740957888517) (lf 24740957888517)) (node (lf 125907840344261) (lf 8781541966586139164680) (lf 125907840344261) (lf 125907840344261)) (lf 6778806341) (lf 3473755)) (node (node (lf 10537312403) (lf 131948912001078) (lf 10537312403) (lf 10537312403)) (node (lf 8634004080183119200394) (lf 7453250299084138692628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742821) (lf 85771235541020)) (node (node (lf 15100813469) (lf 8412724213885960978504) (lf 15100813469) (lf 15100813469)) (node (lf 132505178579145) (lf 7453376406470775062560) (lf 132505178579145) (lf 132505178579145)) (lf 1859763) (lf 1053959969877868630))) (node (node (node (lf 1089541) (lf 8486511165991677591580) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 828743704423596040) (lf 1466515) (lf 1466515)) (lf 14832853149) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 126458467762266) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 98531217821735768226848774) (lf 8191020978444014092300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 56631493189671) (lf 3244399)) (node (node (lf 32437673631771) (lf 136347495596086) (lf 32437673631771) (lf 32437673631771)) (node (lf 121510062301381) (lf 7453205264187376533526) (lf 121510062301381) (lf 121510062301381)) (lf 15906676941) (lf 1106004)) (node (node (lf 1315075282931302404) (lf 1080976068271833164) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6107603027) (lf 7453250308979743342630) (lf 6107603027) (lf 6107603027)) (lf 2023639) (lf 1080949679992307736))) (node (node (node (lf 11074183301) (lf 475190) (lf 11074183301) (lf 11074183301)) (node (lf 94905178115550791936065562) (lf 6125039683181291503624) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610245099727) (lf 3440955)) (node (node (lf 5436088337) (lf 136355146301546) (lf 5436088337) (lf 5436088337)) (node (lf 40136939708425) (lf 6272613637970259607564) (lf 40136939708425) (lf 40136939708425)) (lf 7584145509) (lf 3539321)) (node (node (lf 18143888236557) (lf 109956800512058) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449747535) (lf 7674737329858134196246) (lf 7449747535) (lf 7449747535)) (lf 132507192058063) (lf 16644137080)) (node (node (lf 1400875) (lf 1117012562409111636) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 7674755358550294872112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023663) (lf 1117002666804314136))) (node (node (node (lf 79174032212100) (lf 15704342586) (lf 79174032212100) (lf 79174032212100)) (node (lf 14161584323) (lf 7231916385199915925512) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3178833)) (node (node (lf 1812127763) (lf 8633995055385167888428) (lf 1812127763) (lf 1812127763)) (node (lf 14027399305) (lf 7674755338759085572108) (lf 14027399305) (lf 14027399305)) (lf 109412288176133265261609034) (lf 9328574488)) (node (node (lf 990878240020267148) (lf 1117024657037197370) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040845519) (lf 909828290133966874) (lf 16040845519) (lf 16040845519)) (lf 132507124990160) (lf 131948911968267)) (node (node (lf 59926672416811) (lf 8855473108646722584676) (lf 59926672416811) (lf 59926672416811)) (lf 16644751560) (lf 3211529) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 8486421093999130017820) (lf 1597573) (lf 1597573)) (node (lf 11216124826914795126800) (lf 5460866824533992112136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6510321755) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 15033172052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412634141899923931268) (lf 5534689831825006821388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497681093) (lf 3318163)) (node (node (lf 47832447000599) (lf 1026930672914726966) (lf 47832447000599) (lf 47832447000599)) (node (lf 1679437) (lf 7453367392674450538516) (lf 1679437) (lf 1679437)) (lf 7584194637) (lf 1008892087766876188)) (node (node (lf 2617548835) (lf 8634103157169387765832) (lf 2617548835) (lf 2617548835)) (node (lf 132505178579089) (lf 8781559994178788212768) (lf 132505178579089) (lf 132505178579089)) (lf 958565) (lf 1080983766665396314))) (node (node (node (lf 4630585349) (lf 8855491083462813499420) (lf 4630585349) (lf 4630585349)) (node (lf 12416491669) (lf 7674512142180183867400) (lf 12416491669) (lf 12416491669)) (lf 1008927827197264028) (lf 3195179)) (node (node (lf 1695883) (lf 125359358771296) (lf 1695883) (lf 1695883)) (node (lf 127008023060679) (lf 6272568601973985820684) (lf 127008023060679) (lf 127008023060679)) (lf 131407143526567) (lf 3457393)) (node (node (lf 50031738707987) (lf 1080983764853276726) (lf 50031738707987) (lf 50031738707987)) (node (lf 130306155323533) (lf 7453232285785140805654) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 14630871130)) (node (node (lf 11611185285) (lf 8486511192379956658252) (lf 11611185285) (lf 11611185285)) (node (lf 14430134419) (lf 7453376409769309945894) (lf 14430134419) (lf 14430134419)) (lf 16712130745) (lf 13422362648))) (node (node (node (lf 73735) (lf 14362001462) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 7453205256490795139080) (lf 1515697) (lf 1515697)) (lf 1843297) (lf 3350935)) (node (node (lf 11879456909) (lf 1116987273641377836) (lf 11879456909) (lf 11879456909)) (node (lf 5436416069) (lf 7453205258689818394636) (lf 5436416069) (lf 5436416069)) (lf 7584145481) (lf 3391869)) (node (node (lf 18143888187405) (lf 1026930672914726970) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375989319) (lf 828750302701420570) (lf 6375989319) (lf 6375989319)) (lf 16040943823) (lf 981879286095626284)) (node (node (lf 58827831861283) (lf 1117015860944044116) (lf 58827831861283) (lf 58827831861283)) (node (lf 16577716439) (lf 909835988728627270) (lf 16577716439) (lf 16577716439)) (lf 3187075) (lf 1080992560946429976))) (node (node (node (lf 109960827576454) (lf 13422461000) (lf 109960827576454) (lf 109960827576454)) (node (lf 15235342531) (lf 891813890416492552) (lf 15235342531) (lf 15235342531)) (lf 6913024035) (lf 3342673)) (node (node (lf 14161191059) (lf 9150548925446248644652) (lf 14161191059) (lf 14161191059)) (node (lf 58829979623499) (lf 7453160227091591118868) (lf 58829979623499) (lf 58829979623499)) (lf 109412288176132714901618730) (lf 9328820248)) (node (node (lf 6375612447) (lf 963880277192114248) (lf 6375612447) (lf 6375612447)) (node (lf 62128917192783) (lf 7674755346455666966554) (lf 62128917192783) (lf 62128917192783)) (lf 132506990543024) (lf 1026930672914726923)) (node (node (lf 97318390243469) (lf 9150666049822886068324) (lf 97318390243469) (lf 97318390243469)) (lf 52232909840411) (lf 3178765) (lf 900805692213346332))))))
set_option maxRecDepth 524288 in
private def p19602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b22e7c6e90b9d1b8e37385ce8dbf1b7c2e746dd8dba173a364c6e50b9d179e37185ce8b1b1b242c640158bce00522f1c5e3002917862f080148bbb177400a4609819e017c3044c978b8a325a18ac091062902c604580b0815f022c0574c0780d6301a18bc091062d0c6e048831a83a301ac0e841d380d6074a0f6c08f03d9079e04781e69823023c60841eb811e07aa164c06d059104ae034812a80ff019c03f40ad811602b2055c08b015504a6034812880f7019c03d414b811a052a0a4c08d0291053e046814e859701b416542cd80da0b32163c06d058d30be13d8c2e984b01346124079809e01e20eac06b03a9314e0bd8c52993314dc2e94609993201ba303c23f15c10aa6068803b01ea335a05bc35f016e315c30386090db21b6c2fa85e100e60aa400a4ba3847e2e8a629c0d10266055464c8c5299b700ec66cc0d119af184c6294cd5847e2daa669c0d118a53346294857e9867037404580ad015630340cd4c1582e21eca31ec63d02ae0554559463d95be056c587461d9866078203ec1f503e22b8203bc08500ce01dc03e80e705ea0bbc5e68bc917960c9c02283530c61185602480db185117e607b818101a202142fa85f90db21b2c30a861d0c7a189c655814103c2063412781f717ea107c60a4cc5998a118430386d90c4a0642667c23f1741333611f8b18855f09a415783cf095e0d3c665cbd3059f01b41674c958a5e081a30fcc950c3d19c632f86709873013461c46398db218722f4c0150bd218e2664c0f3025a0482663c067009a01ea662c0d906aa02da306c60d016d30ae0268c2a998703b41b380c299830ed43614cbf81da17b61b480c2813f17b404f4cbd85fe2202333c6670be931d663a80b6997710c43614cb9811e030a18cc091063132de02f80b70c0e1b642fa8073000a315a114c229018531de05b8c7702450c76048831c996b321c32045e581a20d642f24cb186a2017c1388cb09967017c658c2db056932be068835f096a1792305c60b016d32b633b83888c17182c64380728c23184405b4cab80be04c409145e585ba017c2f24ca98c0e02da62bcc5703911b1637086c50b19329e02f803d00dd3296643864a9947017c01f82e300e13286230838c98eb31d40e54c65802a02dc63285e08c8b1a7c3224c67811e319a64fc06907c204a264ec0f9024d19be32f866e8bdb17b405b4c9b8c1202da309c61302293266644818a992f107c1dc84430809325635c86429927191434f86049907022c06f81ff190517ae2f5867e8bd31a7c2f44c918b9e1b3c37086de98c331840c745bd8b3a0edc21085bc8d271b8434946d18da61b42307c60f016d1a0e3708682986718f4619821c92e313644b84c8f84ce313e06e8c4e8c27184c36d85f6991b0dac061412780d2049a645c6d90c7918d636586349913189c643c6cb0bf1314e0318c52990b04c40c5465580c202dc63b81248c931bac32a463f8c7e192410f4c53807601ba609cc53043d1b0e2c685cf18261b0a641c053015531ee0438063034631ec0f0863319031b6c31f4c7598ea18d263fc19704cd31c60318c7a8c6305ec0ab80b7013a17b630386d90bfd17ae05b85ed0c21177e31886390bbe17ac2fa866d18e119a630580b68bcb02dc303860b0bbe17942fa866918e331c40394c7d8d9619a263dc1a30391192636d864898f302441b280c298e731cc05b46178d96185a63bc61718eb1b2c3054c738c1a30c4090464d8bd61932638c0070569313e045816b189d31be36c861498db018401e80cf0262314603780b718a217d20e7c06b039d31ae35c861e98bf317c3184c698db218c2633c1a703d9199e36c866698cb1b6c3044c63869e062c630c0b718a218920a6c08d0299186630c86b90c6d317e36c85f498bb1b6c30941e9811e07a262dc5eb0c713166024807698af18e405b85eb0c1d315610e8c53816e191c628c6d90c0d313e02880aa8d7f01ac0d281ce8ca7019c03e45ef8bde1afa179c04f05e5054604681508be717cc3294c41835606b42cd45f1887a31022dec3c90d1216f42f886d482cb04e40b246a588ce16841da86a50d0a0f22327c6eb0c9d31362ce85bc989710d42e94c49823e0922363c6c70b19188631086858da61a1232dc6990d52196a623c6810d231bac3484c45880a163434a86d30d8d0f561ea86810d171bac34544938926166a621c22b0185124e0178031092531060c980a502e930fe2d7811f07ad0ec623286d10da61a921d4c3a9017a0ec261ec5a1076a0f1a61dc01b00620a72085c3eb07ce042a61cc06701ca01da610c27b184130de048836d04f60c7261ac21f0c6230ce36c864698631ae430c4c2f80da0db41634c2d86ee030a615c0e31853019c03b407981c6019c17a8078984f14ec2e94c2580ce039403d4c238cce1b6433b4c2181220db418a4c1f86ce01b4173827305910bce03380e705e601e260ec1c3037a00d260dc53b183310f42e94c178846171417f8519080630562e7869118271bac36e4c118352079a607c5c50a320bfc27d4c0d8a76302e21c85d29813171421182ff080d301e26381d4980b107c2024c0381fe04240b94c018b3a169c2de414b8212052a5ffc5950b22073c2684bfd8b3a2fee2d485bc97ef2fdc5fcc51b11a92fde0e0885283ab06a40ea4bf5883e171422183b908052fce28f84290651) (ReplayFast.packedGroup 6 0xf40f0863f0c8232046438c9b06fa01ca50bc20d010e078431f86411902321c64d837d00e918960398007056506de5de8ae102aa2c4a09bc1b7193a05ec06a81a300c60834043808b0c4a04c45ad82e50ada18fc0f780af063e04dc1a78353162a2d52312cc9d01aa2ef430e81ef0156054c11f8a151762285c59e82e50bf201d20dbc17b01aa061c0d1820d010e022c0db813302622bfc034812b0c4a0f9437484b5164106de0db861c953b02dc54dc26116c92a2610784b30ad230d40e445458bfe2db209bc6a91959036e05b85ff026e151406d80e1153203540bd81a300c608340438ba1177d15162ff80b7026e2c3c06a817b0346018c1068087177e2cfc54c8c9d149a03dc65a834f0346018c106808703e21b040f0863f095e19042a28a9d0bb22a6c1af8a91183e0bb454482c9008e09a42f14b3f8116068c031820d010e2cfc5dfc60f0c8a07840f88cb4967f0d3c1a98a91162b01b40614b0f80a230a2315c3570ad6183c34f854a836f07bc0db4625869e030a09bc0d502f6018c1068087026e036c0708a3d15320554312812d149a04ac1f283e115222a6c1af846118c1189606a817b00c60834043818b0c4a18ac354856b06aa2cfa315c20d0c56187e3268220826f061c0d1820d026e2c3c0f081ef03e2187a587c08b01aa05ec031820d010e32043228c9b0c2a28f40968a4d00d204ac1f08cb315360d8c54e4a6587c204aa09bc1a3041a04dc0f081f103de061c30fc61514ca014c0dbcbc3015504de06a817b0c8618a430a8a3d02aa062a05bc5ff0346021c0db80d1016e04dc6618ade8c3b03440d1820d0d82078431f864109be2c52154c3eb059d04de2ff81a3036e04dc05b826115d904de068820d010e07d430e40b785522e3c1548087041a17fc0d181b701a204dc05b861f161d2e0619f85d28c3f034465781f118b102de03180f5007604bc59b812b07ca0f845cb8b9d030602da09bc2a9036e04dc5c78bbd18b105060a0861f03c504de15481b7177a2e0402980d10bfe068c031820d010e2c3c07a8cd3007617d42fb8c8b18ba07840f181ef022a054c09b80ab0d5203845cd835706aa2e7c2ec8b9c855306dc06885ff0346021c1548261189e2c6c0978a6d16910aa613082a9177d29b653681268553014c0b58c331636054c1544bbf84c22e9c5dec0d1041a07c45df4ae195c207c41548b1295c303440d1820d177e07845898641190e334a0dbc5ff0346021c63d81b715be07d4065809e836f2ef406c80cb145e2bdc1798af303460834615807d15c2078402381b6977b068c0438bbd145e330e0fa809e996b08fc5324bbd81c62ef40268c28977b068c5de4c7b98f618541308a809967030c1a783770c1e060c54d4caf8346021c04f45e9896a09ac2f48c70995712d41a986e8995309ac15a4ca18b6e176a64ac3a10afd2ef60438bbd013e07d45704c4f989e07bc04f4c7b8c2a297a1cbc3970afd18fe106863f03c12f0e057843d02e52e861aa8357167d2e1629685d2967f2a6c2ec8a9c94db040c12146398a6e3062301c17b0c0618a40c545ff98f62e142ff8a6d0c722eea1bfc19106fe088258acc8700e92b8e0bd815515c518e65d08b15193a2cfc5e181f1199d17e607b813102f608342fa8639028605040ec85f89787083406a8131199e2efe0d0803d03c232d40374ba182f605540998ae3807618222ffcc7b170a05ec30a8ae302ae08345c280d515c607d40218ba1009a021c6508c9d1852194c59f80e700c22f0c1778bbf0bfe0d4c3544c938f8632543dd40438086068404dc09b19260782650cae303ea05c43fa8c950fc52ef604381f10342027a2ffc0cb0bfe191c04d821f008a15b45de427984f209dc2cd4c7b84c22eea317c5b708a6176a309c61300dd06de320862f036d2ef65de82f3178531d60258c2898db1b8c353846498b308fc5c04c578cea1b8a602c289078d2fce1e782cc82d701440b58c328dd70364662409f841a1872041c083013d1ba60318c568dcf018c63a4631819218c22f2c0890bc91b961078cae8bbf01942ef46e182fa31b236fc35519411b6e0be8cc88db3039462c46d380da330a365c17d19551b1e1a98cb28d83084c63d407380be01ca037c05f00dd01c602f807080eb017c03a44ff8b8613fa27dc5c309f513f62e184fc89f3170c27c44f78b8613da201c5c5080512762cf849c828302140a041c780c6071a0f0c08703c1050e0428142828b02140a242b580ca0ad204dc08301350c1604483048567019415942b980ca0ae215bc065056d073603181cc8393018c0e441cb80c6072a092c0610249048e030812282430184090430381120c0a183c089060d0276041809c8143020c05046bd870a2fca1e5c5a107950f362d083cc879316841e441e3810e078a184c0890611094e2e38252880f171420344058b8a101235dc5c51809095e2e3825684ab171c12a43c78b420f1a35cc6d30d8d1a3e369868e8ca31b4c32846b58dc21b7a2f1c6cb0bc518be365862e8d531b6465445dd8db21772330c6d90d691976330865c8c47198431146a78d521a9a34cc6a90d311a2635486888ceb1aa433a46b38d821aca339c6c10ce51abe37586ae8cbf197c35e46a18cbe1a8233fc65f0cfd1a7e34f86ba8d5b1a7c356469d8d721a72314c6b90c51178636d85e08ccb1b6c332462d8db6)) (q (ReplayFast.packedGroup 6 0x320c0ff822d015e04762998c18822b046c07e824080fb019c36c407780ee01f45e740f980d2323203ec07700fa2f1a06dc03902ae182205bc1c900260ad2050c3730551027e10784b30ad2152204dc4850a1d01f603b8b7702d6068c107807d03ea078432280cb010e018c03b80b702f6055c100860f013600dc0228a8117b60bcc5f2835317be0bac329407d80ee2ddc03b8aed016e05ac03b8615150201f40998131163632745a4407d82f601f404f80d5169203e406d80e117ca028403a82db02520f945ef40db977a2e9c028820f00c6036c5f28115026e2e0405740db81f2021c3758c9f17cd031e644818c813f027c070861f17c9028606a8087041e018c1bf409f9436286408e807d00a205ec06a809f031e07bc05580af02a60cec2fc8ca317b5027e50d8a19023a05ec06a8087041e018c5f28a1703de02ac0a985f90dd601bc03a8be7007e0b4416d8bdb17be09cc1ee8373058d01f66298b1a80ef036c03b8bb916e62f14574821304c22e2c0ab80c900862e9404f8a7b199a05bc03e409f95d22ee41098b731716055c0648043174a08fc5748bb904262dcc5c581570192010c5d2804d010a018c58c80411852194c07382f505de2f5c5e88bd3064e0d4c318404383f2010a04dc039018e026a03ec15b01ea00e4063861280ef036c0b581b700ee2dc456a81a303ea021c06a809e80ef01dc03e8ae7014205060998131162e32745a140a18072055c0bd860880fb083c0d1807d0072080203ecc53156632745628131177a181a03bc0d5041e018c03e8ae714ea02840a08b43024e006c03b4141825a2c5c0258076814301f45738157030e2b9c3d98171192607ec5d1407d82f6021406a820f00c6068c03e82ab006e000c0a08203055e07d40ab80410141050615580d5041e04b40a08a2f147a07d40ab8043196905060968003006e068c0bd808501aa083c03182af03ea055c050c04503c205043218c810c8a171c1278c6b193618140a180a1084603540fa81a3041e078432286050142010c31f837b0a3e0ca433986c9141a08fc50a42af834605ec04280d5041e30a432980e705de2bdc6558af48557068c0bd808501aa083c0318201145e0aac56281270256006c07883e107ca2be457a835f0cd2178c1358af305ea194a155c20f034608040968ab3009603dc04280630ca60bd41778af30bd22bd2101ca2f149a010464e8a3c80fb0aac11f820300fa1eea100c0d502ae0802155c1870c7a3052100c1f5013506de54d80b704c22e1a0b5cb6d0bfe2eda06dc61501b62ee45b98bc514f609845c5816f02d606dc5eb41f386ce0b1a0dbc0e102de033c0bd80850426018c04581f300de17d4354834f036e2d140fbc069018506de04280f7036d07ce07082130346018c01b803f17a20cec05781ef03c21b043208c81095e321c64d8c1f00ea0aac5e941b78426068c031806f0bea31bc63486a90bba048c1578c7082df04cc0988b19193a2d120b5c0cf02f605ac5a28c9d15c62c620b5c0f7010a05ac01e803b199a2e920b5c2130346018c03785f518de31a435485dd024631c41a7835304d20f3c0b54015986200520b5c4af1995036e30a80db176e2dc453a820f010a03440b78b17193a2d0c0c080f702d62e1c5d1813100c6067c653803d0dc217d42fb85e1069e31bc6348269024607241e782b1095e0b3c5e5416f96e203d401d8261170e05540998cd8826f08042e9411581c205bc19e80ac81b704dc07085450c2a2a7406d811482c7192436e40db826e2a7406a854501b6058c0db8131193a07cc0f88ae083e7068c10681e10d8218fc32084af096a137c6438b5500e6307c01f8b4e836f3274028817b01c22ef40c781ef015602bc0a9833b15c22ef40bd80d50346018c106808701ee05042e381b7007e01bc2fa85f918de31a435485dd0d9631c41a7826904d60f3c25782cf143906de11f8baa831f035407081a300c6083404381e10d8218fc3208c81095e15946438617193601bc03a834f000600fc16882ab075a0cec5a78be917e61b2a0b1c17b01aa03840d1820d010e022c0b1813302622bfc034812b07c20f945948b2106be1ba425c8c8d1655058e0db8053030e038430e81ef015602bc19e8172826f04dc06e85450c2a2c541be8a11142629545bf8b0f018a068c106813319a617d42fd8c69191618a40e38c7103c2078c2d681f303ee08bc12a86570c92194436e824908c6058c0be818e86fb04dc06e8b150a8a0df406d437f8bea17ec2fe86a90c5219341bf437d82f603140d18063162632741be8b13177a2c9c0bd80c500c6083404386eb047e2ecc2ec862b17692c9e5de823f17612c4e0bd80c500c608340438b130c3e04cc0988aff02560f941e78b2106a60b6c312c6a90c2217d433786248c3f031410682e50ada01d430f85fc962b02dc5b24a1782f603540d18063041a021c0f086c1142e190464084af16b6321c30b8c9b01ee01d4365834f05560b441e782cd17e12c4e6298b26826f151430a8a9d026e045652a8115161f2c1c64e8b3102622ef466a411583460834099803b19a62ef42fa85f716d631a46458c5d00a6071c63881e103c616b40f781f3045e02ac12a81530cae045432880f3049104de54e854501b604dc00d805100a6049c0db813302622bfa1bec13116b60df4570c23f16790df6106808703e2) (q (ReplayFast.packedGroup 6 0x2c040978a50960707bc05c822d0ba614a43a746f38116023c0468acb165e1bcc5b381fb04be2dba379c08f011a2d7411f8ad7160604b43794acd811602340fc81f115992c3e0ed81628f3b0244045839b06911cd612587570e72174c579879d0e262b5c0ed874f03de02e40488019011e00ac02485290a5a07141168b0f0e691e7612587570e722bcc58b8ae10e3a1e740ed8ad6962f092c3ab87390ba607bc05c80910032023c01580490a5214b40e2822d15c21cfc3c24ae181220234227841695af023c5708ad702ae056c5844ad795c2022c0478aa902aa2b5a39fc73f0e262c3e045808f011a04e404c8a0f159a07c45654a9b95361c9239cc08b011a1ce43a1c43b032e05d239cc2590b8e022c0468b0f160e10f40bb810d0ba6144c39c87430bff109c2ff4b0f84b2171c045808d0a4e2c3c58a8b1704c205c23d8c0910032023c01587b0962f171c08685ff8b3a1b8c2f386890bfd2c562ce876b162732445fd4b0f885a10a43c84b0784b2171c2ce87690f0e2fec36887890bce109c3c147898122023c28d85250f112bfe17f84f695f30bfc2014af787920edc3b64af58b5e3122579c0290032046a574c3b707912b2623d81db05fe13f2507c08b011e02345648b6703ea2da20b1c5c7011e023412b8a0f02c52b9e29a820695c7146c0ed825709f21acc32c4ae18116023c0468acb16ba057c5814adf8d6613e21bdc35906f52b560e08208953b171c12c8a5e8f131e2c0248788953704e43ce4a758122023453a42a98122023c15447b18092143c0e287678b2e091236bc6d70f6214843b246d78a2a146c3b345f38b8e297a124c5a9049231342f986d68ee30244047851b0a4a1dc43b94a99812202341dd84188ee301243b84a818052049a303c6070bcd29ee32083c694eb0eec22c841a85172284447828b10fd297e28d81db0dba192412941af835e06c42cd4a55810e083430740f781ee2842526c08906b61aa251ec0e9018507f60fe8a2f834e079a4d3c4e709c6269a50ec4dd09c213644d0449d88f6127250dc32306422aba0a5c14b05652866288852d0629285e1ba85da897b03ac06e8ab485d70d4c16d82eb056d09fe1ee827f0bb612f4164404389ea010a50ac6a70dc5284e08381509423018463b4a0d844a14ec053820683c308340d081f103c11ece2b582208dd70404094465186da1942352c5cd0d491b661da83c88cf30eec20a466781f6052232bc5290ba5194613d82c8854b14c42bf429b8536007c152464581c202ba321c5970955190634486e28c7f070412244fb8a361b7435784fa8c7b1b2435984fc84ef165425384a500b609dc14e46318c260f22315c6850cad187e24285088c3b10d418884128c2b1a8c23246138d121b5462646098d2a181e34283c88c0b199433c45ff8da20f242c28c4c86570e1428f832a8bf312242438034869b0f241e3810d050e05e41a6818706f211a22f8c4330ba515162108544832b065406145ed844e15fa2f4c6d11899178e23d84fc8a8b0edc203446380c619b463e8c5b0cd2002c0e44457887a17c4061808b02e9103e21a841886ff09cc17482c686fb0154056437b84e20b7417bc2b505d7199c039409b86e60f9c04d840f032a1172101c0eb0bd9078e01f80d105c601ca0c5c48b0a1105be21d81788297199c0384141886610e40a7801b015903d6080812681b7115c1dd8412819b04040a4409b881e052a03ec107029101de1dd8433089a104a024c52b0135010e0f881a10c7d00de03b80370086012453a80db02822e1a024c263170e03941758b17185204b400d81271685010e03b804303c605bc021807700fa080c12f82f7018a01ec02480f480fb010c03b818b030e035c066807d1531062e021807702de297c03e80cc808705bc0218037031601da13cc4710ba5062e13c8c9d031604c412f8b48855f12f4261859a84f3097c58d8133171d010e03b816f0086080a0b5c2f700fd010e03b816b05d6084c13c8c3916ca2c1c5b5807d15aa057c02142799872084c12f86150c7a2bb40218ba6840309fc13e859a83ff317c0e440db84ca2f1a01bc03701b601dc0f1c0cf04c6062e12f8b8e827709e414e413786ce0b2206dc03700ee036c12f826301e9033606680c901ae2bda066cadf019a2e6a07acaed01922e3a06dc07d0405028617682c680a31ae434a8402806f01dc01b825f178d00e62ac85da806f05ac03b8201055e00dc0c1817b0426068c043806300a2098c0ff8adf173a00e403785f518d2322c63881e3095e04ec2ee85d904d22e7c25c80a1172d014601b826301be022c0c1817b016a084c0ff8b9d00d207dc6168cbf06e62e7c5cd8b9709720b6c2ef8c70806f00dc131825f15da036c5c7403784c6084c01b85f50346322c0f081ef0bf618a412f8b8f00a203d458d405181be01440558153031500de65380df00de00dc12f8137174d0cf6296850e81eb03d401d81550c2508060b5807704020aba179c55f0bb50bae0728c74855f097c5bb42018402039410142018402080e12f8a808403080c1008127003630a2100c26304be0abc0338201003230a2100c1ff04010ac624284a4855f055c5c742ab8a520aa62a9850c8407185412f8aec8403084c0438063171e318c06141ff82f6060459b41b7867a174a0c7c5750ba505be131807682d701dc12f8bba826f) (ReplayFast.packedGroup 6 0x1d320ecc5b10ead05a62da80150e721d4c00a873f049217043ab416783fe01ca00ac0150e5d058e2ce842b0e3102fe21781110db100b625385970481005600a802d0ead025e08683c8812b146456440818ac6176a01bc037158e0c84561403786460c945a8402d849200862d885c080330e14636401584922a0420780210692006438b876f002a1c2c3b640158ed610bc3b886ef04b216742e3808b0102023c0468139076e173c36e86230d221abc2a28405005a1da404c82fd15962aec0b4816703b2044c08780150db500b61ad81390ed610bc3b886ef04b2022c040808f011a00b421c877906961dcc0ed830115962cbc0b18095012e06142c58233046213e42f08543193500b621c879c8033103c0108249069202fc2778019005a1e4401b8425080100de0ed851b045e09642868162805b096428d8ad68033103c0108249069202fc27780370f4a00645c2878680331e44048808f0f4a01243d0808b005a006418f80990dfd00de207802104920d2405f84ef0116023401b879506961e0c04c8acf0a1b04e4200cae10f1d00de207802104920d2405f84ef04b2171c045808d085e00dc200878b01322b3c5708a9a880316a42ce879d0dae1c6201bc40f004209241a480bf09de10bc1a580370a2610bc20040378122023c046850d0a1e165420c8553006d0d2e048808f0092022c0168019069513be38f84ef0e350d2e296834a89df1cb42108ae10e3910062d4825915a90aa629482a8817f103c05f822f0b3a107454e40bf881e008412483490e4210e4219841d0ba208bc2d482590b3a171c05f803708021e2c54d84ee880309240488019011e00ac024850f0b2e071412040bf8122023c05f871b0e3a1c941db850f08ee1b0a01bc22f04b2171c045808d006e1e2c54d8758806f16a42ce80910116023c015808d0092143c23b848b03a200dc394852701321b0c56784010f3e138c3cd47298f121e0c36183b70f091c8620e85d1045e16a412c859d0b8e0244047871f0f221c8421a8799076e04e439487a50092143c3d084770a4a1b0a394c22f04b2146c587472184921c7c3c380990f220244045802d0032023c0468ae5159e076c39a80490f421bfe151828f15d50d2638987910ede08bc2d4859d0b8e024404783490ba2107421e84370f0e1e641db86ff0f4a076c17f8bc68dff024404780490a1e1e8423b828f0b1b163434483c686931c4c3b785a9011602340bb810d06911bde216871886931e442dd83f5153216f43cc41718a62174a010c40f0dee008205fc091011e146c292872500921c82010c2490e521674048808d0eb6008420e8427083e1bfc3c78bfb1532105c20c86cd0f1a11041d9868b187d0086010818704b216742e3809101161d0c353846906f22ff436786b50a26149c3c4843d0691008622f82590b8e02fc010808b011a05c422b810d160e149c2ff8b148eb70924394871b084e1cb611782590b3a171c048808f153a1c94024875b0e411ca612c859d0b8e1dc438b876b084e1b8c34486a7084e022c0468729030e05d40b884370e591ca62138091011611a423384410eba10f421b87690eda0edc39483c68ebb109c048808b011a05dc20b872d821a2bda37bc6f70ed6103c37b859d085609642e3872d0eb71494589472d8b5210ac12c859d0b8e1cb438c475981322b3a396c091011e144c290851b0eb201243ca46f78856103c12c859d0b8e1cb437b85a9189a1b3c35a85130a42146c29287598f5a0aa43d546f78ee217fc08886f68e9f122c2ad85108e5b10ac12c859d0b8e1d3c35a86cf17fa1cb23a7c091011e012428d874e8e8709642ce85c70daa1b8c5fe8770881f092420787588e2b197409c8254881f1d743a18715085e096c11785a90b8e103a278cb0b160a055c55644ef8122022c0168019011a2b3c5bb832506462dd45bc83a10539103e2ce8091011e313436786b50a261d8c3ad840f0d8a11dc287876509de13c45e3440f812202341d983b7081e1d7a3a1c5a90e261d843a183b7141e10dc3af4743884e0244045808d189a1b3c36a86830d4e1ec41e483c7030e04342348177087a1d6c394c32706422bb2124c24b0eae09243a1872895af10bc2d48ad58b8e2b362ce8718941f024404683b3076e10643af479d8a661e721a5c34b06920e5415047638122023c3b147b1811602340ba8171086e0434574875e8ec7148c28c876300921d923cbc59d16251d0e3a1873f8e7e1d1e045808f0a722b523a1c7390ea51cfe27187468e73022c047822715cd0926124872e8e27022c04687428e1710cc570424984961d5c39c82490e260984385424984be0922379c5cf0c4605a2124c1db0492092c3ab802b03de024400c808f0e7e2b343798a0e8e7f1ce40ed85d10e6a07bc57987b08e6b107412c85c70b3a1dcc54d85a9086a1e2c29387198bd2179a124c26104911bce0e280490e9d0926540824b0eae1ce439a86f304921c4c385caf315ad09260f780b903b60944124870b0cae08b438c470b83de076c12882490e151c663cb873f170a1c6409c87848f2f0244047808d0832105c2ca85d90a211c2e048808d153610642cc8af3048909260488019011e00ac0e280490e161dcc54d8a990492047c3cb46f383de02e40488019011e00ac04686f303b62c0c5668a0f038a08fc0248c290e161c943d28189165a)))) (q (q (ReplayFast.packedGroup 6 0x17606080bb00da019c02e8025075a0c7c29d852d066a07ac5488a7306b6084c04181f5045a29e219fc0c101760cfc39f83ac8ebb17ac3b780670eba0b5451c475d8f0e1dbc2f580c708820b440348067047e12d416a8a4907a61e2c1fb878509521d743c6c06d00d616e4268478b87e21cea38dc023002e11c421d811b0e351d6616c87588e37019c38d8a3e8f1301a403382d514911e1e3b785eb00da01ac0338a6b05aa29a23b7c2e30edd1e0e23986d68edf0b742f5806d0ede1de61728bea8edf01b42f582dd163a01a45a682d10ede1b5c37a813102da2e423b7c06d0bd60b740348b4d08e62e4409886f48e0f138427484e70e121c343838531060105b60b685d28bd717ac3b2c2d1004e005c14e45eb85a21d942f5876f05a20b740338783147d17ae16c876e871717ac1c5476f80da019c3bc876f16460b9451d476f85a2009c00b876e8f0b01b403485950b1e0fb23bcc2d10f0a11c43bc478585a2030405d83ab0f070cdc3bcc3390ba505b605d816d03351dd6068820f0d5228442fa800300dd1dc60d186e88e53084c6384339818202ec19c872907591db621c829c8e7f005c32287218a6a174a063c72f0e420b440368067004e005c063873f08da2a5416a876f15191cfe39080c70e7e0b440338027002e0b6416a876f15151d963b9875a8e7f031c39082d100da019c013801715260b7c3b78a8688d7108457440c785c61cbc3b287210eda11b4168806d004e005c063876f0e322f72063c7210e5e1d943b6846d08de1dc4235873f019e0b4403680690046005c08d823f02a6174c3b9877505b62d340638ba88eeb033c0348b51175a031e0be80c68ee7009c00b82a10a6e0a723b8c2d100da009c00b876f17220b6c5c9476d85a2009c00b876d0ee20b6c3b78bef08e62e523b8c06d004e005c5f6876f85420a7429b875a8edb1cfc03680690046005c06782dd17c62d640be811b047e054c0638bae8ed7009c00b82a119320a72063c0c7194d1cfe16880270046005c39f82a1053a18e408d473f80da01a43b582db17da2d34237873e8ed71dac5f78b5108de04c45c9476b88da11cc5a9813117291d8e16a8a7c8e4301b4033872114761d8c1728b228ed31a0c1e647638e421d940368b2505a2030405d846d0e2e1e9c1d784e10d0a1e8a390c2dd0e2e019c52080670e421d8a1fcc71707f11c862368721147d1d763ae87ae8ecb117c397476385a20fea269c53f00da01ac25884d28ec30b54547475f8906129a3a4c4b50e911d7627084e70f511d6e01180171832046a3acc2d51515134e3a484cf89a6163c267475782fa2a7a3a9c2e305ba2f623a6c2d717b91d0e3a18b6302b62b723a1c15f02aa2b4a39fc13117211cd60368069166a04bc586431186221422397c2d10e5b1c5c1fd4729804e005c2998531053d1a162da86848e4f0304013872681ef060407b41578e5228cc50f815714611ca63948a2302b62942394c15f02aa2882393c5330a520c5a392c71914fd1c8e036806705b229fa390c06d00ce0b6451d42f78026001417b471f80da01a403382d914951c7629884a48e3701b438d82db05c22c7238dc06d00ce28ec1698a388df301a403386f88e330b6c1708bd88e2f092c01047158a72174a37cc6190df228dc03480670dff04b452346f980d218640338a588c331864098813315f91866585812f166507360e6861902491bbe60c87228db704bc5a546d7818202ec1d7853307551b0628b86c28d0b01b4035855509a519ae2e482a08cb30cdc2e946438e12172438345e1886e174a2efc7090df20ab438045cf8a7207042e5c64304811726036806b0b0f120c26840078bf619ac16d82b3000e01c22c1c20f0dd116062ef81c88a1b085c0e444ff86ea0b22277cc41039d05161ff8144861b01840c2860e85070a0c2cd40db886a0c3406d421b811213d40d186e903921b0431d821b0cbe15220ebc5a9122e075c12d850d0dae114c31785a50b5213bc4a687750ac213fa277c5a9125616a436b81d7126a17342e585a50b0a160c27786b10d0a0fbc60289228a1b1c4c39344ef8c5e14fc2868aff0b91075e36b862f0b4a16a42e481d709de1b5c317853f08a616942d4859d129a1de43ba893f0ac2178449584ff8872030c1cec199073a11d20bac17502de03ec0a841d789de1b5c317853f08a616a42c385810b0616742198a990cf201dc09a82fb06e2095432c865d0d66173c36d8a5f09fe14640eb877511ba24ac50680c28db71b5c31785a50b5217264a6855b12a113be36b84530b4a169c2d485870b0a160c2e4841d0db619e409a82550cb21acc27746db927e108449a46d78b4e16a449c4623832a0d222f0c5810b060bfc28c86c90d6613da2a1c6b30d2d13be49c862f08a614fc286894d0ef21dd42b0855b01862544277819909ee0bfc400892b073a0d22277c91709de1c5434d450d8c5e14fc4a6893f0ab601dc4a882fb09ed13be29f894d0ef21dd448b85610ab6030c09c895115c613e460488dd03ae2834495440f884a17141178139188910062aa834b8b6a176a025c04b0ca50d2621d8474865f0eec209865107d90c0624184a485fb1b24339832e846710a462b86bc8463150423e84f683ff0a5414c803483b301540584169802a1ce4124816903b217043a981ff0ead076600a87390ea605a40ec81ff89ba) (ReplayFast.packedGroup 6 0x19d628d851911e90cb604c86e30cea0cb237ec6fd0e02206c21488268e0310ac21889b28dfb10b4213842f10391bee02980ac8de30d9418b45e98a3217a2320c64107991bbe2dc84ca8dbf09ec1b683168db716dc2cd465b89c2231a12bc65b04ad185634986148daf039c03d46ab8d66178a1ccc3990185178e28b85e2869b10f436786d50d061a9c1a6466b8d121aaa32cc5b509a9190e14b83008bd311f42f4463d877e166a313c3b70a8a311c1e3461f822216f230bc6130799180e35c86b109f91806113857a8bd7162c12b45e98b8618f22efc51513fd17262d385e88b7f06a40f645a3940a14744fe4175887605d213fc3e304fd001e06980068b070964571458181b21eca175c0d305d5059612d8164828b060c0a2457389b2269a1cbc533072d15c606b86de893b145c24e42318a2a08c2286c4270db11396295861e89bf12e417b44d386e60f741bf448f870a11921a4c197069111b635f84a888bf121429584a687f3286428542f785ee16021f9c68307910cfe19f83f30a3e14744e243f3867e27ec29189ce867f145428c8517138d0b5627282d48677139426f84e913f10ce644684dd110d0b5e44282d589d22332146c28f051a21f210dc4d709ca138c4d441b7934628744ce4165884a05920b6c48f0069050613981f2818f06a40f54047808e0b7c24d8292810710ec390404589721432013c0270e5d00ee21e8178804f00ec16e8045004e00ec13c82d106721e22022c06900ce009c041871f149d009e04180450076009c0b6812d05a2019c3ac80c7028105b6168872d004e00ec033816d0e1e0fc43ac870108da0f4c16a8a8c82db009c38340c98a6e302a020c421076e0f1a013c0c9008200ec022821b02da04bc1688027002e0a8414e8773036e120c2e4878d0b7e0fda0dbc06b00ce06dc25a8a6f018e295a0dbc79302221bba0b6c71705a20a1c01380170e1e0a841fb83fb0dfa0b5c0b681b684370b4410d845f0e59086e022812d008200ec1688027002e1c1410d85bf07e219ac2ef421b808a04b438282d1004e005c38782a104360b5e2d185a50b921c2210dc2d1008a04b438783f70dfa009c00b82a102da0a1c0dbcc4d0d9e1a0c03680690b6e114c2e483ed065e0ecc3818421078d06360cf858282a72854234414185aa296a079c65f0a99030635b854c813b19842a64041808a043402086f900ce00ec1688069013a291c16b82db168e030436d409d808a0104097821b00ce0104022812f05a2043437c809d0183030405d814081930b6401d404180ce020c020809d8e462a0a020c03b00ce010404187628083019c041806b14ce00ec16880c1017601041d786850e9101063b2831f008a019c04182d1019228ac0208069148e03cc2398a5902a605f404e83cf0c02185c091415380ce01a40418a4700761c041e9846d1509032619c80c101760cec1d5816d0ba5020e16e803b80da020c0648753010601b4064803b05a2030405d82e517c2050619c84730cb20eaa064c2610075031e06080bb0f0611cc0cd8c19075501761718778807701b401d8b8d00ba097c5c4405d808a01b401d8083004601740a980c702921d0a063c045010600ec036805d02a602ec00b80ad05ca0b8c5cc833b172101760368069166a03cc086873500d6336c5c1403b8076031c0a08083008a04cc168806d00d601a402e8bc116ae2f540648cd28283017401d806d04be2f82064c17d01e604cc06785f50bf631bc31486cb031a0f3c22f83f8818f00ec022806d0046054c0aa805d02922df202ec2e5010500ee04180450266033c01d82d1018202ec036802300ba0eac36b831f018e174c21e8435066e053c3a182e300da2bc45bd86030139031e06080bb05a21b5c0db83aa80bb031c168847100b9031e0418045026604340b786f102a6008c03680450106031c3a1814f0866057c16885d306720b8c57840c782a602ec00b80ad08720b4402e408380da019c02282d100d229fc52580f3018e098452e812d02fa048c30b86270e5e05045498471067e0324041433f88e2117c033806d00d2292c0be812d031a057c041414188be019c0368069149605f4079812d0246185c31380bb002e035c0c6815302be05545168a53015a02ac0a08c26813b057c064809c82db009c00b876c818f019c036804500d2292c53f80c7025a098452e40c782da031c16883f308721dac19f416d818e019c0368069149601142398a5d025a019c0368a7f02da1c3c2df83f307361c3426f84e50c850fce37e82d100da019c01380170df60a741448a8682db138427487090d0a1c32063c2d1079e0fca022c2d1018202ec0368067018e17ac3b780450ae20eac36b816d0eb628ea0b6c2d10dae030405d83af00d601a4033835f05aa28e45348a4902da06141e98a5b0aea29dc2b984d30ec115d625a820f01aa118c15c800d0026160a10dc06d00ce086a2b8c5eb0ede0cfe0368067066b1d6419f8a86808b1dbc2f5806d00ce011419a8a8714ba11cc19fc2df15250cd603382d514b611cc3ac40458ede17ac0368067008a086e3b18a7e808b1e1c3b785eb018e01b4033871b0eba2a1c036806705a20b7c5498045010728b402ec33f0ba50116033806d05be2a4c0bf82d1019201142e9806d00ce009402e85750a5214d42b8872714f207ac54b8a91041e29cc1b184b30435)) (q (ReplayFast.packedGroup 6 0x60c1f08ab694bf03d45504a5d8bb22ae2507c1690ace15a455a86d3155511be23783ec92db170c4b645f380ae046a278c259045e17ca1f4ca0f09e10f9e1f183db0b3507e61f383e91881033e0678c8483eb07d40fc81f1158107d655e81f5167525b62e285c712d90a8e02d82a293730c844dc4a5b842e32da304c3b70c12100a52cc42708561fb252bc04f00f5294e072807e936b10bc21889b48e7f146439f45a78b4e1bda3c5c4290f1527062ca8591138129461db8a4f82220f22524c5bb07f528a60fc81f51621022e045808f15cd017616e805c944f09e42bf4a25944e292451281f1145129260fa81f914c5126e552849b155d28b663e82b4944f289c53081fb14e125ae2da848b145920ee1dd841a905f14dc25248298b86146421886b4900f20bc213883a900b10ac213882881bf037c21284211009037e403842f12d502b606f80ac948f170c28a8acc948b11646504a418ba215da51fc739002928ee2fa806e8073116c01c4a39874a15fa26ac4d507b213ba066c41b019a0fb251bc6bf039e06ac1204a3587ba30ba519c1af03d50f5615383d4946313bc26a4a2d8ab6132a515c53903821d7a511c539094d28761bb836f031527e62da855b0999268e068856d13f119164d18ca680a7014c32243d5987a0ed41ea4a1587722be2507ca1d141e2852510c537095915462a8818a943b057c50a4a19896a275226fc36109bd056e2d0842f0d69055650c815b02aa2b6a50ccad102be2d8250acad902aa2b3a507c15b16bd135e46388cd11b2135c46948c7941e232c26e88c6941f136427188d0940700f403849fb835e079a4d1cca50439095611782548f5b268c3d68a3493f30834110416b81ce05aa4f6c1a9039d275e1b6827b059d275623182b513a3003400986e8929b14ac4a649cf8a6a08124e2c433089e10524e1c42f159927062aa84ca93730d441c4448d891a0b0c26849b381ea0fb24d8c36f06291e8622c87a08a8b167c2a241538b8e062412d81529133147c44c49a98a2a146444d460b80be182a023c321008d269e1ac8271056506c60f481e7036214224d1c13302622bea4a6c4850a1524fe2a985789273154c285493381a201ca495c5fb00e108ce28f8232891f10a424749178272325a486c5b700da01a41dd845907d9241629a82270af11e6e1bc82f88b0308442c04147886e051a38dc5170f351c26384871a8c3310cc30c479f886e1e7a1a3c06118e50d161a385d10689052e170803f00e1004631b85fb00de00140e440078262001c16d8c310d960044001814a81ef021407b48f7844a030a40ec4331039237602c8c3b0235224e24682c6906314c43c7482780b20a72412c199018518862ac80c282cb10941db8111079218840b2481d889e11d2104c1ed0411206e02786528f6312b4253848705391c1e21087068f5b04cc0968a4482df065c0b746ff83861eb230cc44d0cf1185630c8a590dfe28da20fc41f0c2918f62dc863c82ef02443d84147822e051c0bb44fb8b8e076c27d479f828e1e7a3d9c1a703d51ec613a80348417089c105428185020c523d7c3d301ed1eb660e87a3022e090a3d5c2730f451ea6082859a8f4f129c2cb8487091209143d2c11700691e8e11a823700691e861dd87a08e63009c398477580c61dd2194c519065103fe0e0820a81fb03f407f859a8f4310dc20940a3832a030c05181748f3f0f0c20a46f78b3a1bda3cec3c1062d1e6e23d84f68f33136c501476f89ce138c445468d88a6100224ec49d00810e663b786dc812f10841da85af023e0e641eb81350d1a05cc34180968f2b10ec2e947938b5e330239fc5c308461cfa3c8c5b90b3605b6246816c8f1f15542008579197e15da3c6c69101b919ae26c88c0880b0e942be43998b5e047c1cc8404893b19ac24e478b870a054a393c7270a2a146c28b89068d1f109c20f89808a8b1b2423d8ade87331a3c1eb428386e20a0c18e438f871e0e622a1c5450a8613da380c10d079919d633a87008f1310b444947878a3621223c2c53f088216c23c1c71711ad1de61de86da8ee70dbc18c476f8d2210123b6c1190386091214cc29909511dae21689c08ecb0dbc18b446586f21104232466389061bba2eec559072615da149c5dd0cc60a4a3b1c48309511bbe15f86ee8ec314c425647058e0a1d8235dc6bb078d0ca61db82ff05120e041e383290d7719cc34346138b52184c02043b18762313206ec3b70d7502be0b9817701ba02ba3b0c7610852107c4d847619366108c4ea475d9146138443f475b8b5216944994759884e10844f64753883e275a3a4c31906de0dc42d84179815e05e23a1c0bd04591cfe36e86911811006621480188c2b110c30a8bf48e5f1cbc28c851b0a2a23e239ac7350a32146c47d4735921e149c4e846438a6e190a383c5c50e0d1cbe39789cf0a4e2432397c51f0a4223da347c68f0d291c9e39385210a3a2412393c9fb0a4a2432391c12707d91c7e38f8423083e270a38fc9ed085226f2300c5350c011c6e38d841f084a209a38dc9d508562092313c4210c4d1c2621787088c4f0a3c313470f839e1352386c523051e1c0a384c421084e20c2383c3b70e051c16210842d084e26e20b1c51b02c51c0e2d08a7a8b6316c42ed40b180a602c2141c281050519d628b86748e031c04292852311ed1c0648285271389) (q (ReplayFast.packedGroup 6 0x3141358aa700c604045508085020a040c1098031005e175c2ec859b156e060c0a18ab306b629341ff860d0c22191c34e867108960f3c05c81ed15521dc425785630aca310c1108aaa817313b42458309017209c455841438a060e2207cc26b154e0c1413a8aa902022a8408280f915620dcc1b68375156e106c5598ab903060ffc27a826d117103e607c8ab504d62a9c18282751552068c1a7806302022a84042821301e2281c504829f15720ddc1b88ab71566060c1ff821704e2183433486110dd231ac63e8671096e12ec0a28143134e0c24181824f04a20f442798cba853f068c1a781011542084c00d8045097218ec3b8866f03060a7c55b827106de2aca07cc30504ea2aa41a780bd04d62a9c0808aa1042600a41b380f906d22ac455c8ab70972060c3b8430584d6040408280d306a22ad41b4836508362a840698ab506ca2acc1b48ab707fe0d9c55c84cf154e034c55a8367156212e445b427594c20d3c1358aa700c6040455080850426006c30786690c22316c63e867104ea2ae4182836d06ca2ac455a84b914f20a7e1a780bd056a1b1c14f430582022a840428213069e09ac55380630c2219c413a802f04da07b214fca1f05a201ea136cab315720d3c042821300c61844338866918fa183c34f84ed09ca09b41ff8ab706e60da45588ab5097209c42a482b507060c12136c34f0062006c184830704e209b418f8ab1155e0ba414f4275869e00bc1ba837706e22ac455b8ab307fe09c413a4389863a0c5c21a841486f7140c2ea859a86a3008c01480c501a6030c1b58ab4861b040c080836306c20d7455b8ab11566042c4eb41f382060404018802300520d3c1b1835706c20c5c55b8ab515620e3c08581f285d71304264859a84eb2a4c1844213842609ae01781ce842f0b6c5468a1e84272a9c1078aab0052085c01180c304262aa4017822503cd085e55382171572084c554802f0abe07b2134c5db0b1e142210ac69d089507c612f8aac81230d5c1b0835d156a2ac455980910da501c6172807083c32ac42588ab104d60d4c16882b518fa19ec2b38570839b02441b78a910f3506e61ba80d582d22a42023c20f01aa05f40cf81c90c6618dc62d86650d3a011c55b8355061a11843b8808915522acc2828c2f186e0f3c1fe8446808f0dd41ee8a3509a60b1c5598aaf04d2011a0d7c08703e2304a0d0c21101af2a4455540d381a6035c0d041ad842e0e220d5c1af03d9034606a80d103432a8c0058a1e81b30d841b1835706ba2ac455b8ab515660bb451a402b80da00960b480c2800f06a455481a5154a0f3c019802b004a085455c8007185a2adc1e98ab1098e02e61ba82ce800f085455c820d155602e4003407981d207da005c0e302d601fc6158ab505de2a9455880d900f10026004800b039902e604384c71562019406280bd0172068450f80e701c62a4455a8aa315560d4c2b6820d03e2304c0bf83e1156d06860d081b5098e2ac425780c5017a00f416e807306f617d42fb85fd1566322c0d5862d0c9a2aac10681f103c206e410f84ed093615b413a8ab506620c5a0d5c0ed156a06ac1a983571562131c55c41ab81d22a8c0768ab5018a00f4257808703562ac417583cf035a085455c84bf098a07e454f83d30b0107e609481030f5106b602f86e10d522a7c0bd86eb154106ae0748aa301da2ad406280bd007a017c04384c71572085417286e10d522a2454f817f152e12bc0da85f50bfa31a435681ab154e131c55c82e50ace13ac1bf849a8357068410981c8800f039450f80e9154603b455a8a9b154e001c0fc81d0800f039450f80ed156a03a45518a9b154e001c55881ab03a1001e0748aa301ca287c098817d010e017c0768ab5018a0b6c00383d314062adc2fa86a9042a29720d5c0e5143e03b455a80e915462a6c55381ab035a00cc05e83e7059d07e61a8835306aa2acc5588ab703f2275a54dc087042629a43704a998262049c54f4645841a07c43224a5f830a060c52f8a9e830f08641bc818705de03ba54bc3eb156d2a561768ab4952713b40f6400f801e0722548c06701ca030a547ca6909790f860be817b153e2a841f086ea951b0b4c557804f05a2194a543c129153d18160d281ab0489099600e8033035a06ac17783e7058e02f403d40d984d62a040b48a8704ca2aac06c856d151a0dc455989b90c0a011a546c0e31517019c0614a8981a601ca543cab9013a2a16555826584ca2ab21c6c0d90ada0e32540c2db05a6287c03cc079155d29fe0f8821e94f71afc5524771810e1dc2060c0e701820b4466340c18ad2085c1b084b9018212e41b08c7d0c6a0ad453cc013008929de06c821705b6137a539c0d502fe29aa538ca7115521ca431d865f0a9213b427a8ab3082230da538c37300ce32e40718aa302fa2a7c1f586ea833b06740d181ed155129be2b484b3041e151a535c5690966083c52d808700162aa454481c903de18ec0f4865f09da152252dc20f00c61ba4609819d034607bc0f38aa8871312cc0b38a5a813f02d455a809d156229ac13d836d0ad2308418e831f09da0e2404f869f0cf929ae55a809d156229ac550818103062a7c55b83eb025529ae2088ab7030a03d454f4a6986ae299e1aa8a63957216062ec8ab682cf00040058166813b160425882110ad60d4c04e864694c3049c080812b1542) (ReplayFast.packedGroup 6 0xc72011c0b9156e03040048ab100c62a7c1358aa701722adc011802900c205f4551800b0bb2287c55c8203156a29dc542406180c202840748ab880c309ac5538009156202e455b80eb04d62a9c0318a9f00c2084c01787710dd22aa40cf81e7154a07f40f78c55155503ae25c8a5c81d30024558826b154e12e429f80b9156e004c5508031010e02243a58aa915660dbc208831d0a0e1962060c0230052031406980c306d22ad205cc02f0172073c55340b981720112050c02f010e022455480a1156501e625c8078817303440318a9f030a002455883d3042602ce25a8078814314140f6407988c6274415c401380f2004c55c8063153e02140048ab10426008c01483510142030c54880e901da287c5518ab502620d4c3d785808143004c55c8063153e0604042800915620184109834f06e20ddc1b5861115662adc55a866f016501e60098ab900c62a7c0c0808500122ac403082131556034403c86110cde02841b8837706d62acc55b8ab5016709c41e982170565028655580d100c62a7c0c08213010a018403c86110d422ab40098ab90bb22adc0048ab100c62a7c1e9801315720604018844b08920ff41ff8ab3063a0c5428082611546174c2308333156901e60098ab900122ac4038c35f0b01004e00980d1008b07c4555401380122ac41b0826b154e12e40318a9f0302021403082130c1e184462d866f00e207c45558079008a287c00980050572047c628407180122ac41b08063153e0604109808504d62a9c25c86e68013018c54f8aad001205f4038400984d62a9c55680090137097c555400980c62a7c55680a1143e026c00484af042603c401880d101660dd41308aa3026200446188123079e0b1c1688167196d02ce068809b14d62ae2050c2ef0036194a04dc01b0136287c04fc2ef0ca5026e1a78063153e008c014809b02622a8c54780c28137026c05980b5069e00242578063153e084c078803100ea0b4416383cf024630c40088aa7098e027a04dc09b14d22ad204dc031069e03c405a8063153e17d46378123079e0282004c03100120b2454a803100120b3c04d80d3006200241648063153e06141aa80b905de287a05cc03100120b2416882cf079e018c54f821301e202e40918a111862000449540b980c62a7c03dc131155a01c61308aa28013018c54f821301e2006c01780bd069e0dcc1b6836706ea074455b8ab3156a2ae455381850112034c5568009142201c403d8261143e04c4551407185a20bbc0d68a1e80130d9c55a80d300c62a7c030834f06e62adc0c2821306da2acc04486a90bea002401883cf023e0b2c17482ef155e052c50f400980c62a7c030821301e200c4004834f06e60db41b38375156e2acc55a8ab9030a022406986110caa19fc1e7807105960b441748aaf0ace26e2038c00906e62adc0318a9f069e06141b38ab501a6084c1b68ab301120184307869f06ea2ae425785670a99002600d807100122ad405c86d7143d02e605c8aab00122ad40188071058e0efc1e782c900c62a7c07883dd156e06140928c31018204c455184bd08e60ebc1d5811d0335030606884af00c62a7c1098011154e0bac263810715722a841b180f68173002455a80290da500260188071058e002404dc3dd156d0026069803100e20b2425782c7077e0f3c0318a9f042603c40c283550caa02140048aa1154e041c1754071813630c42fd82ef143e0304553807115560ba40f18aae80e300bc05c807081830bbc50f809b186217ec30d8c5b05a2084c07580c1155602cc03840c185a2084c060807281d724cc060c005038d026e0318a9f018202d40c2817d03022adc5518aa1020e042404d8aa707ba03ac25e802a81d701c4555821300620b3c25782af03962ae431d856b01e503061688063153e084c0788031004600a40928121079e0bbc1678a1f095e04c41bf82ed15462abc55a8a3d007e034c5348aab018215b4553860b098e15f43bb40c182ce1b9a038c063153e084c07880230052030c3698a91018a03a455a8a1f154604c40be8121068e30c400085fb00e1026e01480230186018c54f802f030a05f40c08ab715462a8404d810705d6074205cc0911572131c0e8409f81b22ae203cc0d109720634552809d01822ad2031c101154200c4011802904d62a9c07c80c3018a02e455c8103156604145588063154603ac03c8aab0216060c55b83eb058e0b4404f410b8052008c07c80c300c62a8c25e80b9157201e4555856b06ae03141358aa702022a84042810b14b5018e0818ab301722ae41358063061a07cc0a1c48b13f1018e0808aa102f6042c05c8ab90052008c07c80c3018a09ac5538063010a084c0178142821702e455c826b09662a9a082c103156602e455c8029004603e406180c504d62a9c0318101154202140828213006212e41b0810b154605ec3078a650d3e0e24276854e820702e455c8029004603e406180c504d62a9c031810115420214109802f06ba040c55884b902162a8c0bd81438c1e1dc434f8aa91526153a085c0c5001612f454084df143d040e05c8ab906ba03e41358aa7020a040c109803102160b3c25785b50b36122c507854d0d6e18d40ce81c8821702e455c835d0052008c07c80c3018a09ac553806302022a84042810304260f3c0858ab703060ffc10a860c817300a401180f90186))))) (q (q (q (ReplayFast.packedGroup 6 0x1140098aa7041e001c50f80d100c22aa40278aaf007e0b84032860a809f0184554802500162ac4036804500262a9c1078007143e034402f8273009e19a4032c08915660db465c404f80c22aa40058ab100da32e40278027156a00940058ab1008a004c55380d106ea0db455c8ab30ad6022403282cb095e296a032c04500262a9c10780d1000e287c02f802500162ac41b68ab30112184432f8027156a0dd455c856b182607bc0308aa90a9613b41ed83e3146501860138ab5004a002c558804500262a9c1078007143e034402f80870ee2295433484af0d3e321c0238aaf04e6013c32884ff15662ae427a856b0a95013e0038a1f004e2ad46438047155e002c1748ab0808f00fc1708a88808705f4551402780162ac41b3802a804b002c558806d004a2adc1aa835b156a31e4559402581b22972005c009001602d401380610049002e0038a1f008a03440098aa7041e12d40054025804e01a40218359004a2aca021c04500262a9c10780d1016500960128c791569009e0228013154e083c0038a1f01a2010c2578027157201c40054027808612bc0038a1f008a004c5538a9f004a2ad410780d109be0d8403c80270ee20f4c5548ab706d232e2021ca9f008a004c553820f000e287c068805f00862ae425c836100f21d2c37486e70d52001408f8a3a808701140098aa7000e287c25a874b0dca1602012c2a7008a004c553820f000e287c0688a7701420b6c1a98ab9004a2aa404780c300d22a7c02186ed00be1aa4334860b0c4a17d431a800500ea047c0e3402580262a9c0038a1f008a29dc55c82a7014200940218a9f03ee023455081830b01010e0c28580804b004c55381a3010e0d4c0038a1f05b6011410780d100be002435486690c4a17d431a83cf00ea071c08f8a86802701ac0098ab518f22acc0128043156100960098ab500d60d9c012404380262ad40358043156e0da4012404380262ad40358045000e287c0b480c306d62ae4258821114be1792009c06b008a08640b480c30026010c558809d00e60742009c007143e0b94022856d06f208640098ab1098e0af42be888a802712bc0038a1f008a15b4068809d15720dc42ae8ab3196219b432689a304462aa40f780c6801b2a64551400b85ba0bda003c013095e001c005809f1555002e0798007002612bc0238ab101aa2ae40b4806706a60b64061837101722acc33d82711459001e00980d5157202dc55384c5097e039455580e7156a011c55882d906a612bc0038a9f01d20e3433d8c7d056e0f3c0fc4007816e2a9c0728aab01ce2ad40238ab105b20d4c0628013095e01940058aa300ce00240be80d3071a19ec33b8c7d056a030415b800d04e22abc3548ab3009e001c0bb40d381aa2ae40738ab500162a8c2308580816f011c55880e7156a0b641a980e51556031400984af00162a8c10780d3016d004e0238ab100162a8c0e98aa7096a004c06280e501ce2aac55a80b7041e0d4c16c80d381d21d5c4ea4013808e2ac40e98aa7096a035455c816900162a8c03380d301ee2aac00980eb156a030c559835305b20ddc1388ab7056a308c2b840f7808e035455c816900ce030c1b580a11569034e0238ab103a62a9c25a809f155615b4079409f808e2ac406a8ab902d2002c5518067002603ac55a80c31566034c1a982d906ee09c455b82b508c231f433d83871436013c6144047808e027c07b8aa6813f035455c81b9155603e40738ab50ada027c33e864d01a2083c110409f808e035455c81b9155603e40738ab50ada03441ba809f05de0b2204fc27304f62abc55982df1371011e04f8aa901aa2ae40dc8aab098e2a9c26184af01f2039c55a816900162a8c00480f1153e061c5568101008e2a92080c067009a069c01a82390401027e06a8ab903722aac2638aa7041e12bc07c80e7156a15b406887290c6a192c53f8aa5009a027a07cc0d515720dd40b48a8a81ab03542588ab109662a9c25780f784ca074206ac0d501e705ac55a40d581aa2ac404e8aab14a60354558809d15560b642b380d300162a8c17a8aaf0182078463e8ab70cf607344dc8ab281ab14fc06a8367156a159c0798aab00162a8c1b98ab706ce2ad423080f711a22304520847481ef0db45598367156a02f415e8c2514ae126c1a28a1b0ec62252079c0d506da2acc044800b15460dcc55b817f06ce2ad4230856701a60d3c05e853f043208442be88d10ea20af41c58a571435035606a80d7954e18140e740d581aa2adc1b1816900162a8c53980d681ab05a40d0800b1546035405a817b1542283c53840d581aa2aac06880d914d503c60048126816f083c1a982d9096a0e3433d8c7d0c6a02da075c371152103a60058aa30012118464f8ab681830d4c1698ca88173002c551835306ee2adc5468461071902865588aa7041e034c1a7809d15720ddc55b821714be2862039cab906ee2adc03280d3069e06940d48aa51552083452f856d035d010e555856d01a20dd41b68ab9156607440d281a9154a010c5544063890a12aa030c3cf025100a61738aaf007e05a4168836700da030c369838f018a2aac36f807309da17d43308a6e8047176455b835f15620d6c5598aa3143e04c417683a906622abc17187be802703b464640098062002455880131542041c0848023069e0d841af835915722adc559841106f6) (ReplayFast.packedGroup 6 0x21f44408069030a000c43f82ff08460a3c1db80410d0e1a0435986910e361e14201400380062222034c003067e06144378749012626144cf817f131a0bfc1db842313421dfc3be806b02be1b24371873f182e192435786730bde1a9c09c813d027e110411888130b62267429f806902ea13dc0ef81dd132e12041198445018e05ac14880cb18c905fe00b898d05fe26843c0806b04b2096c47588130496247c0bf899d03260224051419393420ea44cb838517c905fe23e85ad0a820edc11885430d62093435c4175802e1e040448623032a0eb4070817480071c5c001817992d6050c610809a82671644140818105e504b66108a3081eb113c2ed40bf892226c205dc529127d01b61fb85b70cf203d4197406b8b8e21ba034c5b50bb614fc129858b09f100ee2ad834a8043005c08c87a4802f005c1258021002f1d5401d810d002e1d043958bfd0d9e1a0c034873b0a1a1cda034c7550e5616a401d810d00d61cda01dc03b04be01a2035c5bd034101a601d86f504c61be2033c58907e500b60e08539005900ee00b87410eaa00ec1bc806d00d601a4033872b0dea16a45fe86cf0daa1a0c353873707ea109c1e78469076205fc486873d08d61114086812d02661eb452185751495005e3aa803b0e62067437a8c010d9e1a0c1ca87330176005c23884730e6e10b405f80090db21c443a2810d0e2a05e201dc06d00ce1cc43aa81a305f20fbc14387370e760ed460086cf0d060f1c0c983cb083a10b4388810d0ba61ccc0cb83430075068e3aa81a30e562ff43678683050e0fd439b80410341068e398806d00ce0be20d0c90d0e79027e12d809e833f20741e2419d87de1cea0cdc5150d85064e2178c3c8323096412d87fc831b223446684db11a5062e2cb85930b3213bc268410984b2096c3fd40af821202ba0c3c489034a129a0c2c1850ede0b5c465418591b20b54446418385420a7429b875e830310341b7828082fb0bfc313417b8b3e16844f0414584b605120bbc59b02db0f0c1e0803480e332542e88474806f00dc0388ac5064e2d6a0b5c51f070a15bc29f85b10882123a0b3c34106f90596218842d10190586412826682bf147c36e415b83ca06ca0a5c18902c905161db85c70c0d05062ad818a80eb056c35185a105120e0403a846902be0bf2092c07d09260522091c7d30a2e1f52090c5531489042e2c985990355041e22d8a16820b156c1fc41038292106204dc48b013504062108a5081f3108430440f788462852079c53b189503c611389ce81d716e424640e98a5224e206cc5350415035e21c839c81ab14ac15840398b6e00e2069c5290aa103462d0858c819f1a143c740c788520caa062c42106510306273865a81731c945f040b788f211fc14940b5845614c451c40b3845e2bd2050c5a10c0d027e212813907310276143870080271684009409b8ab6062c288852f1821024e2cf85a1130901ce03981f5157d024634c86930dc61a8c0b0846680c714ac031408f8b8e08bc362408d88b20eec30e40898b6a1154043c5610bb5021614b8a2080f7097412d88e280f301b43d540758b421902038c037169d01960328071112901ce04981f5167207ec5a0401d803a00bc08d407185160194144888480df046408b816c80cb0a34145406186ca0c5202fc237025101361e183c11839000e001833b009a139c27089f6809b0cec02689fe809f14b4188404d892a0cec3cc40478066079a00dc02f00360712022c04d0ca5010e2e3825b159900fe2fc84a8807b14cc605402b8a2e1512014c5350bd9009e3b384a8804b120c14c4023857e161a009c42f0222181a008c91112060e1447d400f846e045c31f400d84ba149c196400b8a7212aa004c3b5051e10b41e34007900e10bc21589de800b1d643a989de800706dc2b9821b135d000606b8aad0002083c04d4001801600045478001000e002400580ef001a2acc5518005156203c454f8a1f00262a9c00185f518de31a400783a5074600a40118ab8801f30bc32883cf095e003c365400d86ba0d6c53140039546004c55380f1153e001c50f81310012002c0778001000a2ac4062806f001a0bb40018aaf183e050425783cf002230c4365401394f603c454f8007143e04c40048aab0016031465380130c8a2aa2009c5fd0c9a17d43308009155600040028ab1001603140ea8c07095e2ae42b4821f03de031c27685468013000400580ed0122299c55a400586c20d7c531400181e22a7c0038a1f00f603c454f80010086002c00080f1153e0604550800903260522000c001154e001400580c5000e287c02f8c51007a29ea002c009010e02240428aa915662a840d481e70b7e0544297840b0ba500060038a1f01e22a7c03d80f1153e002c0628007143e017c5038a0903e22aac00085f50bf617f401286290c9a2a8c10e822102fa033c0c885210d5210ac12e80850de5000600580c5000e287c037801300020012012c2611559004e00580f1153e05f455184bd030a2adc0628007143e052c03a8aaf1502134c558400583e22aac0788a9f0016031405e8007143e017c354866918a21dd42fa8635000a0f3c03a81c905a20ab425782cd156100360038a1f007e002c0628007143e0024023806f097a0032005c00b1562004c012837314be2ada012c00b00562ac2009c027156a00940058ab100da)) (q (ReplayFast.packedGroup 6 0x7fe43585a9041a07fa107c3bf01bd08362898bf70ebd07fe0ff8acc8307060c413805502dd035e22980d7018501d62e180748417082c4d5851b11e1082e28a852111dd081e217842d10410566067816902b101a611780688353096c12c87e2819f16ec0c2820702d2033c299800309ce219445085a9080216d42aa81a9088222b4032889509de10b41ea89c081b305a406c42078b76061400184e702d200e4067855508021a342998a4508821c1410385a909ce05a4080857d06f20ec445f4207926225244a18929018a24f2101c25d138507e62ab82c5099d01264a680490abe0c520efc0fd023507760ee84dd03bd07760fc81dc83ef07dc26e89a911a907de0fb8a010a322732100c45308e907fe2e188d483f7146c56641f98a2a148448441f78a2a147c4e540cb819626fc21689da83eb07d44ee8429136d07d6213876a83e701044558891085a30f20f8c041078e10b44dd41ef9146137445341e5911e10c43f641e3885a1faa07fc53901fd07860f084dd1182109c45141e19186109c45341df97f2214a0eeca010a36242a0eac1d50b760ce444541d589d21384468417f82fe21f20e9c87104b2212a0e6c9a50a3623b20e5c5c30395024604884e11369072e35a88290f0d0726086876882bb05a4091815d094906be0d784270852223a0d7c1af113d071e37d8206838b138446041b980520cdc0b841b7885a207a0d9c1690a6a044c2bf41b18066007c0e240cb8852225a060c0c1019603044424103820603ec20c41af884e1e22038c1690202030c0cc8070835b0e4c1d280c2835700045148b088353133c26683731125069e2ab82bd099d06962e18acc8347312c4f7419d900a10bc41a4165877a057a036c06d033a2032048c09102ca25e20d0c81504ba23b20cec06d0856260a034c1db00d10656221840e80a3154c29480508327076c301406985fe0ee409c8257080d0146034805082ff05fc0c9832306422baa0c9cbdb064e2bb20bfcaef17ca0c945ee40878b6e116c0434177803a09120bac0390185005e00b817682db005c0b64161802e058201fc017007d013600b804c82d7005c311415f802e1e42037c01700dd057600b85f882b3005c4184145802e23da09fc0170c4104f600b87a68267005c37f4125802e1e8a051c0170145048e00b81fe8227005c114410f802e115a084c0171859040600b8c4281bf005c60e40c3802e030a01ac0170069037600b8bfe81b314d406740d3997a2222053c0a708361b7c05fc31707da00c409340a782920f0c0924043889e27143ce841680071c5c1fd80dd0006113c21984010085025612c8acc812710dc32b4091885e10b4405406d885e109c4084043889e01b2015c0170112030a009c5331895000e38b801700060374299809300d6004c021898112ae1dec4c288e7017e149401e89830d1e1b8c34c8c19101a245c4bf803901860e7c115857b0a7e154c4c381db0055010e009800301ba024c035804302b204240998709012226344ca88e90a4a179c3688bfd123902460ac81330e12024c00180dd0026010c04880951031027e0d380e88123042404880a70a66027c2e940c78b2e08d405bc1e701d1027e1db809f027a040204fc13d013d029e1db810900d61fec29285e70e0e1ffc24b80d2812314cc2e9810911d6204c048851b027a267a048c781123e16a4117877f0efa0edc299831f00d6051438386c30226043c13780b7019e2672021c06b12be256c4b388e10842149408e880304ba1e5c489401381ba000c0498c1b027e004c4c3898112ae26144c4880d0a2e02fc212809f0b0a010a009c00301ba04fc60d82270a66024c0358013012226344ca880f1322096c217851702ba262c37186a709b2263c2aa840108ca15ea048c091103200f404ac7d70296266a048c0910126057421083b70e7207bc09f80a7012a027c28b81230296266204fc06b0bce027c22084d9080224844d2847b01a502560358095102e08bc2d4847b0d81029e299825b09b2033c40a4091902600f406340138006037460d809312b6037c4af80130a2e04fc4b14013876e306c401806b0122004c3e74091802e05744ae8c1b10061ce4035809112b204fc01c80c3141a029c0f681a701b105761cd802882b3000c08e80dc827f1c8409ec5530a6602ec19985768267037401e80028203149428b88ee814b02940a880fb02dd038609c81010c56095206ec71703090246221809108d61a9434081590f1902460ae809101b9031e4cb814b0fa502fe12c825b11ce306c406409591b6306c3ff40038e2e000a034c1b1026627ea028c2ab017e03a2001c87d00060a6c0498069110a04f42da85550802031c3b980511322260448e842d045e241454e88e880a3005c20084410aaa01ac2118095130e1dec4c4891b05fe11ec11785a900a20ee44bf80390186310c54e88e70a6a180407080d918ce081a04ac423080211042aa83b7027e26b417f84030d2e24143598094827f0edc1478423080211042aa806b120a07a444482ff08f6100c5e4869503b6236c069c22f0b521ae2063c5290916034c50e8c21018e0c5209ec885031a032e26c8886818f00cc3874095812a23ca004c47b05fe0edc147842302fa0024068868704a21aaa05dc0170a52154c2bb80bb055232fc134406992be255c4ad8967051e255c30989128007) (q (ReplayFast.packedGroup 6 0x1ac2d4804109c6291c4644075836601ae03a806a802f16d400b4111837a0242035c00d0222190c03581af001a010426e80850f2d008e0e780228223010426e88cf0b860034069808500d616a40d140858a2a233c32181c680d7021403a806b008200340b48797034a137406981ef085a032444b406b801a034c03585a902be16242e187c30fea2294088863082bf0034069879700d701ac32181c9085e07ba0a3c023039e1afc04840a9889a05da037c44f011205aa020c04101a600340b485bb033e229c26b886b03c616a42e181cb1186109c5fe81d7159a144c39381cd01520d341d983b5076e22c44f785b9057e051c0c5859b02be01bc0df82448397034c00681cb07de22c20ebc1e30b86034c43585a9067e1bdc44d41cb81a61f14435800d00822ff4366868b0b520ed408f83d70882072c1ca83488397078c2e180d3067e169c44d419f81a600340cf8643039607d406981fe839700340cf804102d206960128203027d067e06981ef10d6078c2d485c3010a067c0d1c1e11599067e0f185c301a621ac2d48085159a10b4064889a827f120c2da859b00ce10ec1f78197038a300c0cf4067806609f406e404183460214069800d0082075c033883f0392170c321813f1599019e069804103ae068c04281a5039607bc21781111386019c62641cb8082068c00686431456034c09f81d7039623520d2c0d30f8901060d1808501a601040ee8801034a20fa0eec1a3010a034c1038945126a25443e585c3022217fa042c0d3001a082c0fb81dd03820212105c64314561cba103c5a901a6010410381ef0f8a2ff40888acd00cf019c36742078b52034c02081a3001a190c515820717fa072c56686cf13c616243418a4e840f16a406981cb0fbd068e06982070fee229c3e280d310d616a408880d317fa187c367868307920f342c48acd0a260cfc24c81a2840f034c3fb842f114d080e0b481d483f716742f386d118022b342d4885e83cb30045fe885e804b070c01241e381a623520eac18b057604920e6c0d30a2e23520e4c7f709ba1fca0d3c459136619e2020c0d3001a1bf40e481a70c86138c02041c9834e13740e48427085e20da0e4c9db085620aa09fc207027d071e28a8898838b0e441d180c2836f0afc2dc81b683730da41b585da836f26cc41d41b381a6231a0d3c1a7105a10ac4ee41a7884e10bc41c419d8ac618ba09fc9b7086220b2089c3a5072604fa069c0d3001a044c05e83a50365044e0698535001a177408941938a6a071c07841138226034a09fc1690185044e29a8169022604fc2bc416388fa160a0b0c531016a177406140d3801a01c429885dd02d202d406140758b8e170c43b4071801a01c403a83a102d20d242ec8455019704042be407581a601c403a811d0cea032c0ce81af036e096442740cb81a61364065859d033a219c42884f1119d01d62e385c312e201d2038c00d0326058c1d0816104be15f42ec807082c70e842ee84550ab217440b1847482c305a408081608327034c0c98a59034e19d40ce85c7035206de56685850b5216943ad885b0e1a251a0d3c00d0b760e5c0b4822b02ea0fd20d0c597046a08dc091871c833b21cc26c8874832719ac45f41838306249c216892e830710a4213892482ef0eec3cf872281a30a3c06841718482091c08c812480430084092824282c7098c2be41598482090c00d85f281a700340b48555035a15f412f8101146e069a048c23502ed01b615e845c80d7079421781e2804716e40114041900a06744ec400d80820754036800d008202440018171086e10740b181590b3a216443e888900d6211c43780d303b609642f4406b8b5201ac476809512c1058e21e817100050316117819280db0034036804101220564101875c80db060c2988c0b0082024400680c50b4a01b403588470fd2222412e81fa818b01b40358921039a06843cb400d808202440068163030605c421d8437008203143ae416380820244006843d0391024629a80c10382288c3b085970c7e01640dc87b080eb171c2e18972801b13840208163001a02440db882a801b058c006807480030264000400d89c201042ce875d10a21fcc44b88cf04160a242e18527001a1c1c38182fb116e0ed403b88ae80eb058c27080410eba071442887f3112e233c105852700e9058e01e84e10082058c105c85104ba1fca0b1c20b0b5201040b1420b89c2010443341a58b5206920e5c59d189a072c367416389c2071446788510fe6170c0b141c982e20302062c4e1038a233c44b80c5116d060e02080c082b30564472851911dd056628d852712f504ce0998821084620ca099c431084a26ea067c2590f2d017602e83348083033c515804110fe01040ac84e9114d010610680cf0b7601041058183039210ec0cb8133047e05bc2e9853707ee014c10041338b7605a409986bf01d60fda0e4c8590b522224423888310de109c12c8a468307082c10680cf0ec61d7c14385371492060c139885910fa062c2d4842d189a09140e486ce841708340ac820b040701ac42388590fd216a4101400182220002020c159041a248c06785a9090623c4105806b189a1b3c341804112fa10b41098acc808314dc4178c4b050e01044c9421384b22592106c4e902b2033c429887904b208342168421113622ec108c537189508360ac84e9019e) (ReplayFast.packedGroup 6 0xfc402a813f00ca000c08a801500d6099c0cc803500ae090c2cc859308de023c06140578006019400a8055022a08f402b80c102b2032408d88dd006203ec06a8619063604f411e817f017202a4005406b802a01ac3a18003048608dc2cb85930b3201540fe8065022a320c1f8807d04c608b430c80ed0c5e114c06b8201024e174430a83ed1842143c2b182c301be0fa4056406b80aa00540328003022a08f402b874302b2032402e88dd01aa067202dc3ad06d618ba02ac06500aa000c08a83f100d6061202ac0030482165c2c98599048e019408a83f1002a01541338c9d08de016c254818480ab000c12085970b26091c032811507e2098c11680ed040201542e885cb03090196001811500ca0fea039c19100f62022038c08b0029019e14d814680cb16cc2e0405b80b601e201fc22b022a089c00a8174806b32745364003807e000c31c803480b3070405940538876063c02c8348807f000c08a8035007e054c0cb843b0f2a128c24f852b00a601940b94053822a08ec3bc8826807f00d40018115007e054c0cb843b0f2a05cc38a852b00ca08e402984a106920f641ef859a80cb09142c98067142500fe00180350492045c01f40358006092c08a83fb006a065c21d8200806b092c0c2824b022a0fec124803480a708fc029816e800322a442a80011139000e12f800280b31144080402781fa235a001c0030496009c06483fa804f092c0018115030a0924299815f0afd002e36d8779041d000e130800b022a08e4124824b0006070c0de802700ca01c41528073024e30ec1f2805880e7000c03882a5022a002c11c8153038609240de802700ca16dc2298201033a1744047827707d901c60a9800b0006045411c81c3049206f40138065006a18bc1b5819c80cb121429582770db500d61d381748007002c0a9824b013a000c0dd818500e600a2001c09d001608fc08a8153053608e40da82490496006c0d880b1006a14f40578002806b289c2e880350afa03bc0848474806b1bc403b800302a201c401a82e30536235c03280fd02aa2c7a057c279023102760a9824b02d60612032c0650fe21fb43fa849d0fdd01ce1d381ed032501760de80278906009a02cc05d01e100d60ab87f8804f18f40b280348017054c02c80c900b2054c125811508be038412280270122164c2cb82370016076413081eb024e01f430c809d144a01cc00680af0f8d038602c815311ba12b43b184a90ba216542c7848704c2045464e80e107ba04dc23a40e1822a114c1f640af825e04c40d5409d8f76213442587e3108602bc070884480b3092c0c28153007a02440a9824b022a05ac0e7805901d6027202cc059039e02bc04e807103f21fe4436887b0f8e22a418b80e100ee22f20b5c529144d057e1cf817482a7092c1fd411980ba02a41f3403f823208fc01f410b8f8e042c436413f8382061201bc037104625a447d89bd0277076c09c8b2e81e3003409f40c19906323a056c7b70f6a138c3dc405983da03c202ac05903bd007e018801f0235002e00585390ba6082402a8341015a030409d414780ba000a09fc339135d04f609e847304cd016e02c805b048d04f6076822c81bb098423a40b9817203743a68a82823f012c0228246822b1c5c1fb410b823e22ca083c11f129503f644e82ff1179037638c82d314f901ae2e781c100d6091a069c7470382003c31f8597046a048c00540c182160812059c7470a72129c2cb876d027902a6047827e80df1c2c037409d81820632047c5b7020d02162ce817a80eb10ac0a9406b80b2045200cc43500320fea033c0770dbe02a2020c59900fa271200cc5b5057e0eec0d3400d81a60064020800d00ce14e40e084a7095a165c143863f021a01d4435806b03dd01d626e8867114601ae2d4806a80cf0104515800d8032034c006808f04b221e4069800d0032023c12c801789ba21d2006c00d0082009410180190b9a074c03a8bfd0d9e1a0c00b81bd0ec602741224017801a010405980250406120c0b4801700cd01d642b82591085019e00680190082074c01282030c86120c0b4802301ba0c0403380350b6a01d2033c6430906019c04240dd8c860a1c0f986890daa0792059c019015f06a43f3825d1089023e42984dd10a1021615d816b050901d62e8859b01fa02ba035c5cd0c2d0106069804110d601d4020c0d30b76135c069806b0f8a0104458808f10f1010600680d3003201ac5fe86cf0b720afc2d4859d10f2096412d88530fee229c0208085117501060c585b90d060102035c4e30f8201ac4568873011f2ff4366864f016501ae2718019001a21cc2dc82bf09c62ff4367825904b6213c3f888a100d622d4042c45902ed01ae0c586830b521674020c46b076e0434047824508ee06ec06e859a803301ac0c1804109ba219c0b4800d008201ac0af84dd010a0064012864310ba216c101842d03f604fc0a3401980d6010426e886700d600640c1c5c70b86245200cc06b02be003432181831456010426e80850b3a179c36e86af10c61ef4434885b10861e2c00c818908821f942e4885710be076c33182bf0b7214fc0bb8c0f10c105ae241831908da0dc4267415f80d6010403ac4e310c901ae03a806b0082138c0af88a109c6109c45f407580ea01ac020815f09c600340b488a1085e108421687f1116a22541ca806e82bf)))) (q (q (ReplayFast.packedGroup 6 0x1c02d801d0e0a169426e85c7012a214a003c05b000d004e000803f0f2900264b6887b00122332000c019000200e42db80170776116453a81210802000c0ba8013016a029a00bc001003200e400b8555147e000c0ba81010809005e00c8a3f00060064000817504560e5c00c800102ea08ac00183a519a202d400b843f0e4219d40278019000205d41158003074a334400640218e6a013a00cc0010006008c15f8017004200644b5802a804700040108033002e135c011802b801a1fe443d802b115100ce046804c805723143e3814b1179008e0018021052e00040b484850082018c02281c3024a002a010c0030002008c0198085002e00ac01a8055004201443e34055810e0afc2db83bb08b200ec05f81b6806f000c15f85b70916156c26a803a806b000c0008033057e25ac006402b8a260cfc01a85d3005610fa019c4d70047000c00080170222008c0b48033009a10fc2e987150a2600dc027c06b11a621b443d88d7115222f401388550b5a11f42d083b7018901362db83bb08b229142b1808f06e2033201bc001002e05a40068033800614ac24285d3087e0eec36d8235046e01f402a81230386018a00bc3ef0005001e00b88788003000401980d900c2001c027887a805716d4297855b006e0502003c0610056001c019800100ca017c0264065806628ac000404f84b61fe2026c081009d00ae00080650e1600ac00183a3009901960008033181a0194030806b10f6019c004c8d710da22cc45488bd00122272033c001029a00cc0328089181a0c64515806113fa20f44f889c902720bfc09587db00ee2cc201bc0370ba5019660685b5091614bc2ad803b028217c40c0812c80c300cc000800d00bf122c297855b0a1627b40a1404f810a01ac46b886d10f622cc45488cd08f608bc3c9403380660fd2021c02503a900ce000803303d2005400181c5025601340a6804310aa235c43d87f9021604ec45e404d903a06640154043801a00ce00180010b6a122c2ad803b005e006c22e804f00661d3c0c084ef028500ce0f38a2f0121006e2ad848b003500be2ad803b0916000c044844f005e00cc15d81cf0cb100be24585b5020a079c4fd802f0789006e15e836f01361962000c00100860194390841d00ce0184034801b00d60214466804d10da21ec079805e80d3000403282270a6a289a033c2270a6a000c0e080b501fe059c25640658086018443d88a90ff210bc12d801b00d6235c469886d10f622cc45488d908fa08bc1da85a103350186021800c80bf08bc02bc8d3116622a403c889c8087010c01e8000809713644684043800201060e0845e807b000c0b484d70063154c0d68600800300041fa401b803624ec2d5894e803716b42d789e88003000400d803d09ad006e00d80410062006c00080c709ad000600d8237046a164c00180150342048c03281c301be000406482110096018405e80ab00ad0006034800100ce0194058801b002a017c00181a100d601cc3978042800301a40398067003601040018015034201c403280b1047a00043c14069801a019e00d8015046e000c11a812301a9019600d8237000608d400a81230b2e12a2028c8c5113a21ec3fc838500e9010e02187c6809b2314469886d10f622cc45487f911ae22f423e83b5032900fe295800c803f14ac0c381d0803b022c42985271135006e1fa801f02b20fd400d8003009a00f401f801d00ca00c2026c4d7003e0fd2021c10b11b2227446288550ff202640c48a0b0f15007e00d80c9009a007c33380430063003403980308087113c219807f0086105c2c8837101e9013600e801f019214ac2f880668063215445e87f9084a22f446b87f9116621b443d80691139006e1218169003600c400183f5007f113c21983a101b900de20485da8063135c0b4801b048a01341fa82110006113c21985f1138a104c251852b13ae052401886f1103a30ac17c401b848a000c01f809f01520fd400d814f025206c401e83a10162014415187b30636235c085803681530584001409f87ea00f4028800c813b016c006403f87ea135c12280c90162027400680730f0601c4000c0010f721f743e887cd0fb200fc3e4400180021fe204ec0c9048a070c0de80030a5628bc024803102b9022e290851f1091014602880650b1e027a004c5af001102062d185170bbd00fe1178139007d01fe08187650cce105203dc6df02ed01e623c83b501a1016e05d805100b6163c0744077820e279a038ca0513a625544f58911108204cc4f9806912ed01ae2e385c312e9019e0f3804880cb01442c780b680c31174040405b8a52154c2bb81e700660182023c5530b6e048402340518aa6011e02885da808b1244023804480970494023804a80af030c0dc830b0689015622c8a4502da20ec1898503024a1b6a029c5c50b8e25ba025c597024a0116187833c806b00d4290851f0a3a23d201ac035120e149c4e340358a46149447c4021908227944f989770fc2052c4fa4003822a000c396811f008a012c40d807f0496091407180e501ce165c10085d10956289c0c24003806a0454032800318fe10ec389805300aa303401082250e2a0514160805b00cd01563898c7f00a610ec0cb822d01da0802010c171037606fc010403f8a82058a01ac0650006045401a803f00e2099c0cc8174807f00fc01ac065022a) (ReplayFast.packedGroup 4 0x9c471801111f623f44818901121e0bfc20f88ff00ba18f4005876302a204341788b7f0142093c5e640278006001c00480230042120c009853f0e3e21ec454802711ae09642d084fa80470024011804707e9008e00480030046006426b40238006035422f8295145e0122005c00b0489006601b8018803b1c7c029887b113a22a445e8855119a0edc12c870c8013001c00180010f2a0fbc00e85390a5e002200ec0010f2a144c00183ef0876065c003801b0882007448c892d126e250446f893b04b2008c4a981db05fe03dc07c86970d360434359865d02e613f409a85ea8047000400183ef0f2a14ac2948022803b000400381970876000c1f7801b08820072011c02f09ad007645487c7117a025c459401b8e2607141a440078002001c21e8b850019005e08780a50185001e0038017006e003200bc017000e000c00680198076006c22e4007800605a4003800d0062016a003c007118d005e003800300021e5438983ef002e071404480a3005e14f42aa80ca802f00040038017003a020c00c401d800e027426b40198096232a00bc0070aca231a003c00702f20032009c5b506961bbc03684ca800f0034009800102d2007c003800f890a000c016800f0382034c031823b02b6048a003c70500b6007400385c7002e21440678866802f)) (q (ReplayFast.packedGroup 3 0xfd4006c5b70f42116403d40098002001421b800d0cae135c29585e0800f0014000844f0036000a002c0070002002421e863918362e1400a800f00220014042887b11ae21b427888548023065c0448016801f0004004800b823a18e426b40098016004406c80010012002c003800f00b2014c43d88a9119a235c44e88bd076e1c7c14782ff002607c40be86870d66178c127870c80270a3c46286bb0d790046000800b00b2000c26b81130051003e004800300320004005803d0e8e28ac00f800e8017002c00480070039002e00380230e6a002400a871f00a6000c05480210b6a120c012804303d2004c2cd82830766) (q (ReplayFast.packedGroup 2 0x26003800501e6002c00080050006005400483f4801700040058007800a0004003800f08b200ec006400f800e001400083f50e160fdc004c1c500dd001e00780090002001400388c510da21ec44e88d3119a08bc2d685c70852004400680568023003c00080050126135a007c001000a10dc2e980070a56) (ReplayFast.packedGroup 0 0x38b8005000e002406d808d08b216dc000811d02ee000c2ed82bf0ac5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19602 : (runProg 6 (evenMask 217) (s19602,get4 s19602 0) p19602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4963 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1121,Z5863,Z1121,Z1121⟩,Z2313,Z3375⟩,⟨⟨Z194,(R (R Z5130 u20 20) u84 84),Z194,Z194⟩,⟨(R u65 Z1703 65),(R Z6842 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2524 57),Z3707⟩,⟨⟨(R u65 Z424 65),Z5290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1888,Z7053,Z1888,Z1888⟩,Z2748,(R Z4014 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5664 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2041,Z7405,Z2041,Z2041⟩,(R u57 Z2938 57),Z4492⟩⟩,⟨⟨⟨(R u65 Z24 65),Z5009,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6715,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u62 Z2354 62),Z3454⟩,⟨⟨Z271,(R (R (R Z5151 u20 20) u84 84) u106 106),Z271,Z271⟩,⟨(R Z1762 u106 106),Z6885,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2593,Z3757⟩,⟨⟨Z514,(R Z5449 u91 91),Z514,Z514⟩,⟨Z1925,Z7152,Z1925,Z1925⟩,(R u62 Z2787 62),Z4100⟩,⟨⟨(R u1 Z817 1),Z5695,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2073,Z7495,Z2073,Z2073⟩,(R u62 (R u57 Z2971 57) 62),Z4652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6745,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2401,Z3521⟩,⟨⟨(R u71 Z329 71),(R (R Z5173 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1802,Z6906,Z1802,Z1802⟩,Z2655,Z3830⟩,⟨⟨Z620,(R Z5486 u91 91),Z620,Z620⟩,⟨Z1968,Z7227,Z1968,Z1968⟩,Z2826,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u90 Z908 90),Z5735,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2126 121),Z7613,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6794,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,Z2463,Z3620⟩,⟨⟨(R u71 Z364 71),(R Z5223 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1831,Z6953,Z1831,Z1831⟩,(R u52 Z2674 52),Z3875⟩,⟨⟨Z664,(R Z5527 u93 93),Z664,Z664⟩,⟨(R u7 Z1996 7),Z7299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z2868 127),Z4228⟩,⟨⟨Z1046,(R Z5777 u106 106),Z1046,Z1046⟩,⟨(R u108 Z2222 108),(R Z7749 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3319,(R Z4901 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4977 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1127 u94 94),Z6031,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2323,Z3384⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5134 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1723,Z6857,Z1723,Z1723⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨(R u65 Z431 65),Z5303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1897,Z7070,Z1897,Z1897⟩,(R Z2766 u125 125),(R Z4030 u76 76)⟩,⟨⟨Z771,(R Z5670 u106 106),Z771,Z771⟩,⟨Z2053,Z7437,Z2053,Z2053⟩,(R u57 Z2943 57),Z4532⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5015 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1224,Z6720,Z1224,Z1224⟩,(R u62 Z2362 62),Z3472⟩,⟨⟨Z293,(R (R (R Z5155 u20 20) u84 84) u106 106),Z293,Z293⟩,⟨Z1768,Z6889,Z1768,Z1768⟩,(R (R Z2610 u116 116) u122 122),Z3763⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5458 u91 91),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1945,Z7160,Z1945,Z1945⟩,(R u126 Z2800 126),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2077,Z7539,Z2077,Z2077⟩,(R u57 Z3022 57),Z4674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5062 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6756,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R Z2426 u63 63),Z3546⟩,⟨⟨(R u7 Z336 7),(R (R Z5179 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1814,Z6918,Z1814,Z1814⟩,Z2659,Z3840⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5495 u91 91),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1974,(R Z7251 u28 28),Z1974,Z1974⟩,Z2848,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),Z5741,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2159 u44 44),Z7661,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u62 Z3191 62),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1659,Z6810,Z1659,Z1659⟩,(R (R Z2480 u44 44) u64 64),Z3645⟩,⟨⟨(R u71 Z368 71),Z5250,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u108 Z1846 108),Z6986,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u52 Z2683 52),Z3879⟩,⟨⟨Z677,(R Z5540 u93 93),Z677,Z677⟩,⟨(R u71 Z2012 71),Z7309,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u52 Z2885 52),(R Z4328 u91 91)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),Z5809,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2232,Z7797,Z2232,Z2232⟩,Z3325,(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4995,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),Z6269,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2336,Z3390⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5140 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1730,Z6863,Z1730,Z1730⟩,(R u121 Z2550 121),Z3733⟩,⟨⟨Z453,Z5310,Z453,Z453⟩,⟨Z1905,Z7084,Z1905,Z1905⟩,(R Z2771 u125 125),(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R Z783 u32 32),Z5683,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2061,Z7461,Z2061,Z2061⟩,(R u121 Z2956 121),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5029,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1253 57),Z6732,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u62 Z2368 62),Z3498⟩,⟨⟨Z298,(R (R Z5162 u20 20) u84 84),Z298,Z298⟩,⟨Z1779,Z6894,Z1779,Z1779⟩,(R u52 Z2619 52),Z3805⟩,⟨⟨Z551,(R (R Z5467 u91 91) u106 106),Z551,Z551⟩,⟨Z1951,Z7182,Z1951,Z1951⟩,(R u126 Z2809 126),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5709 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2082,Z7552,Z2082,Z2082⟩,(R u127 (R u121 Z3045 121) 127),Z4712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5068 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1464,Z6764,Z1464,Z1464⟩,Z2432,Z3575⟩,⟨⟨(R u7 Z340 7),(R (R Z5184 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1818,Z6924,Z1818,Z1818⟩,(R Z2663 u116 116),Z3860⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5503 u91 91),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u7 Z1981 7),Z7267,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2852,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5748,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2200,Z7706,Z2200,Z2200⟩,(R u126 Z3207 126),(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5105 u20 20) u84 84) u93 93) u106 106),Z163,Z163⟩,⟨(R u1 Z1672 1),Z6818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u108 Z2491 108),Z3670⟩,⟨⟨Z387,Z5255,Z387,Z387⟩,⟨(R u108 Z1855 108),Z7009,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2726,(R Z3974 u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z5573 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z2019 71),Z7337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2907,(R Z4348 u91 91)⟩,⟨⟨Z1077,Z5826,Z1077,Z1077⟩,⟨(R u108 Z2274 108),Z7818,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3337,(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,(R Z6545 u28 28),Z1182,Z1182⟩,(R Z2346 u125 125),Z3427⟩,⟨⟨Z267,(R (R Z5144 u20 20) u84 84),Z267,Z267⟩,⟨Z1754,Z6869,Z1754,Z1754⟩,(R u52 Z2572 52),Z3739⟩,⟨⟨(R u90 Z483 90),(R (R Z5429 u91 91) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1921,Z7122,Z1921,Z1921⟩,(R u62 Z2780 62),Z4080⟩,⟨⟨(R u96 Z804 96),Z5689,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2069,Z7469,Z2069,Z2069⟩,(R u121 Z2963 121),Z4624⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5039,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1316 90),Z6740,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u126 Z2388 126),Z3505⟩,⟨⟨(R u71 Z318 71),(R (R Z5168 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1791,Z6900,Z1791,Z1791⟩,Z2632,Z3823⟩,⟨⟨Z609,(R Z5478 u91 91),Z609,Z609⟩,⟨Z1962,Z7203,Z1962,Z1962⟩,(R u126 Z2816 126),(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z887 u20 20),Z5725,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2095 57),Z7582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1509 62),(R Z6783 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u127 Z2439 127),Z3594⟩,⟨⟨(R u7 Z344 7),(R (R Z5190 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u52 Z1824 52),(R Z6936 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z2668 52),Z3866⟩,⟨⟨Z655,(R Z5523 u93 93),Z655,Z655⟩,⟨(R u7 Z1990 7),Z7275,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z2859 127),(R Z4196 u91 91)⟩,⟨⟨Z1028,(R Z5768 u106 106),Z1028,Z1028⟩,⟨(R u108 Z2216 108),(R Z7741 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u127 (R u95 Z3257 95) 127),(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5112 u20 20) u84 84) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u65 Z1695 65),Z6832,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57),Z3690⟩,⟨⟨(R u65 Z415 65),Z5265,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1867 u116 116),Z7024,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2741,(R Z4002 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z5653 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z2030,(R Z7357 u28 28),Z2030,Z2030⟩,(R (R Z2926 u116 116) u128 128),(R Z4360 u91 91)⟩,⟨⟨Z1082,Z5855,Z1082,Z1082⟩,(R u108 (R Z2293 u76 76) 108),Z3353,(R (R Z4919 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4967 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),Z5866,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2316,Z3376⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5131 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1704 65),(R Z6843 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2535 121),Z3708⟩,⟨⟨(R u65 Z427 65),Z5296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1893,Z7056,Z1893,Z1893⟩,Z2757,(R Z4018 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5665 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2042,Z7416,Z2042,Z2042⟩,(R u57 Z2939 57),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6716,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,(R u62 Z2356 62),Z3458⟩,⟨⟨Z287,(R (R (R Z5152 u20 20) u84 84) u106 106),Z287,Z287⟩,⟨(R Z1763 u106 106),Z6886,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2605,Z3759⟩,⟨⟨Z515,(R Z5451 u91 91),Z515,Z515⟩,⟨Z1928,Z7153,Z1928,Z1928⟩,(R u62 Z2789 62),Z4102⟩,⟨⟨(R u1 Z823 1),Z5696,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2074,Z7506,Z2074,Z2074⟩,Z3018,Z4654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6751,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2402,Z3522⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5175 u20 20) u84 84),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1805,Z6909,Z1805,Z1805⟩,Z2656,Z3833⟩,⟨⟨Z621,(R Z5488 u91 91),Z621,Z621⟩,⟨Z1969,Z7232,Z1969,Z1969⟩,Z2829,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),Z5736,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2128 121),Z7618,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6795,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,Z2469,Z3632⟩,⟨⟨(R u71 Z365 71),(R Z5233 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u52 Z1834 52),Z6965,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u52 Z2677 52),Z3876⟩,⟨⟨Z665,(R Z5528 u93 93),Z665,Z665⟩,⟨(R u7 Z1997 7),Z7300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2874 u87 87),Z4232⟩,⟨⟨Z1049,(R Z5783 u106 106),Z1049,Z1049⟩,⟨(R u108 Z2223 108),(R Z7751 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3321,(R (R Z4904 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4991,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1128 u94 94),Z6033,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2330,Z3385⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5135 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1724,Z6858,Z1724,Z1724⟩,(R u121 Z2544 121),Z3716⟩,⟨⟨Z436,Z5304,Z436,Z436⟩,⟨Z1898,(R Z7072 u28 28),Z1898,Z1898⟩,(R Z2767 u125 125),(R Z4036 u76 76)⟩,⟨⟨(R Z779 u32 32),Z5680,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2054,Z7438,Z2054,Z2054⟩,(R u57 Z2946 57),Z4540⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5016 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1228 96),(R Z6721 u28 28),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u62 Z2364 62),Z3473⟩,⟨⟨Z294,(R (R Z5157 u20 20) u84 84),Z294,Z294⟩,⟨Z1771,Z6890,Z1771,Z1771⟩,(R Z2611 u122 122),Z3782⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5461 u91 91),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1948,Z7162,Z1948,Z1948⟩,(R u126 Z2803 126),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u65 Z851 65),Z5702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2078,Z7540,Z2078,Z2078⟩,(R u57 Z3032 57),Z4680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6757,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R Z2427 u63 63),Z3547⟩,⟨⟨(R u7 Z337 7),(R (R Z5180 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1815,Z6920,Z1815,Z1815⟩,(R Z2660 u116 116),Z3854⟩,⟨⟨(R Z647 u79 79),(R Z5497 u91 91),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1975,(R Z7252 u28 28),Z1975,Z1975⟩,(R Z2849 u63 63),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R Z942 u20 20),Z5743,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2160 u44 44),Z7667,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u62 Z3192 62),(R (R Z4810 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z1663 1),Z6811,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u108 Z2481 108),Z3647⟩,⟨⟨(R u71 Z369 71),Z5252,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1848,(R Z6993 u28 28),Z1848,Z1848⟩,(R u52 (R Z2689 u20 20) 52),Z3881⟩,⟨⟨Z689,(R (R Z5543 u93 93) u106 106),Z689,Z689⟩,⟨(R u71 Z2013 71),Z7314,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2888,(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R Z1074 u93 93),Z5814,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2233,Z7798,Z2233,Z2233⟩,Z3326,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4996,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),Z6271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2342 u125 125),Z3413⟩,⟨⟨Z247,(R (R Z5141 u20 20) u84 84),Z247,Z247⟩,⟨Z1735,Z6864,Z1735,Z1735⟩,Z2556,Z3735⟩,⟨⟨Z458,(R (R Z5419 u91 91) u93 93),Z458,Z458⟩,⟨Z1914,Z7089,Z1914,Z1914⟩,Z2772,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u96 Z798 96),Z5684,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z2062,Z7463,Z2062,Z2062⟩,(R u121 Z2957 121),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5033,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1254 57),Z6733,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u126 Z2377 126),Z3500⟩,⟨⟨(R u7 Z306 7),(R (R Z5163 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1787,Z6895,Z1787,Z1787⟩,(R u52 Z2620 52),Z3806⟩,⟨⟨Z557,(R (R Z5468 u91 91) u106 106),Z557,Z557⟩,⟨Z1952,(R Z7192 u28 28),Z1952,Z1952⟩,(R u126 Z2812 126),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z859,(R Z5710 u106 106),Z859,Z859⟩,⟨Z2083,Z7554,Z2083,Z2083⟩,(R u121 Z3047 121),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5070 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1469 u31 31),Z6772,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u127 Z2433 127),Z3579⟩,⟨⟨(R u7 Z341 7),(R (R Z5185 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1819,Z6925,Z1819,Z1819⟩,(R Z2664 u116 116),Z3861⟩,⟨⟨Z652,(R Z5504 u91 91),Z652,Z652⟩,⟨(R u7 Z1984 7),Z7269,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z2853 127),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5750,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2207,Z7712,Z2207,Z2207⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z1689 65),Z6822,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u108 Z2498 108),Z3675⟩,⟨⟨(R u1 Z389 1),Z5256,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1857,Z7010,Z1857,Z1857⟩,Z2729,(R Z3976 u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z5577 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z2021 71),Z7347,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2914,(R Z4356 u91 91)⟩,⟨⟨Z1078,Z5835,Z1078,Z1078⟩,(R u108 (R (R Z2290 u76 76) u106 106) 108),Z3339,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5002 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1198,(R Z6547 u28 28),Z1198,Z1198⟩,(R Z2347 u125 125),Z3428⟩,⟨⟨Z268,(R (R Z5145 u20 20) u84 84),Z268,Z268⟩,⟨(R Z1759 u106 106),Z6871,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u52 Z2576 52),Z3741⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5444 u91 91) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1922,(R Z7131 u28 28),Z1922,Z1922⟩,(R u62 Z2781 62),(R Z4084 u106 106)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5691,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z2070,Z7474,Z2070,Z2070⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4628⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1317 90),Z6741,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u126 Z2390 126),Z3506⟩,⟨⟨(R u71 Z319 71),(R (R Z5169 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1794,Z6901,Z1794,Z1794⟩,Z2633,Z3824⟩,⟨⟨Z611,(R Z5479 u91 91),Z611,Z611⟩,⟨Z1963,Z7204,Z1963,Z1963⟩,(R u126 Z2818 126),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u90 Z895 90),Z5729,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2121 121),(R Z7591 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1510 62),Z6785,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u127 Z2444 127),Z3595⟩,⟨⟨(R u71 Z361 71),(R Z5210 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1825,Z6938,Z1825,Z1825⟩,(R u52 Z2669 52),Z3868⟩,⟨⟨Z657,(R Z5524 u93 93),Z657,Z657⟩,⟨(R u7 Z1992 7),Z7278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z2862 127),Z4212⟩,⟨⟨Z1032,(R Z5769 u106 106),Z1032,Z1032⟩,⟨(R u108 Z2217 108),(R Z7742 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u65 Z1698 65),Z6833,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2512 57),Z3691⟩,⟨⟨(R u65 Z418 65),Z5266,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1871,Z7042,Z1871,Z1871⟩,Z2743,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z707 7),Z5659,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2033,Z7370,Z2033,Z2033⟩,(R Z2928 u128 128),(R Z4476 u106 106)⟩,⟨⟨Z1088,Z5857,Z1088,Z1088⟩,(R u108 (R (R Z2294 u76 76) u106 106) 108),Z3355,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4969 u93 93) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),Z5869,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2318,Z3378⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5132 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1706,(R Z6845 u28 28),Z1706,Z1706⟩,(R u121 Z2538 121),Z3710⟩,⟨⟨(R u65 Z428 65),Z5299,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1894,(R Z7058 u28 28),Z1894,Z1894⟩,Z2761,(R Z4022 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5666 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2044,Z7417,Z2044,Z2044⟩,(R u57 Z2940 57),Z4524⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5013 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1222 96),Z6717,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u62 Z2358 62),Z3469⟩,⟨⟨Z288,(R (R (R Z5153 u20 20) u84 84) u106 106),Z288,Z288⟩,⟨(R Z1764 u106 106),Z6887,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R Z2607 u116 116) u122 122),Z3760⟩,⟨⟨Z519,(R (R Z5454 u91 91) u106 106),Z519,Z519⟩,⟨Z1931,Z7155,Z1931,Z1931⟩,(R u62 Z2790 62),Z4108⟩,⟨⟨(R u65 Z840 65),Z5698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2075,Z7516,Z2075,Z2075⟩,(R u57 Z3020 57),Z4660⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6753,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2403,Z3524⟩,⟨⟨Z334,(R (R Z5176 u20 20) u84 84),Z334,Z334⟩,⟨Z1808,Z6911,Z1808,Z1808⟩,Z2657,Z3835⟩,⟨⟨Z625,(R Z5491 u91 91),Z625,Z625⟩,⟨Z1972,Z7242,Z1972,Z1972⟩,Z2831,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5739,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2131 u106 106),Z7637,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1649 96),Z6800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2475 u44 44) u64 64),Z3633⟩,⟨⟨(R u71 Z366 71),Z5247,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u52 Z1837 52),(R Z6972 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 Z2678 52),Z3877⟩,⟨⟨Z675,(R Z5529 u93 93),Z675,Z675⟩,⟨(R u71 Z2007 71),Z7301,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2878,Z4240⟩,⟨⟨Z1056,(R Z5786 u106 106),Z1056,Z1056⟩,⟨(R u108 Z2224 108),(R Z7754 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3322,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4992 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),Z6145,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2332,Z3386⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5136 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1726,Z6860,Z1726,Z1726⟩,(R u121 Z2547 121),Z3718⟩,⟨⟨Z440,Z5307,Z440,Z440⟩,⟨Z1899,Z7075,Z1899,Z1899⟩,(R Z2769 u125 125),(R Z4038 u76 76)⟩,⟨⟨Z780,Z5681,Z780,Z780⟩,⟨Z2055,(R Z7446 u28 28),Z2055,Z2055⟩,(R u57 Z2948 57),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5018 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6724,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u62 Z2365 62),Z3489⟩,⟨⟨Z295,(R (R Z5159 u20 20) u84 84),Z295,Z295⟩,⟨Z1773,(R Z6891 u28 28),Z1773,Z1773⟩,(R (R Z2612 u116 116) u122 122),Z3799⟩,⟨⟨Z547,(R Z5462 u91 91),Z547,Z547⟩,⟨Z1949,Z7173,Z1949,Z1949⟩,(R u126 Z2806 126),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u65 Z853 65),Z5703,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2079,Z7541,Z2079,Z2079⟩,(R u57 Z3033 57),Z4684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5065 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1453,Z6758,Z1453,Z1453⟩,Z2428,Z3550⟩,⟨⟨(R u7 Z338 7),(R (R Z5181 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1816,Z6921,Z1816,Z1816⟩,(R Z2661 u116 116),Z3858⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5500 u91 91),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1976,Z7265,Z1976,Z1976⟩,(R Z2850 u63 63),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z943,Z5744,Z943,Z943⟩,⟨(R Z2162 u44 44),Z7673,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u62 Z3193 62),(R (R Z4811 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z1666 1),Z6812,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u108 Z2485 108),Z3649⟩,⟨⟨(R u71 Z370 71),Z5253,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u108 Z1849 108),(R Z6995 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2719,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z691,(R Z5562 u93 93),Z691,Z691⟩,⟨(R u71 Z2016 71),Z7326,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u52 Z2897 52),(R Z4340 u91 91)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),Z5821,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2241,Z7800,Z2241,Z2241⟩,Z3328,(R (R (R Z4911 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4997,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z6377,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2344 u125 125),Z3422⟩,⟨⟨Z261,(R (R Z5142 u20 20) u84 84),Z261,Z261⟩,⟨Z1741,Z6866,Z1741,Z1741⟩,Z2560,Z3737⟩,⟨⟨(R Z461 u26 26),(R (R Z5427 u91 91) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1919,Z7101,Z1919,Z1919⟩,(R u62 Z2774 62),Z4056⟩,⟨⟨Z799,Z5685,Z799,Z799⟩,⟨Z2067,Z7465,Z2067,Z2067⟩,(R u121 Z2961 121),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5036,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6737,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u126 Z2382 126),Z3501⟩,⟨⟨(R u7 Z315 7),(R (R Z5166 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1788,Z6896,Z1788,Z1788⟩,(R u52 Z2623 52),Z3818⟩,⟨⟨Z599,(R (R Z5470 u91 91) u106 106),Z599,Z599⟩,⟨Z1953,Z7195,Z1953,Z1953⟩,(R u126 Z2813 126),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5712 u106 106),Z864,Z864⟩,⟨(R u57 Z2086 57),Z7556,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5071 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u31 31),Z6773,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u127 Z2435 127),Z3589⟩,⟨⟨(R u7 Z342 7),(R (R Z5187 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u52 Z1821 52),Z6926,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2665,Z3863⟩,⟨⟨Z653,(R Z5506 u91 91),Z653,Z653⟩,⟨(R u7 Z1986 7),Z7272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z2856 127),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5761 u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2210 u44 44),Z7713,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3254 127),(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z1692 65),Z6823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2504 u128 128),Z3677⟩,⟨⟨(R u1 Z392 1),Z5262,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u108 Z1859 108),Z7016,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2735,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z5582 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u71 Z2022 71),(R Z7354 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2920,(R Z4358 u91 91)⟩,⟨⟨Z1079,Z5850,Z1079,Z1079⟩,(R u108 (R (R Z2291 u76 76) u106 106) 108),Z3351,(R (R Z4917 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5005,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6629,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2348,Z3441⟩,⟨⟨Z269,(R (R Z5146 u20 20) u84 84),Z269,Z269⟩,⟨(R Z1760 u106 106),Z6873,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2585,Z3754⟩,⟨⟨Z493,(R Z5446 u91 91),Z493,Z493⟩,⟨Z1923,Z7145,Z1923,Z1923⟩,(R u62 Z2783 62),Z4092⟩,⟨⟨Z811,Z5693,Z811,Z811⟩,⟨Z2071,Z7476,Z2071,Z2071⟩,(R u62 (R u57 Z2966 57) 62),Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5045,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1322 90),Z6742,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u126 Z2394 126),Z3517⟩,⟨⟨(R u71 Z322 71),(R (R Z5170 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1797,Z6903,Z1797,Z1797⟩,Z2651,Z3825⟩,⟨⟨Z615,(R Z5482 u91 91),Z615,Z615⟩,⟨Z1965,Z7209,Z1965,Z1965⟩,Z2821,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),Z5730,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2123 121),Z7606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z88,Z88⟩,⟨(R u62 Z1520 62),Z6786,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2449 u79 79),Z3596⟩,⟨⟨(R u71 Z362 71),(R Z5219 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u52 Z1828 52),Z6939,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2671 52),Z3873⟩,⟨⟨Z658,(R Z5525 u93 93),Z658,Z658⟩,⟨(R u7 Z1993 7),Z7295,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863,(R Z4216 u106 106)⟩,⟨⟨Z1038,(R Z5771 u106 106),Z1038,Z1038⟩,⟨(R u108 Z2220 108),(R Z7743 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3317,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5127 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u65 Z1700 65),(R Z6840 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2518 57),Z3694⟩,⟨⟨(R u65 Z421 65),(R Z5275 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1876,(R Z7043 u28 28),Z1876,Z1876⟩,Z2744,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u7 Z710 7),Z5660,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2036,Z7378,Z2036,Z2036⟩,(R (R Z2929 u116 116) u128 128),Z4489⟩,⟨⟨Z1103,Z5858,Z1103,Z1103⟩,Z2295,Z3357,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4971 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),Z6029,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2320,Z3382⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5133 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1712,Z6856,Z1712,Z1712⟩,(R u121 Z2541 121),Z3712⟩,⟨⟨(R u65 Z430 65),Z5300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1895,Z7062,Z1895,Z1895⟩,Z2764,(R Z4026 u76 76)⟩,⟨⟨Z758,(R Z5668 u106 106),Z758,Z758⟩,⟨Z2052,Z7428,Z2052,Z2052⟩,(R u57 Z2941 57),Z4528⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5014 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1223 96),Z6719,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u62 Z2360 62),Z3471⟩,⟨⟨Z289,(R (R (R Z5154 u20 20) u84 84) u106 106),Z289,Z289⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,(R (R Z2608 u116 116) u122 122),Z3762⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5457 u91 91),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1937,Z7158,Z1937,Z1937⟩,(R u62 Z2792 62),Z4112⟩,⟨⟨(R u65 Z843 65),Z5699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2076,(R Z7525 u28 28),Z2076,Z2076⟩,(R u57 Z3021 57),Z4666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5061 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6754 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2423,Z3545⟩,⟨⟨(R u7 Z335 7),(R (R Z5178 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1813,Z6912,Z1813,Z1813⟩,Z2658,Z3837⟩,⟨⟨Z632,(R Z5494 u91 91),Z632,Z632⟩,⟨Z1973,(R Z7249 u28 28),Z1973,Z1973⟩,(R Z2847 u63 63),(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),Z5740,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2157 u44 44),(R Z7646 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6808 u28 28),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R (R Z2477 u44 44) u64 64),Z3642⟩,⟨⟨(R u71 Z367 71),(R Z5248 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1845,Z6976,Z1845,Z1845⟩,(R u52 Z2680 52),Z3878⟩,⟨⟨Z676,(R Z5530 u93 93),Z676,Z676⟩,⟨(R u71 Z2010 71),Z7308,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u52 Z2884 52),Z4244⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z5805,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2226,(R Z7756 u28 28),Z2226,Z2226⟩,Z3323,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4994,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z6245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2334,Z3388⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1729,Z6862,Z1729,Z1729⟩,(R u121 Z2548 121),Z3719⟩,⟨⟨Z447,Z5308,Z447,Z447⟩,⟨Z1903,Z7076,Z1903,Z1903⟩,(R Z2770 u125 125),(R Z4042 u76 76)⟩,⟨⟨(R Z782 u32 32),Z5682,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2057,(R Z7447 u28 28),Z2057,Z2057⟩,(R u121 Z2955 121),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5019 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6725,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2367 62),Z3491⟩,⟨⟨Z296,(R (R Z5160 u20 20) u84 84),Z296,Z296⟩,⟨Z1777,Z6893,Z1777,Z1777⟩,Z2613,Z3801⟩,⟨⟨Z548,(R (R Z5466 u91 91) u106 106),Z548,Z548⟩,⟨Z1950,Z7176,Z1950,Z1950⟩,(R u126 Z2807 126),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5705,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2081,Z7549,Z2081,Z2081⟩,(R u57 Z3034 57),Z4702⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5067 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1455,Z6759,Z1455,Z1455⟩,(R u127 Z2430 127),Z3572⟩,⟨⟨(R u7 Z339 7),(R (R Z5183 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1817,(R Z6922 u28 28),Z1817,Z1817⟩,(R Z2662 u116 116),Z3859⟩,⟨⟨(R Z650 u93 93),(R Z5501 u91 91),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1977,Z7266,Z1977,Z1977⟩,(R Z2851 u63 63),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5747,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2189,(R Z7691 u28 28),Z2189,Z2189⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z1669 1),Z6813,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u108 Z2487 108),Z3651⟩,⟨⟨Z386,Z5254,Z386,Z386⟩,⟨(R u108 Z1853 108),(R Z6996 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2725,(R Z3914 u91 91)⟩,⟨⟨Z696,(R Z5564 u93 93),Z696,Z696⟩,⟨(R u71 Z2018 71),Z7332,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2902 u64 64),(R Z4344 u91 91)⟩,⟨⟨Z1076,Z5825,Z1076,Z1076⟩,⟨(R u108 Z2273 108),Z7809,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3335,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),Z6379,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2345 u125 125),Z3425⟩,⟨⟨Z264,(R (R Z5143 u20 20) u84 84),Z264,Z264⟩,⟨Z1750,Z6868,Z1750,Z1750⟩,(R u52 Z2563 52),Z3738⟩,⟨⟨(R u90 Z472 90),(R (R Z5428 u91 91) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1920,Z7112,Z1920,Z1920⟩,(R u62 Z2777 62),(R Z4064 u91 91)⟩,⟨⟨(R u96 Z800 96),Z5687,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2068,Z7468,Z2068,Z2068⟩,(R u121 Z2962 121),Z4608⟩⟩,⟨⟨⟨Z35,Z5037,Z35,Z35⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6738 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u126 Z2384 126),Z3503⟩,⟨⟨(R u7 Z317 7),(R (R Z5167 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1790,Z6898,Z1790,Z1790⟩,Z2629,Z3821⟩,⟨⟨Z602,(R (R Z5471 u91 91) u106 106),Z602,Z602⟩,⟨Z1961,Z7196,Z1961,Z1961⟩,(R u126 Z2815 126),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5714 u106 106),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u57 Z2089 57),Z7572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1472,Z6780,Z1472,Z1472⟩,Z2438,Z3593⟩,⟨⟨(R u7 Z343 7),(R (R Z5188 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1822,Z6934,Z1822,Z1822⟩,(R u52 Z2667 52),Z3864⟩,⟨⟨Z654,(R (R Z5522 u93 93) u106 106),Z654,Z654⟩,⟨(R u7 Z1987 7),Z7273,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z5766 u106 106),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z7718,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R u95 Z3255 95) 127),(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5111 u20 20) u84 84) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u65 Z1694 65),Z6831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3689⟩,⟨⟨(R u1 Z398 1),Z5264,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u108 Z1862 108),Z7022,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2740,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z5584 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2023 71),(R Z7356 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2925 u116 116) u128 128),(R Z4359 u91 91)⟩,⟨⟨Z1080,Z5854,Z1080,Z1080⟩,(R u108 (R (R Z2292 u76 76) u106 106) 108),Z3352,(R (R Z4918 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5007,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1205 u20 20),Z6713,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u62 Z2351 62),Z3446⟩,⟨⟨Z270,(R (R (R Z5150 u20 20) u84 84) u106 106),Z270,Z270⟩,⟨Z1761,Z6884,Z1761,Z1761⟩,Z2592,Z3756⟩,⟨⟨Z503,(R Z5448 u91 91),Z503,Z503⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,(R u62 Z2786 62),Z4096⟩,⟨⟨(R u1 Z814 1),Z5694,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2072,Z7478,Z2072,Z2072⟩,(R u62 (R u57 Z2970 57) 62),Z4640⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5051,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1328 90),Z6743,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R Z2396 u106 106),Z3519⟩,⟨⟨(R u71 Z326 71),(R (R Z5172 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1799,Z6905,Z1799,Z1799⟩,Z2652,Z3829⟩,⟨⟨Z618,(R Z5485 u91 91),Z618,Z618⟩,⟨Z1966,Z7221,Z1966,Z1966⟩,Z2825,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u90 Z907 90),Z5733,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2125 121),Z7612,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u108 Z3107 108),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6787,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,Z2454,Z3613⟩,⟨⟨(R u71 Z363 71),(R Z5220 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u52 Z1830 52),Z6940,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u52 Z2672 52),Z3874⟩,⟨⟨Z663,(R Z5526 u93 93),Z663,Z663⟩,⟨(R u7 Z1995 7),(R Z7297 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z2865 127),Z4224⟩,⟨⟨Z1041,(R Z5772 u106 106),Z1041,Z1041⟩,⟨(R u108 Z2221 108),(R Z7748 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3318,(R Z4898 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u65 Z1701 65),(R Z6841 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2522 57),Z3696⟩,⟨⟨(R u65 Z422 65),Z5283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1879,Z7047,Z1879,Z1879⟩,Z2745,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u7 Z714 7),(R Z5663 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2038,Z7383,Z2038,Z2038⟩,(R (R Z2930 u116 116) u128 128),Z4491⟩,⟨⟨Z1114,Z5860,Z1114,Z1114⟩,Z2310,Z3372,(R Z4954 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19602 ok19602)
