import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 963864886311043116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 1035947768177016922) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638249640) (lf 1130514568956166192) (lf 15638249640) (lf 15638249640))) (node (node (lf 42334217805837) (lf 1143997876692123672) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 1080962874669400116) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698602707) (lf 1103500665089097736) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 7822122132367603810436) (lf 918820093004709916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309015) (lf 102262635036730) (lf 4228309015) (lf 4228309015)) (node (lf 1008925627905638552) (lf 1130534358286712852) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 1080956277062434856) (lf 14698373275) (lf 14698373275)) (node (lf 15235326147) (lf 8053932104) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 134705073340448) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457353) (lf 8560081973902582349860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 116555346771979) (lf 1597603) (lf 1597603)) (node (lf 100066833784994) (lf 819754093060210740) (lf 100066833784994) (lf 100066833784994)) (node (lf 5436448781) (lf 123153356243040) (lf 5436448781) (lf 5436448781)) (node (lf 827469) (lf 1130522266477199422) (lf 827469) (lf 827469))) (node (node (lf 385041) (lf 1008889886126374936) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 1035927976699035702) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 1103472078054785036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 1044909887320227848) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 1080949679992897564) (lf 14429659287) (lf 14429659287)) (node (lf 991287) (lf 1008908578226700346) (lf 991287) (lf 991287)) (node (lf 15101305051) (lf 1130514567211335702) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 1044916484389994516) (lf 3227927) (lf 3227927))) (node (node (lf 990878240020267148) (lf 963862685945610280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561924366530) (lf 1080976068808933452) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 1103490771363348516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7969876249829001691198) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 7895963151853741735960) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 98963160629300) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1144040757646000230) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 1103512763743715396) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 756690507358601244) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 963870382527004726) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571270) (lf 1103503963892465676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056379) (lf 666609712812425228) (lf 2056379) (lf 2056379))) (node (node (lf 18143619751945) (lf 6715425583125804515368) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 981896874993221704) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 1130500273828397082) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7231916392896497319958) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1035920281325846568) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121538) (lf 116556286427220) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805726941351) (lf 1103489671985922086) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 8560262135479863541828) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79790579942186610048679940) (lf 810731503863889944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 981883681927544884) (lf 128104447385737) (lf 128104447385737)) (node (lf 101553901350691461298454544) (lf 1103473177297993736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124957392) (lf 1130531063375659082) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86321931657363) (lf 9371756723147742019612) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550856883) (lf 1080963973644058678) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1103478675661520916) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 118757524684936) (lf 819747499211669544) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200551866551) (lf 117655797940296) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 134701583253536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 1044931877552914464) (lf 3359035) (lf 3359035))) (node (node (lf 55528357437477) (lf 837764095804915756) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 1080981565830103126) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1130511270018580522) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 819754091852234759) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 1008900881242652716) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 119854821359706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1103503966308384816) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017453136196747268) (lf 918817894920978456) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102266125508770) (lf 7822257256844736544822) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 1103509461182251016) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 5682227753418909384712) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309060) (lf 954848890023739420) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 918836586618650682) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 137998775877654) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7010456383720266088468) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 8043699242826365239336) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 954875279242330188) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 134706147213344) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 7969876236634862157862) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 123152416636939) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 819754095341912116) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 1080990361923141732) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 1130534361105285182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 9371954879332323426328) (lf 647215) (lf 647215)) (node (lf 96768634421388) (lf 918834386253217846) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 1130496974353940492) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7969849198544423469064) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 1080949679992946716) (lf 14429905047) (lf 14429905047)) (node (lf 991285) (lf 1080966172667314234) (lf 991285) (lf 991285)) (node (lf 15101305045) (lf 1130522263792844822) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7231979442191768993812) (lf 3162395) (lf 3162395))) (node (node (lf 1826971) (lf 8265123222106065813544) (lf 1826971) (lf 1826971)) (node (lf 954875284410613892) (lf 963886875201421396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118569510) (lf 1103496268921569316) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440987) (lf 8191327250706466537534) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 756688308335345688) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 918833286741590068) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 1144046255204139120) (lf 7449731147) (lf 7449731147)) (node (lf 16108085478) (lf 1130517868967493702) (lf 16108085478) (lf 16108085478))) (node (node (lf 10134659219) (lf 774704904525938716) (lf 10134659219) (lf 10134659219)) (node (lf 11879678120) (lf 8265123229802647207990) (lf 11879678120) (lf 11879678120)) (node (lf 9076798002144061472918) (lf 1130534357749841932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 2214797321) (lf 8043591156435308150824) (lf 2214797321) (lf 2214797321)) (node (lf 1126002723126591642) (lf 112158239719496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913288357932668993614) (lf 1130512368456482842) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211559) (lf 8560289131788860375062) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 1080956277599633448) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 116556286476372) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394278) (lf 1130514568285077542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359079) (lf 8560262136579375169606) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605869320014209030) (lf 819738703118647320) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 1008905280631341108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107839692) (lf 1103478674856214536) (lf 16107839692) (lf 16107839692)) (node (lf 132506722107568) (lf 1130525566220091472) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 117110136283283) (lf 819740900799725596) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 8855473083357955145782) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 7969687071156861091852) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 8264979106917989695528) (lf 50029725442067) (lf 50029725442067)) (node (lf 516145) (lf 119854821228616) (lf 516145) (lf 516145)) (node (lf 1585320401457315920) (lf 134702925594656) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 94565114118188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 9371981935014948159574) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227529) (lf 1130517867088445482) (lf 62129454227529) (lf 62129454227529)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1080958476085919788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14631403723) (lf 1035951066443448416) (lf 14631403723) (lf 14631403723)) (node (lf 13355938164155175485482) (lf 1130534360165761072) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 954846691000483864) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 837769593363054646) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 666607513789169672) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312274) (lf 981870487385358364) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1107989974220161174) (lf 8265105217603160948794) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224209946) (lf 1103475377260806166) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 747678904554356756) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635348) (lf 7896161319033439420456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 112157300392012) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1103475378200330276) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 7969876242132420296752) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 8264843990133075312664) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 837768493448773684) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 8053932132) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 1130514570298343492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 83570937643032) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 918834387595395126) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 1130511268005314572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 8560172030501967134728) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 1144000075715772444) (lf 13745439023113) (lf 13745439023113)) (node (lf 991257) (lf 8855473085556978401338) (lf 991257) (lf 991257)) (node (lf 14832803997) (lf 1130534358420930582) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 8191291198819703324692) (lf 3293467) (lf 3293467))) (node (node (lf 122058542629014) (lf 1008898682219397160) (lf 122058542629014) (lf 122058542629014)) (node (lf 98530627489893313900199942) (lf 981901274113589332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 1130525563267301412) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277151) (lf 7969885260326791331908) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 7895981166252251250712) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 8265096207105371308084) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 1103464381204840456) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 810733699665920028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 981884782378696758) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1130488178797658132) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563509310) (lf 7453151215494289850380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 8855247895680004816936) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341807) (lf 116554944118856) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862871) (lf 1130525562596212762) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162411) (lf 891797393312579610) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 810742498040643628) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 981902373625217110) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 1130525563401519142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211631) (lf 8781695132953935151192) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11275411588) (lf 9371783742546483036184) (lf 11275411588) (lf 11275411588)) (node (lf 32438747504683) (lf 98964100382772) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987))) (node (node (lf 99516071190661) (lf 9371765730346996776988) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 100063612059702) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 1130514567077117972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 891789696731185164) (lf 3350935) (lf 3350935))) (node (node (lf 10404368996933625331722) (lf 918826688061177896) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926021586976) (lf 123153356161096) (lf 175926021586976) (lf 175926021586976)) (node (lf 1585320401054597152) (lf 134703462531104) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227973) (lf 1044943972181000224) (lf 3227973) (lf 3227973))) (node (node (lf 99517413499043) (lf 918828889097732140) (lf 99517413499043) (lf 99517413499043)) (node (lf 99135754527523827993837576) (lf 1008926170010091610) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731139051561) (lf 1130531061228175402) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 1008908577555300359) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 1080958476085968940) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921925) (lf 1144037459110953056) (lf 44535388921925) (lf 44535388921925)) (node (lf 876589) (lf 1130514569895690302) (lf 876589) (lf 876589))) (node (node (lf 112161730035853) (lf 963853891194765336) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390292645) (lf 954863182198407222) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237781) (lf 1103466580496564236) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1008892085149630492) (lf 10268893331) (lf 10268893331)) (node (lf 450613) (lf 981886980462428218) (lf 450613) (lf 450613)) (node (lf 9224371956933029675210) (lf 1130507970141470742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 891794094777696276) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 954855488033030184) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1035940072535146572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1103486373316771876) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 8560262124484747264048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 702645112806801432) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 981883680853655604) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 139646433427556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324271) (lf 1130522266879852612) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957257) (lf 6641584557038233780252) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 954863183674900534) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 1130514566540247052) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 8560226073697495678984) (lf 8121032793) (lf 8121032793))) (node (node (lf 48930482233367) (lf 8043555127638289121320) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814563866) (lf 102262635315258) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 855766396733489174) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 92366091092008) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 1008922872817385556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 1130534359360454692) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 8191291225207982391364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271621) (lf 810731500642664472) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289447) (lf 963869283015376948) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192777) (lf 134699301470216) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 1130517869235929162) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 8264952078723155656732) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 1008906380142968886) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1130493676355878932) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555359906676926) (lf 8559955859918876213260) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84122707067016) (lf 7896026211044618059816) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823216705591) (lf 1008923970718318664) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 134701180551200) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 8560172040397571784730) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 819749698234925100) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1008923972329013334) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 1130534359494672422) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 221195) (lf 83569595187224) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9371981916323250487348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 1103492968507588616) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1130531064315183192) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 9371783744745506291740) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 1144014369366933558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 1103503964429336596) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 12550643867) (lf 1008898681950765096) (lf 12550643867) (lf 12550643867)) (node (lf 5033746499) (lf 8053882952) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 134704133701664) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260743) (lf 1044957166320730144) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499013) (lf 8043744281021662281772) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 1035947767908565082) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500509225) (lf 1103489672657010736) (lf 66527500509225) (lf 66527500509225)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 810742502202318980) (lf 9371909854331165917228) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99739700883462732043010058) (lf 1035947769116541018) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582760) (lf 1103496269726875696) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 80999653353768227677749252) (lf 8265060162915189489688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266125508770) (lf 1144013269855305780) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134467) (lf 1130522262853320712) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1103512766159634536) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309074) (lf 918820093944234012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691307031) (lf 8486421110491804434490) (lf 3691307031) (lf 3691307031)) (node (lf 119311374647448) (lf 1103466581167652886) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195149) (lf 8560289126291302236172) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 92367030386728) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 139646433312840) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844560) (lf 138003608223776) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162443) (lf 8560199067492894195748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106663500726404) (lf 1008923970718318603) (lf 106663500726404) (lf 106663500726404)) (node (lf 126455112851618) (lf 7822239241346715402292) (lf 126455112851618) (lf 126455112851618)) (node (lf 114912724082885) (lf 1144037459111002208) (lf 114912724082885) (lf 114912724082885)) (node (lf 827437) (lf 1130525565012131902) (lf 827437) (lf 827437))) (node (node (lf 647185) (lf 1008889886529028120) (lf 647185) (lf 647185)) (node (lf 96768634470564) (lf 100062672257078) (lf 96768634470564) (lf 96768634470564)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 7231979435594699227144) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 85769960849436) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623145) (lf 9371954898024021098554) (lf 8120623145) (lf 8120623145)) (node (lf 14832853205) (lf 1103496267982045206) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1071938082556870676) (lf 3277079) (lf 3277079))) (node (node (lf 120956816359564) (lf 963862686348263464) (lf 120956816359564) (lf 120956816359564)) (node (lf 954875284410613892) (lf 9372026965513663807564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 1130512369127571492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 7674737351848366751806) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 8264898033328603856920) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 1080962874132201524) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 131949449314410) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 1130534361507938372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 8486466144289054965814) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 1130525561656688652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 2214797333) (lf 810740296735686696) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 112156897542216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451407) (lf 1130507970409906202) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 8560081966206000955414) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 1080956277062713384) (lf 2885984291) (lf 2885984291)) (node (lf 15436792007) (lf 1144030862041186388) (lf 15436792007) (lf 15436792007)) (node (lf 131407143297191) (lf 1130511269750145062) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 8781650085962545086532) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 6863008534118911098904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289417) (lf 981883682867068980) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353741) (lf 1130494775062216712) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124957360) (lf 1130534361910591562) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 99516071190675) (lf 6863008536317934354460) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 100063612010550) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1130500273425743892) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 7231817308207136849932) (lf 3219847) (lf 3219847))) (node (node (lf 118757524668552) (lf 9371765736944066543656) (lf 118757524668552) (lf 118757524668552)) (node (lf 17114325179) (lf 1008926169741606984) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 138000118136864) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 972881979022753824) (lf 3391803) (lf 3391803))) (node (node (lf 55528894308389) (lf 954857684640268332) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 117655798054998) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 1130512369530224682) (lf 66527500754985) (lf 66527500754985)) (lf 3539315)))) (node (node (node (node (lf 286731) (lf 819754091852234763) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 1008900881645305900) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 1144034160576118874) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960491) (lf 1130525564072607792) (lf 7449960491) (lf 7449960491))) (node (node (lf 95118293049477) (lf 7896161310237346398232) (lf 95118293049477) (lf 95118293049477)) (node (lf 12483649698) (lf 8043618185729653817398) (lf 12483649698) (lf 12483649698)) (node (lf 1744981) (lf 1130531058946473992) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 630578716770140168) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 954848890963263516) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9371864826031473524794) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103472078725873686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 918826689671823400) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 963882478497087564) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 138004682096672) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 8560262118987189125158) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 8053932043) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8855256909476329340980) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 126451891093604) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 1103490773510832196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961593105863934033926) (lf 1035911484024848408) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3288719403) (lf 8486421108292781178934) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 1130500272888872972) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198226) (lf 85769960898588) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120606761) (lf 102262635266106) (lf 8120606761) (lf 8120606761)) (node (lf 15101305037) (lf 1130525562327777302) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8560145015501272629268) (lf 3195163) (lf 3195163))) (node (node (lf 1564823) (lf 981877084455125032) (lf 1564823) (lf 1564823)) (node (lf 116561924366468) (lf 963886875604074580) (lf 116561924366468) (lf 116561924366468)) (node (lf 128108608643271) (lf 1130517866685792292) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 8560262132181328658494) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 9371702677753190219800) (lf 13221798021) (lf 13221798021)) (node (lf 7046832169) (lf 918833287144243252) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (node (lf 17047617775) (lf 1103500669249847366) (lf 17047617775) (lf 17047617775))) (node (node (lf 10403094675) (lf 774704904928591900) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011240) (lf 981884781036519478) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798001593970114710) (lf 1103464382010146836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 8264952085320225423400) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 1144026463994478664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577635406) (lf 1130514567479771162) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227943) (lf 8781695096670051434518) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 1144006672785539112) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1144030862041235540) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 1103496269055787046) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408231) (lf 8781695123058330501190) (lf 3408231) (lf 3408231)))) (node (node (node (lf 92919001325701) (lf 9371765728147973521432) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957384) (lf 1035926877187637300) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16107962577) (lf 1130500272620437512) (lf 16107962577) (lf 16107962577)) (node (lf 974947) (lf 1103509466014089296) (lf 974947) (lf 974947))) (node (node (lf 86321931657349) (lf 8486322014807327686684) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187621) (lf 1035927977907241014) (lf 3557187621) (lf 3557187621)) (node (lf 48933972287513) (lf 1130511268542185492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3285391) (lf 8191048000041778364428) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 837761896379007016) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 1144034160575987784) (lf 516129) (lf 516129)) (node (lf 1585320401457315872) (lf 138001460477984) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 999906875724562464) (lf 3522881) (lf 3522881))) (node (node (lf 88255274378863047984037892) (lf 1080958476085690412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 117655798104150) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227497) (lf 1130522265135022122) (lf 62129454227497) (lf 62129454227497)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 1144014369366392843) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 94566053871660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119860459299010) (lf 123152416669792) (lf 119860459299010) (lf 119860459299010)) (node (lf 925803) (lf 1103489673596534846) (lf 925803) (lf 925803))) (node (node (lf 94568470126724) (lf 954846691940007960) (lf 94568470126724) (lf 94568470126724)) (node (lf 24741897609229) (lf 8855274924974350483510) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 1130484879725854732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9224480056518695862450) (lf 7969660047360073564168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 8486484144393913319452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986125593821334) (lf 963872581550260282) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558295504352788506) (lf 1130496975025029142) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 792714901499150356) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 8265096200508301541416) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 1080976068271964236) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1130496975964553252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 8560172052492199690288) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 702645111464624152) (lf 4630618117) (lf 4630618117)) (node (lf 3288670247) (lf 837768493851426868) (lf 3288670247) (lf 3288670247)) (node (lf 990906280989769924) (lf 139646433312868) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324327) (lf 1103496271069052996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 1143997876692402200) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9371864823832450269238) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1103490769752735756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 774711499716657192) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1035930176930496570) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 134700509429786) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8191327227616722354196) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 1008898682622050344) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 981901275053113428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1103509463061299236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 774702705502683160) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 954862083760619572) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1130485978969063432) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211049) (lf 1103512763877933126) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 7822230220953321111580) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 9371927874227233570870) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 134700106776596) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 7674512144379207122956) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119307280507029) (lf 810740299956912168) (lf 119307280507029) (lf 119307280507029)) (node (lf 8523341883) (lf 116555346772040) (lf 8523341883) (lf 8523341883)) (node (lf 15101321431) (lf 1103509462390210586) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 999883785980084250) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 810742498980167724) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 981902374564741206) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1103509463195516966) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 8781695136252470034526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92369178402948) (lf 954846689523990552) (lf 92369178402948) (lf 92369178402948)) (node (lf 58827026571307) (lf 1144013269855141940) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933443) (lf 1130511267736879112) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 1103503968992739416) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108257235077) (lf 7527109337371195686940) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 1144014369366818870) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 1103496267847827476) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 999876089398689804) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930954) (lf 954855485617012776) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1597507) (lf 126450683117640) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 138001997414432) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 1044946171204288544) (lf 3162439) (lf 3162439))) (node (node (lf 99517413531813) (lf 954857685714108460) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 1008926170412744794) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1130534359763107882) (lf 66528037642313) (lf 66528037642313)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 102261695397895) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 94566053920812) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921869) (lf 1035951067651424352) (lf 44535388921869) (lf 44535388921869)) (node (lf 925797) (lf 1103496270666399806) (lf 925797) (lf 925797))) (node (node (lf 918828892453707908) (lf 9371909843336049639448) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292621) (lf 963870381587365942) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 693629111553441800) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615582834835) (lf 1008892085552283676) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623157) (lf 8855419042361449857082) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956933029675162) (lf 1103489670912180246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 936830091722489876) (lf 3227925) (lf 3227925))) (node (node (lf 121506572181645) (lf 9371900844932887904296) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 9371981929517390020684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1130507971080994852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 8781650074967428808752) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 6641584554839210524696) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 1008905279020531764) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989720716) (lf 126451891126374) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438291535) (lf 1103503967650562116) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288604689) (lf 756690504137375772) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 954863184614424630) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 1103496267310956556) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264484952) (lf 8560262102494514708488) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1677910025) (lf 774711501595705384) (lf 1677910025) (lf 1677910025)) (node (lf 1414162721943142426) (lf 1144016568390074426) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130494776270176282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 882787994900365334) (lf 3178785) (lf 3178785))) (node (node (lf 6509830161) (lf 1080956277062664232) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1035944469373681748) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1130496976098770982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440993) (lf 8560226106682844512324) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134925950981) (lf 7822230218754297856024) (lf 40134925950981) (lf 40134925950981)) (node (lf 128104447402121) (lf 963869283418030132) (lf 128104447402121) (lf 128104447402121)) (node (lf 101553310987325458780586000) (lf 137997836353544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 1130522267282505802) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 810733701544968220) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 9371954895824997842998) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 1103473178103300116) (lf 53332287348761) (lf 53332287348761)) (node (lf 9408965512754617893054) (lf 8781316788803793485836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972861642219094152) (lf 8264961092519480180776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 117654455763016) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 137999715434528) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 999889283538255904) (lf 3178801) (lf 3178801))) (node (node (lf 55528088969251) (lf 9371765739143089799212) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852101) (lf 9371954913417183887446) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 1130500274902138922) (lf 57731273498665) (lf 57731273498665)) (lf 3359091))) (node (node (node (lf 352267) (lf 1035911484024619032) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1080962874132480052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1103512765085892696) (lf 2007251) (lf 2007251))) (node (node (lf 117110136348821) (lf 85768618442780) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 981886979388538938) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509721) (lf 1130525562193559572) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 8560054939110678544396) (lf 3260681) (lf 3260681))) (node (node (lf 14698127515) (lf 92365688209448) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 139646433263688) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 138002668584992) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293511) (lf 1071978764487606304) (lf 3293511) (lf 3293511))) (node (node (lf 810742502202319010) (lf 8265105209906579554348) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829040083011) (lf 119853881786458) (lf 58829040083011) (lf 58829040083011)) (node (lf 132506789404841) (lf 1130511270421233712) (lf 132506789404841) (lf 132506789404841)) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 85769020735499) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 981879283478380588) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9371981937213971415130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108036264) (lf 1130517867491098672) (lf 16108036264) (lf 16108036264))) (node (node (lf 81000833945388945089052676) (lf 918817893578801176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11544125602) (lf 837769591081353270) (lf 11544125602) (lf 11544125602)) (node (lf 14430134419) (lf 1103503963624030216) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1130534363923857512) (lf 2023603) (lf 2023603))) (node (node (lf 7822230218758660702340) (lf 9371864809538799108124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 918836585679126586) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687640) (lf 1130488178931875862) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 675621310113693716) (lf 3244301) (lf 3244301))) (node (node (lf 981886983818403986) (lf 1144006672785145896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 131949449314376) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 134705744511008) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 8560226089090658467876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 119853881704455) (lf 1089541) (lf 1089541)) (node (lf 126456052383911) (lf 7896026217641687826484) (lf 126456052383911) (lf 126456052383911)) (node (lf 121510062301387) (lf 1144037459111116896) (lf 121510062301387) (lf 121510062301387)) (node (lf 630829) (lf 1103509464806129726) (lf 630829) (lf 630829))) (node (node (lf 385035) (lf 8855446045267516456984) (lf 385035) (lf 385035)) (node (lf 96768634470540) (lf 1080963973643829302) (lf 96768634470540) (lf 96768634470540)) (node (lf 9003002018649834291348) (lf 1103473177566429196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 7305766411889671651336) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159251) (lf 1035913684256079900) (lf 12282159251) (lf 12282159251)) (node (lf 434217) (lf 1035930175722520634) (lf 434217) (lf 434217)) (node (lf 14832853197) (lf 1130517865746268182) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 8560027921910960783380) (lf 3293463) (lf 3293463))) (node (node (lf 1269911) (lf 963862687287787560) (lf 1269911) (lf 1269911)) (node (lf 112163408068740) (lf 1144026463994839116) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 1103492970386636836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 7969885257028256448574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 756688306993168408) (lf 13221601413) (lf 13221601413)) (node (lf 7046766629) (lf 98964100153396) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 1144046255204073578) (lf 5302214727) (lf 5302214727)) (node (lf 139654084813030) (lf 1130514570432561222) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1812111379) (lf 7895981168451274506268) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 963870382929657910) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 1103509461450686476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007261) (lf 6124985642184786214924) (lf 2007261) (lf 2007261))) (node (node (lf 1677893641) (lf 7822230227550390878248) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 1035940071326974024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393756520526) (lf 1103489671180615706) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195173) (lf 7969876227838769135638) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 92367030665256) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 1035944470581657684) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805189808295) (lf 1103490771497566246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7969930297422576746566) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 819738701776470040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 1008905279289163828) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131956429430988) (lf 1103475376321282056) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507124760752) (lf 1103500669920936016) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108257235091) (lf 7527091322972686172188) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 1144014369366769718) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1103486372243030036) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 837761894499958824) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 119853479051336) (lf 17114325175) (lf 17114325175)) (node (lf 53332689952801) (lf 134701985955872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 999903577189629984) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 94564711465004) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1035945569153761366) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 1130514568553513002) (lf 57731273269289) (lf 57731273269289)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 1008905279020367883) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1035922479141126188) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860459299010) (lf 1080983765390327898) (lf 119860459299010) (lf 119860459299010)) (node (lf 7181262891) (lf 1103509463866605616) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093893) (lf 8265096191712208519192) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 837769592960401462) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 1103512759717183496) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 963856089278496796) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855784546461073558) (lf 954865382698156090) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275530) (lf 1130493676490096662) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 918826690074476584) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 981896877006602316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 126459072495778) (lf 1103473179177041956) (lf 126459072495778) (lf 126459072495778)) (node (lf 3244369) (lf 8560081977201117233194) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 139646433312779) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 819754096281436212) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 1144040757645852772) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929871) (lf 1130512371275055172) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 1080947480969642008) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 918834386655871030) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 1130507969470382092) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1144000075715657756) (lf 1253401) (lf 1253401)) (node (lf 335897) (lf 1144016568390025274) (lf 335897) (lf 335897)) (node (lf 15101304989) (lf 1103509462121775126) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7969876226739257507860) (lf 3244315) (lf 3244315))) (node (node (lf 1826967) (lf 981877084857778216) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 963886876543598676) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 1103500666968145956) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 8781695118660283990078) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7231862348606289805445) (lf 774702703623634968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 918833288083767348) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 139654084813030) (lf 1130525565549002822) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 16107577516) (lf 8486484158687564480566) (lf 16107577516) (lf 16107577516)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 7231790286609372577804) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959257) (lf 810740298614734888) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 963886874261880904) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1130517866014703642) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 855768595756744730) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 6715425585324827770924) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1080980466855444564) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 1130517866820010022) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 8191327260602071187536) (lf 3457383) (lf 3457383)))) (node (node (node (lf 92369178402948) (lf 7896044216647034552344) (lf 92369178402948) (lf 92369178402948)) (node (lf 1044931881915941000) (lf 98963160858676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1130531063778312272) (lf 974899) (lf 974899))) (node (node (lf 99516339658901) (lf 819740901202378780) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 9371981917422762115126) (lf 3557187605) (lf 3557187605)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 855760899175350284) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 837761896781660200) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228259873) (lf 123152013983816) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401457250336) (lf 134703328296992) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 1044942872669356064) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 94566053642284) (lf 95119098552483) (lf 95119098552483)) (node (lf 57730333745161) (lf 1144031961552863318) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 1130525563669954602) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836583665713159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1144008871808630828) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14631395522) (lf 1080987063388242016) (lf 14631395522) (lf 14631395522)) (node (lf 876645) (lf 1130511271360757822) (lf 876645) (lf 876645))) (node (node (lf 112160656171140) (lf 8043744270026546003992) (lf 112160656171140) (lf 112160656171140)) (node (lf 3020251173) (lf 837769594302578742) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522515988) (lf 1103464381473275916) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007253) (lf 675614713043927048) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044238889312262) (lf 981870487788011548) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220062870) (lf 8265123232001670463546) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 1103478675795738646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 855765297221861396) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 954855486690852904) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 112158239916108) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 1103478676735262756) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 7674755358550294872112) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 702645111867277336) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 954862082686779444) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 131949449314404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076833871) (lf 1130517868833275972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 1080947481506611224) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8265096208204882935862) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1130512367516958732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 7969885227341442498568) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 7822194198753371848744) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 9371981919621785370682) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 137999044313114) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391773) (lf 8560289130689348747284) (lf 3391773) (lf 3391773))) (node (node (lf 53328528777241) (lf 1008898683561574440) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 1008922871475208276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 1130531060825522212) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342687) (lf 8560199085085080240196) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 774702706844860440) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 954862084163272756) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 1103466580228128776) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 7896017197248293535772) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 1008906378800791606) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 137998641659924) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678910) (lf 7969660049559096819724) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 119307280507017) (lf 9371756729744811786280) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309039) (lf 116556286296136) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130531060154433562) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 7969849208440028119066) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 819749696892747820) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 9371927891819419615318) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1130531060959739942) (lf 62129454243941) (lf 62129454243941)) (lf 3309935))) (node (node (node (lf 11275534473) (lf 963853888912949272) (lf 11275534473) (lf 11275534473)) (node (lf 58827831877675) (lf 1035926877456089140) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 1103490769484300296) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 1130525566756962392) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 8043618171436002656284) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751396) (lf 1080963974181027894) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426767385) (lf 1130517865612050452) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 1044912086343483404) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426299748362) (lf 963862685005971496) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4765294659) (lf 7114358856) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 134703730999328) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 1044949469739221024) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552453) (lf 954857686116761644) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 1008926171352268890) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1103486374122078256) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 112158239719431) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1144008871808679980) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 9371981940512506298464) (lf 42336231399437) (lf 42336231399437)) (node (lf 925773) (lf 1130517868430622782) (lf 925773) (lf 925773))) (node (node (lf 139275) (lf 8265123213309972791320) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1008906378532159542) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 134699569905676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 855758700152094728) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 1035913683048103964) (lf 118207768879251) (lf 118207768879251)) (node (lf 450601) (lf 981886981401952314) (lf 450601) (lf 450601)) (node (lf 9224362949183415074970) (lf 1130511268676403222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 972858889278324756) (lf 3162391) (lf 3162391))) (node (node (lf 120956816408724) (lf 8043744278822639026216) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289283) (lf 1080976068272013388) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1103489671851704356) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 7305793463174249873470) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 756688305114120216) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 98962757976116) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 1144040757645885542) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 1130525565414785092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088337) (lf 8264898035527627112476) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9371900852629469298742) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415303) (lf 1130517865075179532) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 5534689831825006821388) (lf 2089211) (lf 2089211))) (node (node (lf 48929945346057) (lf 774711501998358568) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 1080966173204283450) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 1103475377529241626) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 972859988789952534) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164750401552) (lf 92367030616104) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14362927298) (lf 116555346903124) (lf 14362927298) (lf 14362927298)) (node (lf 131407143526567) (lf 1130500274633703462) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 8781587035567761784900) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 810731502521712664) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121808009) (lf 963869284357554228) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901283135817486237712) (lf 1103472077786349576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1130525565817438282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122309) (lf 810733701947621404) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 1035927976699265078) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 1130494775867523092) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 5682272791614206427148) (lf 3162371) (lf 3162371))) (node (node (lf 118757524684948) (lf 819747497869492264) (lf 118757524684948) (lf 118757524684948)) (node (lf 11732696719070832541742) (lf 1035945568885194824) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1144037465621479638) (lf 134701314785312) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211569) (lf 1044925280483049504) (lf 3211569) (lf 3211569))) (node (node (lf 55528894275619) (lf 837764093523214380) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 1035945568885309526) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343)) (lf 3391859))) (node (node (node (lf 614411) (lf 1080947480969412632) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 98964100431924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 1103496267042521096) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 1103509466953613406) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283269) (lf 85769021095964) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 102261292859450) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 1103509461987557396) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 8560081960708442816524) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 1035920280117641256) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 1080990361923141704) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 134704670638112) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 1071984262045827104) (lf 3342663) (lf 3342663))) (node (node (lf 774711505958748292) (lf 963864884968865836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979623499) (lf 1080983764853358682) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108036326) (lf 1103490772168654896) (lf 16108036326) (lf 16108036326)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 981879282806915079) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 981879283881033772) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385855918090) (lf 1080983764853407834) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960547) (lf 1103500667773452336) (lf 7449960547) (lf 7449960547))) (node (node (lf 81000834017446539126980612) (lf 8855355973274968883224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12483657899) (lf 7527109351664846848054) (lf 12483657899) (lf 12483657899)) (node (lf 14698569923) (lf 1130525561388253192) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 5460866824533992112136) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957683957892) (lf 954848889621086236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 8855355991966666555450) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 134700240994326) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260685) (lf 8559964871516177481748) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 7822338313941447966760) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 139646433427528) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 138004279394336) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 8781587017975575740452) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 119853881704459) (lf 872488965) (lf 872488965)) (node (lf 126456052375714) (lf 819754094939258932) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082829) (lf 126450951569508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1130531062570352702) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 1008889887468552216) (lf 647179) (lf 647179)) (node (lf 95119165653132) (lf 100063611781174) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 9371981903129110954012) (lf 118209782145171) (lf 118209782145171)) (node (lf 434201) (lf 102261695742010) (lf 434201) (lf 434201)) (node (lf 14832853149) (lf 1103500666028621846) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 8560081965106489327636) (lf 3326231) (lf 3326231))) (node (node (lf 1564827) (lf 9371909852132142661672) (lf 1564827) (lf 1564827)) (node (lf 116561454579844) (lf 8265105231896812109908) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214755541699262988326) (lf 1130514568150859812) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 7969930293024530235454) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 756688307395821592) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 1144013269854912564) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 139646433427562) (lf 6375989323) (lf 6375989323)) (node (lf 139654084813030) (lf 1103496271203270726) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 963870383869182006) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1103512759985618956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16779215068) (lf 6272559594774731063308) (lf 16779215068) (lf 16779215068))) (node (node (lf 5972893717) (lf 7896017203845363302440) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 112157300195400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12913288357932669026382) (lf 1130511268944838682) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 8560172038198548529174) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 1144006672785424424) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1080980466318524500) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 1130512369261789222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 8191327255104513048646) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605869319544422404) (lf 819738702179123224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044931881915957412) (lf 1008905279691817012) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15034097868) (lf 1130496974085505032) (lf 15034097868) (lf 15034097868)) (node (lf 1085498367650955440) (lf 1130522267685158992) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 99516339626131) (lf 8043600157037493141532) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1035927976967716918) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1130507970007253012) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 7674539165976971395084) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 8043618178033072422952) (lf 32437539397651) (lf 32437539397651)) (node (lf 139650796044470) (lf 119853881704520) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332287299617) (lf 138000520839200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 936856480001851424) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275589) (lf 1035922479140896812) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333810761) (lf 1035945570093285462) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642341) (lf 1103496269324222506) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 98963160465415) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 94565114347564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13691871426) (lf 1144034160576233562) (lf 13691871426) (lf 13691871426)) (node (lf 61030076604459) (lf 1130531061630828592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 954846690597830680) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8486340043499488362550) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 963856090218020892) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974220161190) (lf 9371900854828492554298) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275482) (lf 1130494776001740822) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 738671705165398036) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 918826691014000680) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1035940071327170636) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 1130494776941264932) (lf 6778806341) (lf 6778806341)) (node (lf 3342673) (lf 7969885246033140170794) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 6715317487938654404632) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 9371765743541136310324) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 131948912394340) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 1103492972534120516) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 83570937593880) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8855355989767643299894) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 1103489670241091596) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 7969876220142187741192) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143619768341) (lf 1080949680529866780) (lf 18143619768341) (lf 18143619768341)) (node (lf 991273) (lf 1035930175990972474) (lf 991273) (lf 991273)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7969930269934786052116) (lf 3277083) (lf 3277083))) (node (node (lf 1827007) (lf 981877085797302312) (lf 1827007) (lf 1827007)) (node (lf 56630687899719) (lf 981901273710936148) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1103503965503078436) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162463) (lf 7674737355146901635140) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 7822194189957278826520) (lf 73735) (lf 73735)) (node (lf 7046766601) (lf 7896161325630509187124) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 1103463281693196296) (lf 7449862223) (lf 7449862223)) (node (lf 17047609574) (lf 1103509465343000646) (lf 17047609574) (lf 17047609574))) (node (node (lf 14161191059) (lf 6862999529118679597084) (lf 14161191059) (lf 14161191059)) (node (lf 16107577512) (lf 981884781439172662) (lf 16107577512) (lf 16107577512)) (node (lf 53332287348821) (lf 1103466581033435156) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 7305577262904345001996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893705) (lf 810740299017388072) (lf 5972893705) (lf 5972893705)) (node (lf 4228341815) (lf 1008922871206674504) (lf 4228341815) (lf 4228341815)) (node (lf 15101321435) (lf 1130522264061280282) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 882790193923620890) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 810742497637990444) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 981902373222563926) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1103500667102363686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457387) (lf 8560262142076933308496) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10201669764) (lf 837753100688637976) (lf 10201669764) (lf 10201669764)) (node (lf 1400875) (lf 1080962874132430900) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 1103512764549021776) (lf 811091) (lf 811091))) (node (node (lf 117108525703317) (lf 819740902141902876) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 1080963973644107830) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 1130512368053829652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 882782497342226444) (lf 3318163) (lf 3318163))) (node (node (lf 10404224881745549475850) (lf 837761897721184296) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 401441) (lf 123152416637000) (lf 401441) (lf 401441)) (node (lf 12986944728738332016672) (lf 138001863180320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178821) (lf 1071964470836232224) (lf 3178821) (lf 3178821))) (node (node (lf 99517145063587) (lf 918828888695078956) (lf 99517145063587) (lf 99517145063587)) (node (lf 99135754527527676485877828) (lf 1144031961552978006) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738601) (lf 1103509463463952426) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 981886979388424199) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1035922480349102124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 123153356193888) (lf 1679437) (lf 1679437)) (node (lf 876621) (lf 1130512370872401982) (lf 876621) (lf 876621))) (node (node (lf 112161729912964) (lf 8265105198911463276568) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055082509) (lf 9371783759039157452854) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 1130485979237498892) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007221) (lf 7010438362724686807048) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044238822162438) (lf 9371927859933582409756) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 8486484160886587736122) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1130500273559961622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 882786895388737556) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 954855487093506088) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 8855473095452583051340) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 1130500274499485732) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 8781587024572645507120) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 8855139800492854706200) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 963869282075738164) (lf 57727649128487) (lf 57727649128487)) (node (lf 990906280989769868) (lf 1144046255204073572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438324303) (lf 1103500669115629636) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 6346436651858344083484) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 954863183272247350) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 1103492968776024076) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969930263337716285448) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797335) (lf 7895981175048344272936) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371814629402) (lf 1080966172667363386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1103472078994309146) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8781695095570539806740) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 1035920280117870632) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 1008922871877861460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 1103512761596231716) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375457) (lf 7969930296323065118788) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 6715425574329711493144) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 954862085102796852) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843418185) (lf 1130488177992351752) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1103496271471706186) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 8043591149838238384156) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 1008906379203444790) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 1103472078591655956) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443547838) (lf 8191020978444014092300) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119307280490633) (lf 6863008542915004121128) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341879) (lf 981902372551442504) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612375) (lf 1130534358689366042) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260715) (lf 7969876230037792391194) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1008923971389489238) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 1103512761730449446) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 106507) (lf 1008889885857742872) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 1035926878395613236) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 1130512367248523272) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1103509466550960216) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626117) (lf 837755299711893532) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566751380) (lf 9372026953419035902006) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 1103500665894404116) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 1071933684510359564) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 981877083783888936) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 131948912345160) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 138002265882656) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 1044953867785797664) (lf 3227975) (lf 3227975))) (node (node (lf 99517145063557) (lf 954857687056285740) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 9371954915616207143002) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 1130507971886301232) (lf 62129453998121) (lf 62129453998121)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 112158239719435) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1080958476622889004) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1080987063388291168) (lf 44535388872717) (lf 44535388872717)) (node (lf 925741) (lf 1103500668712976446) (lf 925741) (lf 925741))) (node (node (lf 139271) (lf 9371927857734559154200) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 100062269603894) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 137998104789004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 972852292208558088) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 85769021325340) (lf 12282175639) (lf 12282175639)) (node (lf 450585) (lf 9371927876426256826426) (lf 450585) (lf 450585)) (node (lf 9224371956382669815962) (lf 1130512368188047382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 999880487445200916) (lf 3211543) (lf 3211543))) (node (node (lf 120956816408716) (lf 8265105207707556298792) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 112158239965260) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 1130511269615927332) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7674728344649111994430) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 7527028270378879615000) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 1035926877187407924) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1080990362460094566) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1103509465208782916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 756690506016423964) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1103500665357533196) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 9371720700947792756776) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1144016568390189114) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1130496975293464602) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244321) (lf 8560027923010472411158) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1144006672785375272) (lf 1335331) (lf 1335331)) (node (lf 15436669122) (lf 1080980466318475348) (lf 15436669122) (lf 15436669122)) (node (lf 127008828350631) (lf 1130507971215212582) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 810731502924365848) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 981883681524891700) (lf 128104984289445) (lf 128104984289445)) (node (lf 101553901350691461298487312) (lf 1130493675550572552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789224625) (lf 1103509465611436106) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83417800140907063963435012) (lf 810733702887145500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 100062672486454) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 1130496974890811412) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 693631310576697356) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 819747498272145448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 117654858416200) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 137999849668640) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1071946878649925664) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 8043618180232095678508) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 117654858530902) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 1103489672254357546) (lf 62129454243913) (lf 62129454243913)) (lf 3424627))) (node (node (node (lf 1155085) (lf 83570937364504) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1144013269855191092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 1130517864806744072) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 1130531064717836382) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 85769960620060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309031) (lf 102261695512634) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 1103512760522489876) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326217) (lf 7969849200743446724620) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 92366090862632) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 126451891093576) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 138003205521440) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408201) (lf 8560054952304818077732) (lf 3408201) (lf 3408201))) (node (node (lf 810740302977712260) (lf 963864885371519020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979639883) (lf 119854821310554) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582760) (lf 1130512369932877872) (lf 131957033582760) (lf 131957033582760)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p32088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c2098d9f056e01ec0d381ab035e0a8c35f809f1ace350468b8e0b089e42046358039012e024c0c3813720d202f47028427085e38046fd860f0a1626b45fd825b0b26383a834c05120d14206028802b016a04d483dc061118f02ac46386f4813f080c2098d9f0386069c0d581af05460a3c04f86c10d7a0d9c17e907a813f1afc04f80bb017e1b8c6bd905d1aed41ee15b807b0d7e0dbc69a8d091b06031c028844f0dc602ac6bb870f20121b9c6b98721095e045a6cfc1a7035606bc36086bd1bb634fc6898ded1ac60ac403c80c700a2113c05d80ab0e1e1b9c390907b06cd1b8e15b807b0d7e11243078a0704f61d4c371870d015602ec69a850b1b0525a611f824318d51bae6cf8c5f079a368a209c6c10e85080e36086eb040641fc209878785461d0e0e6828a88271b0435e8367210241fc6c582031b720bf41858d3100a204dc841810d0e3a1b7c37a841304ae323c01580b500c1104e375828d0f0e080c6dc829b1be6070c83f908105fa0c2c69880511b1604dc841810d0e3a1b7c3a190890e3e1b8c370807b12d239c48438413005601c464744138d7e00541b984131cc60ddc1d28e42a113009402081e905de3402843c1c300f610bc2138e431cc600dc1bb801492d30bf483f830b1a6201446c581372106043439086e70e1e42043758787053637cc03d86c30d82114405e81af1d0215fc8288565015626cc13b8968a10b16641dc5083818e069c6ab5081840636e43c38229048641ac647507f8d821af40d59045a08a0d9a83ec2fd06cd41ee17e81370219080e6c587870dd60a7c1014807900e1d1a83bc25300e1419e3fa87468f0f332437590751b1602bc03b86c320ee37cc1538787035e06ac0d38e811a62355c0cf818b20ce04b409a812f20f5419e063805120a21af483380ab05663764128822105fa043438e871f0dbe1b8c39d872b037a05c40b7853b04ee24b283dcd01191e011c806478799921bac6c581a71aae062c83b8df3054e071c6ec82b300a6008405780770d7e06bc0d584151d0234c47319051018e142c3c350798fee1caa83bccc90dd641d46c580af00ee0a3436086bf05320a2c6dc80210062069c6ab818b01061c0436f8729035e06ac20a8e811a62398c063850b02e141d636082a520e70aa4838c1c9051541be3fa8772a0db10fc02a80ab0e161c3c36f86e70f161ddc22d853907611e1e0b880ab0e561cbe3fb870c8dd71bac8308df300f6362c0d781ab034e3a046988d5720a204dc82a80c720da02bc05a80bd1992323c7388039012e105c213842f1cc6390c285837702e2100c39787d30f0d41b6063805100f61b0435f86bd20ce02ac1388273167605bc58c87290a761b7c39d81bca0cf031c0289066a0d700e40385069818e02ac833c70b0e1a1c3c36f86e30dce1cec3958721037a05c429c810ea0cb1c8c501c7d30e9927e60868061118b1c74403c7f50de91bae37588c514051bae35f880720c237cc344867f035e06ac0d38e811a62355c06386eb1cc6402472a84cb095e27e2831c7fd0fb5280e35f86bd0d1219fc0d781ab034e3a046988d570a16398c8048e55099612bc50150618d820a1a82fc0bd1ce14176213841093f71bbc3a748c58d861afc344867f035e06ac0d38e811aae362c2a0853b0a16415473190090822132c46289fb033e109c2bf505b8e9e02ac377871284070dbc70841fb83f600641015059838a083a82bc0ab0eb6231e3fa870a8dd7355c6c5905520a201e436186c10d7e142c50389df04ee231c0b8819f033a1cac3978041012e1b8c37584170e1a1e1c20180ab06ee02f4721842f1ce141560c381890316340466490538082024a828c6bf0896111c827ce552012398a826c1c70441412e0e38222a0931a6c3678fd99fb21aea823c03f00e14116345867f0625410e35e864ea083190c36a41d1839e074434946f38de61fc281fc6950d8d40f60918312a0771a742f086baa07305ac0c850378d361b423afc7f90ebd40d607690318d2e40c2819c6a7075e12c2818c2d905ed40be815856aa05b1e5424a502b8f261fe43dc50298d2a11e427c853101de127a813c69505b603d417b502588e2125239bc7370f2b1fb43ca47a58f4a1ff439950238ffa1e92810c7a50ffa1f9a3efc50f0ce61ea43f687dea03f12c43c8879d8ffa1e7280ec6c1068a0d1c1738284a037007400f858ca0331fac3f687baa02f134480ac46f0925404e00b801f0745072e0e581c9069140461a4900f83920a12806c25d00d9402e1c1840ca0130e0c20a50078d2e0bd2802c0c901fd2e5e8028b970baa179c5cc4b979742175c5cb5005972a2e4c2ee8b8e86931b041a450038d7a1b1a800c3bf0d660ef27ffc7790b6b1f4c39145ab877e16ac2da86929ffb0b6c17a44c38d660efc2614ffb8a5610da7fcc6810d1a131222fc43d08bd15b629d856c8f5f1fd43d74ff7819204027fac52b08753fce35e86c116753fc612e80709fdf09840384fed8fea1e2a7f5c0e303e2008a264c4c90d06130a7f4c5750d8d3f9e63d850b190d3f961bd83be9fc714cc3634fe1839a0a0a3e1c7f90f853f7e344867b1fbb14ac3634fdb834e0c427ecc7e71faf1ff43fd462f88fa11fc011462d8c5a18bc0554fd5839a089a55fc53908ee143254dcfd5153613bc55f4fd589b2137454e495b86420cbc4ad84d912b1) (ReplayFast.packedGroup 6 0x1c6684e868b0cfe1af4360836721f24402138d103034e09c214ac03b00dd09c613886bd0e322bcc881868b0cfe440433b868b0d7a43ec12891071a7109c614690611a7e0a5413845438d4a14f43684271851a440c8308d3f04e2367c38c8d390356341435f868b0cfe06bc6a88d35026e150c5678313043a0944821909c8a8701442a08543022a1c8c3e987110e9a02ac82c80b51a76094c62b51038e3244146a181a51a32014414690611bba09c48868dbf20b21d3c3d987250d7e1a2c33f8317159e440c0d48e231ad6150409b8114a21b0694345867f06224434887cdf706de35aa886c6770d1609446cd82f51452079456f4719a20a443438c81a7034a0c0c68c50999c3211247144719834a069c68c8051051a1b046df910f1b36094c0e3825118de0a246fb8fe70276377405b829100c232b437b893f0fee339c38c80c306324262887c1a5034e346414686770d161b040ec82f5050e35ac6ee8137051e0a4c6fb8cad04ae24fc0ac8ce705de217a886d1051a860bf435e86c106cd44262279080a20b44141a783530d7a2bcc8869108a20f0bd4883510d869a1a2c33f830f04a2442e1b48d40a2131a2c35e8d39200e441e53f81e5186544161a781a5069a0d4c881c68b0cfe1af41888af2a1331afc360893f19ce037c0c38185002e024a49fc6bf0d8224fa7f3c6bf0d82009c0148cad19ce24fe065819903091eb63b2876d0f5a143a3fdc7fd0ff640da124d0fd049224f430a893a926f34fc3078d4a84930afc49b809f21fa08cc11f82491b1e429c63149399fce315a49bd0fd0d7e19fc35e8689035606bc32790450b8616cc2659099220624fc49c8541126d440e125836f1b0d43f635e86c106ce43f4345867f220306ac18950ff85560ab46dd50fd857e43ee84e90f98d7a1b041b3821d208543ce02890fb0556415c8798e4d190e43e473f50fb80a2319c6f88de321f304d41ec8068a1e7112c2238c7721e63912870c44b088e438287bd0f721f2324c0c48c9aa1f3063c0c58cd0a1ef335469a818d193d43d605d8c9ea1cf043406380c319a118ee02987110e9a02ac31d82168e5f09ec055872f0ea51d463fa8750a1a7439c8698ca8a1e71afc80490d71a3e009c09a8060a1e31afc6f290091bc543be35f841121ae105c876c027010943ae0e285a1042d43a63f2874aa1cf0a5c1488d92a1cb1f9437c50e38d7e112422690e19b9240246e350df80a202ac84a81168ec31ff43b050dd8b3a168472850db86fa10ea86cc30315cd435e35f9009082232d42138e48a1ab02ec05b8c5aa1a70a3c65150d18d7a2bcc577863115cd433e6e485a11c8943363fb8702a0af415c16250638d7e34ec6a585a1201235223e0c67320c61f02865c043012543263fb8752a127424c3a550c780a64292862c18b01560214861c70b0fea1c02860c0390125422e36086bd166a18ac59747478d860684037815103390686361803900760682378c449089a3912377c0ab0de21c5236fc7470e9e1b7c37786f50ef6422a85fc70f01551b9e055870b0e1e1b7c37386f50eee422e8458064a17b02ac1d9870f21771f943bb50b99be21ae46f550b78e9e1ecc3bd50b580a601546e350ab837e0a2a852c1c5042142760d5909ca0bb1afc82e509f825a01ba84ec09f208b1b0435e9044a12f0de425783b8a11b16841d949c38d7e11242268e01201237fa371c60f06f2142c204409f8406270c852809f20ea1b0435e836705fa0c2c0d781a7211a0adc03d822921560a440589099213a113c02880ab0e161c3c36f86e70eb61c8416286e30caa0dbc84b825b213d42ce8048e4c9387027c83a90611386080a852c09f20ea418410190a51387270c65450b18e420432857c0c7034e34fa4e1cddb016201dc15886c10d7a358c1b3830b035e069c6898ded138634fa852c203013e41d436086bd00f60adc852836705fa0c2c0d781a72156426422780b10522427402882b700f602ac38786e70e4242bc08686e3018e3542857c12d026604dc66a90a1213d1b8e02886bf021a045400780c7095e1b8c856cd492012352a855cc9f192e330c64d80bb00a204dc22780c7211d42a6030800302193fbe01e8feea14f00f4038475d8e061fdc3ae50a58406027c846d08d1955428601d806ca11b0adc03d86c10d7a359c1b380af061606bc0d38d171c1635044e1c137089e062c834409f813e104c10186c10d7a06bc0d581a706ce0bf44e18253211a34241b78d16a11b42342278d9f00a242846b38d411bb631ac09b80c7056e02d484750a3a12a02aa850cd9f05620dbc84fc0511a6a316c06380b70276423e84780aaa1231f94390508da132382a4e1d0910826071c02186890cfe088c84689c30b72132c84e909906de358c6b984af0c16268a84ec36f1a11426e1b78d72a1330dbc6c149c38d7e1a1c33f86630b8e40241b78d631b0e35dc32a860f1385425e69781371b0d425639090938fca1c3a848c413008608a4846807104920dbc62d508f8e2216d4086508d9b3e359c6a08ddb1a2e382c15b8051018e04dc227810d0e421b9c38780ab016a01c4635508b800e0eca844c60f1a41367e03c807b1a7d25a63fa871c813f104c1518203035e06ac0d38d9f00f60adc844809f045241ac4b450899b2e343469c8d5b1b6202ec2279083026e41a2841c1870312024c0208cd8813f)) (q (ReplayFast.packedGroup 6 0x2e0c0d38207060a44f41148235045e08f46fb91479b36389c1448ddd0d861afc16791170cb6197c714860f1c32451620890db0829081e0d381a51a123464103836d2271081e0d281a91a5644fc0d38d190572342405a81651706013c35f86bd0d82450c055870b0fea1c040a08c97004e081c4598ccd019606140c380850106105c146841120c23484689841b0c1e34948838d30840f06940a08c97004e06a4695913f034e346415c8d09016a013c8a180ab0e1a1fdc370870b0fea1bd4380816517061afc36080610452081c1fd8185030e020c881c28d05910fee0d28d090d7e007c06080cb082a00546668d2107f6063c0424141834a06a4695913f034e346415c8d09016a013c8a180ab0e161fd437a893f199a00a40a08061045208bc68691032195450e03d80771a2645068938c96a27f1afc223844b1a42402468f513d834e013c35f86c1060a3f9c6b580b5026a018437a86f70fea1fdc385871d0e0644ec05282ad056637dc6ee9061224e0a2c1468cad003a020c0c38184a277069c6b58135016a06a4711804f0d7e44ec67380c3021e12bc70b90091c3201f422380aaa277069c6b580b50352388c02786bf0d8224fc0658cad030a01dc0c380ab088e110422590ef1c3144e66fb83051a2d440e0d291031a1944de15981c500f61af4388874d0156085c2cc86350c9e41447405135818e01ec19a8305226705bc7ed90910e5944c632d8646a25f1b046cb90711bb544b60558599089e193c828512ba256355a144c1c9051144ae19a8df28ee31f943b851298e2a0edc3bec7690ef9449e360829b050d449635e90e31bb2448e32d864aa187430c05551218fee447e38680aa9fdb02ac2308fed0e15447605a8d5ea1cf1afc36090e7021a03040c24d299bb60cd46fb42898d820a6414448b3826222ca09cc1391a514406343867f0d7a440288dc33502dd445602780ad2229338e05a80ad1ace356c8658c9e99b3009c0148cd91926432c67151158106018c889d0e50e093f6e063810c9aff0cd413c4d4f8d861afc3608017008e010c6bf4cd185160a9a384c7130e1202ac2208447089643bc6bb47638ff21d8a5c1c719034a271c345867f1fb522ce0a08d088e331c646a0836f1a691e0e2e190428e3322cc668871904521e0c437c03b00e11e0e62b8d4f0f062e0c43751118d1619fc1874b83865a1c623c1d111009e271c17e871904521afc35e8d35223602d40d581af1a0a354409a80630dea1fd438e8783022a04342578009002235248048d4b088e10242a08b82a223353c4e387190452017c43781ab059e08a4345867f0626090c1278d391aaa071c32f82231a9a16e41e98d4890df22cc66889c70d1619fc6a1886f02a60c42437c6bd0d8221ba6a7c7190452353c8889113059d444688a8d551a9e013c38c82292236444488e814f00c5447637c87e50f1a1c6411482cf0ca2197c32d8d4d1aae110c23085671a69444605c9111059d446e013802b1936446669c9117853e0b2288ac24f0e31444e1f683e91aaa444632f8d4c91671c6419288b2a1970a7c86548b381a61a2c33b82f70e320cbc53e46ef8dde1e3a437c8b306a621ba886d10d01aa0364484510d9122036c41a47598eb200543d986eca217005c01c8d7f8346061209cc1391a12052c6294139827a04e462d4d299a5235fc09a8c82a20f197432546f38de61e62882d0190ad5440e36182c9053e068a4f0c50f0ffe1e9e3fc87a6938f1c644d9c32f063a2bc23f5c7ed0fd5268e38980aa908f350c0d28d188e331b0438c896d0d7a271c1a989e1108e069c69a484793c21c644d989a3108d26ce4d989e10e3204b40a181492206069466890a118ad440e0d38d049fe71e8c3df880293671c644d98137108d1e4e3fc8792936727844d1c6bf0e3226b435e89c70d86069c0d78d510a7615044d989a309f615f24f0cd43034a1c64345867f0622257c19089c48e3309c438c89e11fe6443a87ec4151c3143e61458ddc9fe70694345867f062230f63609103220e3fca4f0c2711a821c641b48d428e3309c40d390fd1a8109c61388719034e09c438c86bd0d820d9c13887190d1619fc0d58313035e35440d58d051a6a094412b90f9082634e462b82031a7e367c22782b721011c6638c868b0cfe1af44f08d43220a0b1c8818353188a0c3c12c821d1aaa30f42ea8c32a20b27846a187190d7a0d4c50e5103869e1af41a98af293c30694345867f06221c6435e9103058e28744eb835313c23462881c68b0cfe0c4438c86bd22060d4c1a78af2a2071a2c33f83111a322784881825f1c4e2b7c57885e715dd440e33b868b05ea28a41948af093c319dc345830306320c846df825105ea29f238cc6770d1619fc3608ff313c20b1c38c9103034a0c4454883571a320c0c18c8dbf1466094417a51018c96172238cc6c1166e3fcc35e8367034e06ac3258203221618c410e8b2e84e344040d391010e3209c488281ab2215441633b868b0d82094469c82f5220a28ca885cd050d1619fc3608d3b06260c0c54851018e3209c48809102a20f0d5c54851039a863fcc33b868b0cfe1b041ab8a91061e094417a8a3306522ce2880c68b0cfe1b040d2831115220c8459c471984e21c648819100a20b07945935103834a3fcc345867f0d820c445488357221d440638c90fba216350a84ec4630cc9) (ReplayFast.packedGroup 6 0x170c2bf8e1d0996385c2b284af1621456e10090db034e069402786bf0d1619fc35e870b0e1e1c443fa87e50fa61cec390810d022a030c8ad914f037a14f41888ad2a2b7327c49f8cd490a305945c186bd016a02e46bd8c9f20ba21446bb4273830e05945c1804f015a1c0c146827301561c2c3fa86f500c208a41644703815a456410090db034e013c04187050e061f943fb87210e1a045405584a7095e0ad415b8e171c52170c1e151598352069c711914786d6360a100d0db0352069c10083011c4544ee35e84450892393474085c30c9d0d563078e5c840305040d3804f0d7e1b04100911d1b7e357c4368cdd210a36ec830828b051a00740108185082a061c6e4807d06aa1fdc3818083194e449c879c36d1b790d563868355015542160a08cdd10da436c6af8135034e36fc88e81651706013c35e807b056a02ac385870f0fea1f9437a8777210a37243078dd90c9e192c2cc90971b8e16c46ea806100c609341f58dbd0cba373266ec0270052329c49f8cdca1c3013c01683e500c542160a0886d21b6013c35f9009082a371c1b9837d095e0ec41e68dc290db1afc8704201a1b61afc35e86c1082608040538447089e1104225905121e2193c32585c3040e39147288d731c92104420a90d7026a108c32e801f004e38b46ff818507ca0a440c391148403104c86d81a7009e42143b987770ef21fd43f287d30e021bd43878723040200ac4368d6b1bba44ec05a8135056e01847148247040e389a6a7c2bd1be521b618090da90a3183c8838d8a8403436c0d382010602366a100c1a721b6104c8a490850ef21f4c39187770fca1c3c3b987f50dea1c0417e8165170606a40d280570d7a071c11082270452094412a820110a201f430791530c96170c328866908a20c046b5913b1bee02d413990f28403436c0b28b830352069402b86bf0d0e19fc35e86c10d12402420884150996171c20b801f0c9606143348201030e41742578cb500ee02b4876485186023862100c6691a9e069436186bf0d82104420a905d08c6007c15281850402068c076850502722264436885104ea42e2842c2fd21b6069c0279147060242128a6c04f00ae1afc6d39009082a368c1b9837d095e1bac1d850858d7e386480484151c2e00841b984af210a089a8a3c41321b605945c181a7228e183c8a4c3011bb9451e17e90db034e013c8a39149229a166484b91530b860c0470b5153860238a28a6c6bd044e193c0e38db8a29301f420990db034e1af48a6864f00fa104c0278599212e170c70b8d732292378a8a6ce291b1637cc8a4c2b52101451e0278229044208940e38599212e450c72a8db90b72091c74251438b86081c6d182471ca144b61e683b2a1b706940d390ab9a322b6e1b58d088e131664111462d8aca11821fdc6cb0c82194416742078d7a16cc327414182ca2e0c0d481a7034a013c35f868b0cfe1af43608205062e081c3168d091a3234ac05a82b9227e1c248a181410156325c385870d0e1e009c3fa87f70fca1c04370874b15b608bc68682891a2607141fd8217030a16640c3864f010634c413a86cb152d2b6e3609059041e42ac6894709834a069c3168d191a120db468b462d80ae18b438488b3816a43546b347098c5a081c0d281a70d1619fc102831702ca2e0c0d4804f0e1208d41178df71c16359c89791370fa6453c8aa4709840e06a40d2804f0d7e1b0486d82b913b622cc09a8cd51b0624fc0658c9f030a01dc0c389f90e9e1ecc38449f98d82416410790ab1ac5276e02786fd0f661d3c107800f000a27e2316c2070352013c3608adb21b60ae44ed862d1b0604d437e87b30e9e416410790a9a15637b237ec04f0dfa1c9485449db95b6436c15c8207009e02d40568c9f127e449c66a8d630262030c82c9065021918b656d90db0572081c02786bd0c5a1f4c388874d041e0854005912c9027113c828462d95b6436c15c8207034a069c345867f040a0c5c0b28b83009e1af48a3914f2292258c40989db058e192c57b8d8b0c5218b4849d0930429276e35e86c1152e41844ed82751ac5452610381a5034e1a2c33f8205062e06a436186bd0d9614ec6c5864b0cba455c6bd857f07d62a728a3cadb21b6081c0d281a70d1619fc102831722a9436e10381a5034e1a2c33f8205062e06a402786bf0d7a1b047f38d6b1c4602d409a80610dea1be437d87f50fca1f4c38e873f229e043408a8ad3018214f48a64adb82ca2e0c0d38229045e08f48a38229059e08bc11e9149040e06940d3868b0cfe081418b8165170606a40278adb00f6071489b87d322aa456430790db22a6445c6d851598352455c8a78e810cb639fa8abcd870cb6362a8aac6bf0d7a1b0456983531515436e0278229045e08f48a48165170606a410381a5034e1a2c33f8205062e0b3c56d91370fa6071403d86c30d7e183c8a98e5d1cfe104420a865f21b5454e15c8207034a069c345867f040a0c5c02786bf0d7a113c36580ab15a61c3c3f2874b042e16848a791519aee40246b9514f8e821c8c02786bf0d8204d40868115018214e48a6c185030e06f256dc6c30d7a452c56d82891bda45346f84adb8d861af46d88db50cb6197c6dc8adb1b55453632d865f1be637a456dc57f0d96159456d514b9ac60a246ad5149816a02b405c8d5b1b0e327c6bd829f227b197c165420782ca))) (q (q (ReplayFast.packedGroup 6 0x208e36081bf038a43e2383c10b028206c435f86bd104638743838e15079a0f8c70b8e21097215dc2ae482387a60fa44118e1709723882383c1411a86031c03c810b036204d405a804f0e0e043c38e87f50e021cec42881bd0abe119c20b842f21da32b2428c1890316339c65680410ecf10bc04a47078d7e1af4253855d0aee3884256873d1c2d0d760a086c10d7a0bf41b383051a86031c08581b1026a02d402786bf030e1c1c0de873f0fca1be4390835d021e129c2ae88231c3a15dc71084ad07c61d9a411c3d307be1d9e70b8e150e7b0dec1de47078d8605040cf86c10d7a0bf41b383051a86031c08581b1026a013c35f855f0aba129c087871d0fea1bd41ae87071c4212e470b83cd07a6385470e842f08cd1c1e2af85671c3a0f8c233842f1c290d763618141033e061c36086bd05fa0d9c1828d43021606c429b8135016a013c0318069005608a411a835d22711bf635f86bd0e5a1cac3f287f70e421cf408782c1837a09d6253855f0ab909ce36086bd04020bf41b383011b7d080609a80b502160504027820104e634ec03c8fdb0e3a1c8c3fa87d30e021bd4388827501560b046c7863b8056090c03042c1816a013c1608061004a009c65390cb012636f414e90fe8583050469d8079016a08a41608dbd21960b24653828d06a3009c31d42758d7e1a2c343867f0d7a438c4368dd91ba2193c0d783171b7e45541b68c3d07fe36f46e4912520121732139c135016a050436186bf04ea18d41398d4117060d4469c82891a7e0acc4ed8229047a0b3c6aa865f0cb6355c8a2893686a304d405a8141009e1af411781c113b61bf415d87b31aae1d3c38342738c6a09d409a80b5009e01e47ed871d0e461fd43e986f50e221d341a88cab04e6009c11780608c6b04d405a8235055a276a1a8c04f026a3f6c39187d30e9a1c743fa86f50e0209d405a86bd06a218d44ed80610576001401586eb0e0f084c381c5990c9d18d605a804f045208bc11e82c9059e0a34381863505761bac32d8df1051236d2381c0790d8206fc002828b195218ee0c580828c6b1c4403c80ab0e9a1afc35e86c1042e166432786eb0c6a18ec6058b3b02d624b2375cdf3051236e21a8c04f026a3f6c39187d30eae1d343888079016a1af40e282b30156276c10b82290b320b24327828d04f609e489b8635066a06bc7144275826a02d4027827500f23f6c38e87230fea1f4c37a87110e9a1d5c1a88229046a08bc11e8273224e0b241679117051a364c6da81c50566196c13d80ab042e18d46dc42738d7a44bc0e282b30156085c4e185990c9e3842100c1410d86067c100827500f21b0c0a0819f009e04d413a8fdb0e3a1fd437a87230fa61d341a8822f046a08a439087e50e5a031c0c3827302e205bc285835d225e382c13781af1a510d7689391171b62364c0d791351b350d4609a80b5009e1af44ed8061055a0acc15d8005005644bc10991270b32193c6f94275826a02d40a0827513b60ab41598d41224e34fa13ac141045208d4117835084e7061c09a80b50282013c35f86bd04e61f4c39187411fb604540de8d4b094e157c804855d1a9212bc6a842738d8605040cf8187026a02d4085804f0df609d40308229046a08bc1a88273018e44ca1a8d1191a8109d638886c30282067c05a804f0d7e1b0401682752012104482e842b012238b471a8287087e378415980aa84eb00ac6d38351045208d413a4351826a02d44ed82b920fe3862139c6c30282067c027805700c2018c1148235045e09cc6d38275a22e3802139c6bf0d824024208842b0dd6024488b8287208a34a2100c6c30282067c0c38135016a042c02786bf1a7601e40638fdb0e3a1c8c39087f50fa61f9437a87110e5a05bc0b882011b924024208905d0856371c6e68dc307a600b4031420180f21a2c33f850b1ba206bc18b8dbf187a0d441ff80aa82831afc345867f0d8206940d381a90282436c1008273062e44746df8dd11abe33748428dbb20c20a2c146801d0042061420a81871b9201f41b691551b7a453c89387d3194e1c1c0414273a1b606a40d381a50d7a104c8ac827504e6113c220844b20a2193c32585c31ae6385c724865d06da37fa13ac6c30d7e19fc344807b00ee01f46b18ca91bca43c4804905d095e132c2bf8de90aca208a139d1590826080486d81a9034e069402782731bba358c05a813506ba02ac38782750fca000c858435d8826358c361867f0d7a1b0434482bd055e37cc6ed864f0c9619742e1857f1bd2132c6f18565095e2f6c1ad8b1084eb436c2098d63026a02d40d38ddd22b2080402786bf0d821c2c38787f50fca1c0437a872100c2043411480c106da06146ed81870592456c146808284e7436c09d82750402436c0d3804f04e6000c7f3810d056a428a139c27522b2080486d81a7009e1afc3608273030a007400f80c1082a043438e87230fea1f4c37a87110ef201840558229056a0adc1118e191c5216642e190971c2d09d602b80b521aa02b44288d6684e7015c13988b3034e09cc8ae818722b2080486d81651706013c055870b0e1e1c448ad87f50fca1f4c381873b0e421d9c1488275022a359c6fb81bd0a7a0d728aec2b5055637da139c18722b2436c0b28b830352069c0d2804f0d8619fc35e86c10d1209cc428915b01560ad415b82771ad638a4327864b0cba) (ReplayFast.packedGroup 6 0x1f4c3d8870f0fca1d2c38587f50eb606ac66e820f0b420bf42a58fe71aee416e28588c68a97166422786c11c32385c6ee8df70a160a2c1438021051a0f1416284a70c62152a7f3c36d118e370e2858e0093f31f740d5814121f5016e3ee81ab06a2050402d90fa86a3113c4e18141009e1afc1a88b831a7627e46cf8d3f126e02ac3079009082a1c3c8318d4906e60df43f28d470eee44b24fcc141009e1b041459127051200840df8c9b1a7201dc1178cdd0b3216841df8d4886a3113c4e187dd0356013c360807901561c2c38787110fea1f943e986f50eee1d2c3d8805b14060d446af8d6b1aee358c8a586cb0a160a2c11788510a9600744fc812d094e0bf40954351889e270c027807901561c3c3f2877700b6280c38887d30f621c2c3fa86f50e021f740d581410d82370c7f3907f0d96416c2858de5050e449c1468351197141fe03c86c11bba0a1c893828d06a232b282dc9c30d0e19fc2a58547094e157c2b2905b1bc637a41e1846b0cbe172282dc1410d861afc35e91270512067c48b81b5031621446514fe78d861afc35e8dbf1b9236ec365850b224e067c653818b122d370e22789c3009e01e4055870f0fca1ddc02d8a030e1a1fdc3c287dd03561a1c33f83ad0ba2370c6e4850b06f238b630484089b87113c027807901561c3c3f2874b0e161fd438086c10b4234a41458287224e0a240df828d042208bc1a88ca29a531afc35e8ddd1bca1b2c2858c049407013c35f86c107ea1054010837306fa0a2c6f08dbb1c5a43c202dc44f1386013c03c80ab0e1e1f943a587770e1a1fdc3c287530e161fd438087dd03561afc343867f1406402420884150ba2105c1b98d2906fa114482e8fe71b86016c65a818b21dd370e03c8dc3194e00b40c5808480b701e402785a1214a0ecc02d83cd218a32c27f3c04f1abe35cc6b78e2d8b4244b2694c6bf0fba06ac227804f00f202ac38687f70ea61e14501841506e6402438787e50eee34a46af8d7b1ae60f4c8464d2992c61f74361857f0d7e06ac227804f00f202ac38687f70ea61e145018411082e402438587f50f161c0435e86c11a521b2c19a8b35164606dc2b290ef0b423732694ce1d1c2e15941e9845a940701e42278d291b7e208c70c850b0c1e280a694c6bd0d821b2c19a860b167526a635f86c1135235aa671c60f1631270e3ee81ab12c6050435f86c1016a02dc05680b91a6a35ac6c18d8b1ace327c6bd912720ba358c4d4cd77066a183c2858b188fbb258c02c8141009e1b046828d0f1a5601e43ee913f1386344c14580210392343411789a91a620aec6718cdd016e02b48a08d1699c716642d083bf1a3d26a602c81411a0a258c69586bf0d82270c689828b00421054690850b1a1e0724686822f050e44fc3ee8079009e1b0c35e864f0c9616646718cdd055a345c32e82c71a1234942bf85651351337682d8210938701644b18d2b227e343c3ee81411a0a01e402786bd0566270c698864f0c96166466e82110e9e1ecc38980ab19c702dc05c8d170cba349266ec235047a345c4c48d2e9387016468782b312c634ac89f87dd0282341403c804f13863484285860f1a1202d4055870d0fee1d4c3c28a0384f6189420349c38fba013c35f9009082a347c1b9837d0b4234741e683b30ef61ecc3a782390421262635e912292c701640d681af2155255e21e80aa8fbb1b040df81c50516344a100c6bf089211348a8405f8516358a02cc2010282017c3ab80591a691d5e0d78d6a80b3270c11c820100be360c02c8d6a8ddb1fe43ee867280b3031c4e18201009e1b0c35f86bd0d820d9c17e87571aee142c02c82ad05660aec6b38d631b164184893864b193e19741638d7b086e106c4c44059809e031c3ab8d770a16111c03c805713f21d3c3d987130dda1c9439880ab1fb6045c0b890d500b2129c25781871ae6338c0e083bd06e600523abc6bf0d82402420a8d73004212bc14581171ac61c8c1598a0320b1017e4e1820102160504345867f069a0c1418b9155187a34d402f81b082731af4360896306a6255a02fc079060a0ae4085804f00ae017c09c8fdb0e461f4c3a6875713f208a411a822f1ace452c16481c5066a2f6e146827880bf031c03c804f0d7e1af402f8d7317b635ec2bb855d094e045c39187d30e9a27e41148235047a359c6c38c0b8cbe0b3a5edc04f0d7e1af405c83d3087e02ac86f870b0e1e129c3fa87e50aba1e2c3a5855f13f2118411482350ca20b3c6b3405f80f2013c35f86bd201212e46bb855d07fe0ff42af85771af602e4055870b0e1e1fd43f2878b0e421d2c22d8fdb00be27e24e1c2011abd231e35f86bd0d8245541a78357163d22ce146905290a3013c117835d80560182139c0c700f21bf40b74201826a02d40858141009e1af4360820105fa0d9c13983051a8601e41ae87071046214470e86dd004a009c015802d195a366c70a8095219610ac89c8e19046a0ab421e88c700d11b760a08d43018e01e409a80b5009e1afc03186f50fea1b7438e8015021e0dcc25384151c320de41de8e1690a31c1c0a08d43018e01e408581b1026a02d402786bf0d7a22cc03186f50fea1b7438e8015021e0dcc25384150aba38642af885091670094013802d195a1d9c70a48518282350c03c80b5009e018c37a86f90fea1f9436e873f002a06f41bb88511c29)) (q (ReplayFast.packedGroup 6 0x15742a546e79a0a0f6436e82ab0d7a192c32e864f0b32050402c84131b3e013c7348de91a9a06b419a82b51a4a1b9c09a824704e636ac0c3818b219632f2682c04f00b2104c0a08d9f0d7a193c2cc86dd07b22c44155864b0cba19443168de9056a093c3734b118d7e1e343c787e50ed21ddc38a83b301560dcc1bc82b5082a37924fcc5651fd91b7615586bd0c961974327859900b2081c1d681410826367c361867f0d821a2436e8b831a8634fc6aa8d4d035606bc1ec8d350afe132c6828d51049e159425786e704ee2c4236ec2ab0d7a192c32e864f0b3201641038627057e1b747138e6d035606bc1e98e3d1a5e27e473f46dd8dba383c8318d6aa0db04ec087506387b2013c0d58d090276093c06384af00d223140874e0f8eae360a36ec3d905561af4325865d0ca2193c2cc804f0d7e383c29b81af10da387409a80c70dba0ecc3b987790fea1f4c3c5872308c209d408746dd800e004c36e4e0f87b21af43278599009e383c0a4824f00d21bd43fa877307660de42a54e0f87b20aac35e864b0cba19443278599009e418c0d58e0f13f3031c4fc50638d7e38742b284610f1a1f943bb83b306e60de487e4e0f85561af4325865d0ca2013c69285650292093c230806921ca1e324fcc04f026a418a155c0590282013c35e82ab1a8227e46fb81ab035e027c6b38d171c16193c1038783026a031c2cc8e0f1bfe0f642259063895e043c7ff83b6a0a309f4312840488030ad419a8011002605d4200827e93f30aac4eec36b1acd0aae15582af0d7a27e43258059040e19a432785c30b320dbc0a084131b3e1b0469a8d631b0e35cc19a824d07b21b9c2228d7720ba0a9464f829113b91b9e02786e6855727e402c86bd0c9e170c2cc820706de05042098d9f009e1d5c6b18d6b1b0e35cc6c182ab03560f642258d09015612bc89449f980b20dbc04f83691ad5152e02786bf1cba402420a8e4d06e60df42a54963a012397245ec059082637740a08d9f009e1afc01581c3002a09ec1b9860f21f90d760a4835c8de31bc472a84451cc521b671181ad1a311f7638580aa8ddf45741578ddc80b7415c1b68ddd051e366a02cc7dd035601646af8dbf21e601646af80b5028234ec03c88bd009e258c6e8886d01561c2c3fa878b0d7a016c3258651131219746ea8dcd00bf15941f5846080b322f435e805b0c9e16644b18141009e016402f8d511b0601e405a89f90dde3f9c1b68e0a9fcf1af4325864f0d7e1a1c33f89890cba17347349009087a39724fcc05f00b6258c11a823d1c16262473f46ef81561c3c3f2874b0d82337485290a880bf22f435e805b0c9e16640a0804f0d7e1b044fc805f1a6a02d43778e05051600840df841519ba01f46a54e059b3e34fc0e28cdc8ddf1afc223844b2159017e4fc88bd0d7a016c32785990c96013c35f80790dde017c4e18cdd088e112c8a849c3816e02e46b3865d1af5017e36081bf038a017a377c07913f2016445e86bd00b6193c2cc864b009e1afc343867f0d8202d437785d30b9a0eb480489c3037e003c00281c5051643c4223850b01561c2c386870f0e221fd43fb87e50fa61bd4395874b0f6201840ba8171042a0d640da85469387337422084471cb219741b68e008ddf02d403c89f900b222f435e805b0c9e1664325804f0dde070466e84411c0a262432e8e6c8ddf02d402c805b12c6270c702836d0ddd381635e864f08960db470785b11bfd27e602c86bd00b6192c3138963028208d4117823d1c7a390c4e18e0f016a196437784411c091bbe0a0805b1c8601e431386bd0c9638f445e804f0dde27e2721cd411312355271ed1571acd27e635e805b0c96194432789631386383c2d886591bfe38142b283d308c1270e35e864b0c9e1b0c35f86870cfe1b044c4865d0b9a36d42bf8e6d20120a242b28e611be2142c19a8b1480b322f435e805b0c9e16643ee81ab12c6016402788471ad6208c7118079016a270c66e8235047a37dc4c48e2693871afc223844b1c32402470b48bd8d7a016c32587dd0356258c02c81410d861b044e182b9055a0acc4238d6b1c4637746fb82871312449c32e82c71c4e067c656857f1c3a08f445e49c38d7a016c32587dd0356258c0a086c30d8234ec6af8dbf1ba20ad41578dbb1b7a0a1c4c49127051219741638dd5033e329c6c7857f1b9a091c45ec18b0aca22f202dc7dd0356016c1a8c35105760af46df43519bb20ae4714405b93861f740d589630282013c360805b1bb2355c6c58e291d02414403c80ab0e161fd437a83511be60a2c0e48db9029221421a8c1411aae01e4027905101561c343fb87530e561afc19a81c504f20a3482a816f02e60044001850b1cc6402420884151caa105c1be90c51c8633241e6905d20da39c202dc9c30fba06ac4b181410d7e016c6e88e231aa20d446f6833513f211242268a03a16639724fcc3511bda07140a08d5100f2013c35f80ab0e1a1c3c3fb87e50ea61ddc13f860f1cba402420a8e4d06e60df42d0854ba25a38f21a8c1411aa201e402786bf0d820a2c01081bf039210546d88e5d045e112466e85990b420efc726405b93861f740d5804f089e0d4402d89f900f202ac38787e50eee280c2a58d5f21e636fa2a5cfe70a9608d4117912e9fcf06ac36081bf0382208c145912f0eb70db46b1454b889e013c03c80ab0e22) (q (ReplayFast.packedGroup 6 0x1642098d9f04f209f40e18db91b62183c8a641db84a20c4482641319622152c02c81410d7e2e0c20a870906fa351a07fc1db028201642098d9f1622013c2a58d4f01561c443e987b10e1e1f9439080ff073637cc6f48d63026209cc6f686cb0aca151a1cdc0ff03b6050402c84131b3e2c44027854b1a9e02ac38687f70ea61cac15586c3066a35540b7800f018e09e41468e3d07ae0f4c7338d251c6a06b42bf839b018a33d21cdc49b02a6141a098c0ff03b6050402c84131b3e2c44027854b1a9e02ac38787e50e421c2c3fa878b0d7e37a46b183d304e637b428585651bca116c20b841081ff050402c84131b3e2c44027854b1a9e02ac38687f70ea61cac155818701fe04c487b839b066a35540ba800f018a09e4675828d0ecf0114049439b9ac6062466f413181fe061c0ed814100b2104c6cf8b11009e152c6a780ab0e1e1f943bb870d0fee1d4c39582ab02620cd41cd81750ece003c6588279051a024c71e83d3197904c60c381db028201642098d9f1622013c2a58d4f01561c2c3fa878b0dea0aac6f48d6307a6062c65490cb008202546c984170056116c0da806281ff061c0ed814100b2104c6cf8b11009e152c6a780ab0e1e1f943bb870d0fee1d4c15582bf02d60e6c3b380ff000a00ac66c8d93194622cc13c40ff83b6050402c84131b3e2c44027854b1a9e02ac38587f50dea1b0c07f857f035a36d46828d7b1a1233541e9813100c534160c48d05199936d60ed86c301fe15fc0d6855f00b2104c0a08d9f0a96353c588804f01561c343fb875302d60aac38787e50eee0e6c3b381870e161fd43c58cb11aa234146bd8c9f07a6025420b845a9a0b076c0a080590826367c588804f0a96353c055870f0fca1c8438587f50dea04d47ed806305fa0f4c61e8e710c1637a207fc059082605046cf854b1a9e2c4402780ab0e1a1fdc3a9816b05561c3c3f2877703b60e6c3b38169030e1c8435f86bd01fe06b42ae84a71a0a36d46848cd50262043a6dac1891a023332682c14100b2104c6cf8d511a02327c6b18d051ab535466898c971a1a34168298bdb83862f6a680c04f026a043a3b3c18b1ac6356c0e1829304f103fe155854b1622050402c84131b3e013c6a780ab0e1e1f943bb81db02d60e6c0b481870e1a1fdc3a986e1069a1b0c33b86bf0d1206c43b38189031634040648cb101fe34146a8849d073a10540118437037e414c00a828d06f209e46f24d51819219dc34582f5020d340635e86c119ea340467d85650d962c8a07fc6770d1603240a98cb105ea03fa682c6bf0822025465c850b198532c602c84130a96353c58882ab0282367c024804119523554658476780b2104c2a58d4f069a2c4415581411b3e1afc6c58d631b0635544d48d6f06fa10521cdc18700b20d340a0804f0d861a2c33f81c704a2432c111822121ee16640238311035a04a4092811f0afe1414011837307660f5c1e98e6683b7050402c84131b3e2c44027854b1a9e02ac38787e50e421c343fb87851a0a2e0c6da8df31bca0de46b18d5103b609cc6f6850b1c59076e1bc870d0fee1e14370870b0fea1dbc37a8b110556050402c84131b3e013c0c381892196337c6c9804100561d9c04a8de1082e0f34201839b00ca05a40ed80149b6b152c6828b83028201642098d9f1622013c6a780ab0e1a1fdc3a983351cda09e41468db49cdb152c0a080590826367c588804f1a9e02ac38587f50dea0eb415581bf000a39b4114835d07b20192736c6870cfe088c60585c69b6b152c6828b83066a050402c84131b3e2c440278d4f01561c2c3fa86f5055638f41ec82c906bb013c114825104b236d41ae8d869c7b050402c84131b3e2c44027854b1a9e02ac38687f70e561c2c3fa86f505560b24114825100ca000c013802b02de356c8418ca29aab013c055870f0fca1ddc38687f70ea61c2c3fa86f5005a0f341ba83b300ca16641148223037e440c13c4b8380b2104c0a08937970624dc6ab44098c1e1022139c14100b2104c69f804f04e5354602c84131ac6050469f804f0d8632a40cf818b122e37b4139c1ad1a2604d47ed834f04e5245e35f86bd0d96142c48b4d4f856a353a682cb110a96050402c84131b3e013c35f8411082a108c82e84171a0a37cc6f082bd0e1202aa682cb11028201642098d9f009e0ad405587091a8e32c401390c51add1c2638787e50eee1c2c3fa86f506e60084027802d079a01941d982290e112c462a583ad00b2104c0a0804f089a112c21f86f11aae37cc1018e811ce2417471481ad19920cd46c58d3103161b7609a82728a970aac02c84130282013c36186bf0d7a1b0432582070cba152c2258445087e39a46f48d4d1cda39640d781ad07b2104420a8d7b1c3a34941be8335026a38d421d827315fa061c2c990cb1b55152e15586bd0c961974328864f0b32016410381410826367c02786bf0dba152c6f88e6d056a0f4c0558b110e1e11743f284170eee10441d983791cc1152e36e86bd0c9e16640a080590826013c35f83d90a9634141d9837306f210546bb4d059b3e1ddc3f2870f01561b9e15a8d628a97013c02c84130282367c35e864f0b321b741ec8b110c96194435f8d050dce11842af854b0eee1de43f287d30e1e1c8c05582b51a7e37b40d6855d1a26129c09a80c7021d152e02786bf0d7a0edc1d984a706f2) (ReplayFast.packedGroup 6 0x1f94390870b0fea1cec0d785370d7e1af40b68335058109ce38787e50e4206bc02c84131bba09cc6b141699a3e378c70b80c7223502061ae81ad02d60204054820702d208061008d8a82d3016420980ff073602a40b4816b030e0aac0a08d9f009e06240c583f70886112486b8d2119e232e472290cb20a6369c146802b038609e43aa87e50dca1c8400a8d0116230dcc57dc4a707790fde0c580a902d205ac360854b20aa332421e83ff07ee0a3414f8e71160a09f46dc90870eaa18e63f286e4873743c42248df2840f061c07f82ab028201642098d9f009e1af4327864b040e1e0c32e8e511ae6347c6f18e4907d6062c09a88bd196a1d5486587e5228618e2040c35d035a06bc02c8413073602044b1cd4f1aa902061ae81af035a0e6c0b5818701fe0aac0a080590826367c02786bf01561c2c386870f0fea1fdc3f286f50e561d4c3c287210dc622f480489631b161d5c6bb84010c1e101413e841701020a3404c8c9e92c705ac0c381ad035e03fc155814100b2104c6cf804f0312062c4b181351fb60bf457d860b026a050402c84131b3e013c13f8c3d000a1c1c0314afb85fa38a42a5860d1879258e6668c972196354245ec1871ae606240c58cef196a432c8298bdb1b451b8e0a080590826367c02780ab0e1e1f943908d631a2604d48a48fda8737061c07f82ab028201642098d9f0d7a193c3c18d731a3e378c70b818b056a32d486591432102368a1aec0ff0556050402c84131b3e013c35e86c10262204c1ae81b10df2080c15b80ab0e1e1f94390839b1a5634746c1439b8736016420980ff026205041ae81b10df2080c15b82ab1026367c35f850b117a40246bb86e31a4122f607f814100b2104c6cf8d731a3e1b8e09a90688737050402c84131b3e0aac07f8813009e04c41ae81b10df2080c15b80ab0e1a1fdc3a986bf030e05ac1cd86e31c990e6e0b58187028201642098d9f055603fc409804f02620d740d886f904060adc055870f0fca1c843bb870d0fee1d4c35f850b117a40246bb8d210312062c6788cb92196414c146839a917b142c0b4816b0d861af43608d731a3e3914680818b21ae14e42a084510afe2c8a37cc2ab00b203fc409804f0d7a192c103878300be19746b98d1f1ca21e347248135049e1f941f586398df201a21aec059055603fc4098413026205046cf804f0d7e06ac0b38335056a02ac31c870b0e1a1fd43fb878b0e561d4c02f816f0006003c13c827f051a0d747268e8120120d521aec14100b2104c6cf804f01561c4c3d987d50e161fd437a80ff05561af4360850b0a961b2c16482cd04520d7432880650c82176459648138d7e1c244098e4d2276258a384c6bd0c961e0c32e8e4d0882392231cc18700b2104c07f81310356059c15a83350282367c02786bf01561c2c38687f50fee1e2c3a9805f0c72393474086e39b0640240c4818b1cba33ec661860f20a60a3413e463982ce1afc285854b06d635cc80489a88a971afc827405f81fe0aac02c86bd0c96081c3c186510cba39346b98e5100be39220b3c6bf1c2e388c804850b1c3104c6878850b1bd903fe0a080590826367c027854b162203fc6ab8d3f02620adc05540ff81fe152c02c84130d7e1b040b38709163218e40d78ddd1c5233ac3078e188c731afc0b386c10e122c6435e8b1f0dc62c442a583ad0556050402c84131b3e013c343867f036218e410180ab0c6618ac71a8b171636337c2e380c70cbe2bec1e98d248e13059c37180ff009e22f438481af0eae1b7468c47098dc62c442a5814100b2104c6cf804f0362080c38480ab056e351c0638d128e1322f465180c70e1122f63718b110a9605a445e81af1a8e33620b3c1670dc603fc588854b028201642098d9f009e38b471a80ab1b6a18e61d686bf0cfe1af434484cb036218e41014e358dc603fc155814100b2104c6cf804f0e161c343fa87f70dea1cec39581710006031c68c8d09035e34ac0a481bd00c6157c2b283d91a4a11ac32f8d2e9c5b059c37180ff1622152c0a080590826367c027816d194602ac6a38db5835e35566ee82b71c51351e02c84130282013c35f81b104060adc6b18d131bda12bc2858d011bca1c8c20a87d306e60df43bc83b1079a3782651c0ff0d7e1af4385870f0fea1f9439d8721194614dc0d782c18eae21b409a82c11a01328e38787e50e421b8c07f8141009e1af436081b119461c2468ec1351a0b41f47ed47098dc62c4402c86bf1a56142c69084150e120df468e46e381fe2c442a5814100b2104c6cf804f021606ac4368ddd1c520adc055870d0fee1e1467586e31c3133ae0a080590826367c588804f01fe152c7148ddd056e02ac35f84150e120df470a416782d6059c66fc8bd035e152c45e820303560eb402c84130d7e19fc35e86890996336431cc2b71a2637b42578bd10c722f5266cc8bd03560aac02c818701fe2c440a084131b3e013c055870b0e1e1fd43f286f50e42328c0c5863b1a0212bc66190cb1b6232c612190808c77013c64b8149219618ec6864ca3809e383c68484af20d922f60c380ff1622152c155814100b2104c6cf804f1bba38a46b582b70312062c0558ce7195a1c3486590530fee366c14686e10ea622f207fcb110a96050402c84131b3e013c6a780ab01fe04c2459c6c30d7e024c04c801b008a1054219439b8282))))) (q (q (q (ReplayFast.packedGroup 6 0x35da5f9ce1d017a35aa5edc05918b602f463f4b839be61a1c33f8de30ba22c6c6944b0b96160ad41598dbe96172c2c6ee4b3587a218b2323d1010c8d2c8e0278b2301552cc622287831c2d2c8e027870b0e1e1fd43f286f50e420184591810c963f2c7c6984b2f9c02376c3078e10964708a417e82208ddf45743778dda963319fc34383ad0ba237b458d8b18963f183c6894b1b9be616846dd4b198d7a37cc6dd8d130d960c145764b118d1619fc188822696170ae46dd4b05a0de1bd2581cde50512369a501cdbf03b61afc343867f0ba2385c2d08c009387444446349ad8d96168460243f98d7a0fe24d4c6bf0d7a1b0419a86cb163d1b9e35f86c11c9a37b47409009066a338c72e440986f2102213bc4510d8615942bf827686b71b9c6b542778d7e1af43608b1517ee2fcc13b835b1bb9245e84980aa917b1af488348138316245a3acc6bf088210f4501473b84721cb602780ab0e161fd437a8065000a337238ecdbb224e329a38accad224e3772383c0ab212a043a37ec4f707451be635f84148dc7194435e86c1167618c436ec6c121162cc231dc6c300fe106c21b86bd0d822c1458586331605157e182854b8c1e2a42203cdf3224e33221cdc6870cfe1af41cd435d8e561d4c3c2835c87f30fe432544019bfe0db46b9435d866a0ad403c835c87f3193c2d986688737192c327865b0b990d56230827507610b0618289da855f0abc15c8dbc855718cc59b42738b362cba103cdd11d021a1c33f86c11c9a1744101c5a1165d076e1018e2882e7009c04341699cc61a1c33f86bd0d8217448678b3482830bfc6e4405f80be02aa07fc78b08b9017e38790e500c9016635e814100be02dc05680b900b2350464d8d4d20ba441c5c140818cba32ac705905d1b85016602f80b9015a02dc05a805908261afc6b38d63193e35ec82e8d770102362c30780ff069a383c2858b6700ba26b412c8d87181217b45fd40ff80be02d40568c9f017235ec82e8d7700b2104c6b180811b16183c35f86c11ad603fc19a8377163235bc1fc842f160903fe02f80b5015a327c05c8d7b20ba35dc02c84131ac602046c5860f016e359c05081411b3e1a2c33f8d6b13520cd46c181ad1a12031c07f81db1ab503fe027802b03861d6413f408180be02d435e89c30c95017e02c81410d7e03fc02f8d4920121e0c5c1405f810203fc0a080590826367c02786bf0d7a1b0402f81af035a0b0410382ab02d2402413981730e561fdc38680ab0dfa426419a8b1f16321b7431b8d8a82e705c40b980c7066a3462139c05901fe06bc16081410826367c027839b04e602aa155c20700be06b40d7808101fe050402c84131b3e013c35f86bd0d820d54155840120121bf484c80c7066a2c7c58c81750c6e1cb46c587e5026a1c848a98fda880339546b986f10886062c86b42ab830e0d54103805901fe017c0d782c1035a020415581410826367c02786bf01561c2c38687f50fee1bd439587530f0a1be420390090802031c0ba83351ad6386438381350812001c03144019a3234842008408880f385c19a88bc86ab081c02c80ff00be06bc16081ad08260e6c371420780b203fc02f81af058206b420987831bc605a470b8335040d017e04080ff028201642098d9f009e1af4360805f06aa0b040d58203056e358c68990af026a101c0b8872d0fca1c84682440780b2104c1aa805f01fe0b0410182b71ac606ac68981350556013c35e86c1030e062c65490cb1b2600ac12180610dea1fd438e8d0486ab017c02c82ab01fe204c04081410826367c02786bf01561c343fb872b0f0a0d540d58203080e05c400880c71a3e344c804863a880f050402c84131b3e013c055870d0fee1e1404082ab0d7e101c2a590090abe0044063863b881234822afc6bf0a9640241558407028201642098d9f009e02ac38787e50e421c343fb87850102157c6848d7702761024588810e8abf1afc8048187028201642098d9f009e02ac38787e50e421c343fb87850e161fd437a80810556062c31d8d01094e157c2048cb9219632c46d3455f86e60ef22a5c18701fe0aac0a080590826367c6b98d1f031632d48658cb11b45101e0c3814100b2104c6cf8d631a26062c65490cb1962364a1aac7110fa61ec438687f70f0a1d4c3958d9f0d7e0d540b981710022101c19a8e171c5240242048e18880f1c443e987b10e1a1fdc3c28ddd21e2358c6f68df308061b2c20b85470abe15942338de886ab1afc0c3854b0df20d5470b8d6b201206240c58e1919ce32b43078041080e105c04a43558d7e1af43608335117a2c7c58c90090d960d5237ccd8b1c52415419a828d02ea003c13c454b9bba358c6f68df30d9606dc2a3405f80b20aac07f88130282104c6cf804f00be1be43c781ab0ed20b041fbc71501550d76307840120a10806695850b1a4105b6740850b0a95020607f80590d7e0d740d781ad01020b040b683f702d240243c19099066a1bf436e82008dfb34c42248d208dbb013c36e4169835a06bc07f814100b2104c6cf804f1ae6347c0b480c7026a1bf21fbc4131bc61e0c1cd42c185820ad415b8e170f0638a2160c4131bba378c3c18d4e82db02041ae81ad035e03fc0a080590826367c02786bf01561c343fb872b0ea605a4804878304e605b40b7800f018e09fc8448d3082db0d7404082730e1e) (ReplayFast.packedGroup 6 0x62c47144079be636ec6548d131ac60c140c5860911d90806345867f02da0c5c0988169075a1a1c36082010516008420385ff9a7e17241df440780b21afc35e8c6318a6323c49c8c87060a338a100c407066a080431d44079be636ec689830519cd05b60988169075a1b040d684070e8e17fc00c8039051605b22ffc6870cfe01bc038812104c617241e1416d8d7e1b042ff833502da1b9c4d488f5199a362a0b6c6c10a1605b46c18cc30c1e062c47b463b8d7e1b045488a8b0c1e05b22ffcdf31952358c4098dec880f01643618c8f1272321c62d89a918ce449c0cf881318990e6e28589a9162d04c60b480790d1619fc35e88bd1312193c32585990ca204c46e48e6100a60ae41cd83171a42031c1828139066a071410b874f0f6635dc3928731021a06cc0b741398d823794581828704620b1c09c439b9cb20eb40d68d77194639743ac80ab0e161fd43c5862d07ba0f9c7188e5b06f612fc1de4131917a1b0c345867f02620c5c1cd9127086e067c2ff8cfb060a0d3c20345ff918e080c0b58d2a87371a2c33f8131062e1af432785990c9622f40b4807900b22c2c139839b066a17fc6878c631b9a357c02880c7007210f405e80ab0e1a1fdc395816f030e22cc16380708bff0bfc2ff46398b0615722ffc1c500a61af43278599117a1b0c35f86c104062a44545821708660ffc3a7874b06f601143d987e50e261d54055827917b60a34459806f077a40a41d3439b80f201646338de91ac636ec6898039087a02f4029830519be245a139c6c30d8210dc0cf839b066a080c20383051b9a357c1398ca6880f1b046848d2504e6325a1cdcde91ac636ec6548d130836062c18288e482631af432588bd0d8206b40988289224e0a1c14582c7003201c403c805918c631346438c7f18b62f6c62f80530572111c20d8d40826306b445e8169075a01e458591110262416c6e881c500a606b435e864f0b32262445e8fe71b0639a46588e7e82631b0c2bf86bf0d7a1b046f48d63026237b42b28ac917ee0d6458a42738316106c47942078d8615fc02c86bf0d8224e46438c7f18b6159458a42038d7e1b045488a8b07fa2a1a0b4c079216a0e6c378835102d238646df81db1c2e208c1bc85a10406346406382070c1e377438a82891b3600c400a86e10fee1c343ba80ab212e02bc707420784063464345867f062e36fc1cd81db1c2e168434385d121b1080e6df839b03b6385c2d0867f0d0e174436186bf021621b46b5850b1406183c6ee8715224e062c0cf891282d319fc1cd86870ba21a2c35e86c10406372473190cf0c760e6c73190cf0cfe1a1c2e886c30d7e1af40d68e5d0d9605a4602833502d637944939127033d080e103839b06a219fc34385d10de242d403c86c30d161b0420383170e32080c1378289224e0a1c145819f051a06fc13985ff1b8e343c6af871d1b1e0de4063818b006202bc00a8639010517fe02c830518a6347c6848d0d192e17fc2d080af1a5e08c466e427380b21bac1398dc718c6166c2ff8dd484e71bac13985ff21b91bae35f86c1151e2b340b588ea84e7016463b8c4d18b616840c588ea840719fc34385d10d82157c37585ff0406371c6dd8dd5066a183c13947198cfe1a1c2e880590d861afc3608c8f1bb234c472a85ff060a3a142cf8a8f159a44ac0b59127033e23aa203c2070cfe0e6c34385d10d1606b44d685ff061e231c2858dd105fe1c62103c67f07361a1c2e8868b0d7a1b041038dc91cc6433c203863b862e34841828a8f06a62bb2203ce590d861af40d68d770afe39742b286cb1839081e1cd83510cfe1a1c2e886f1216a01e43458207062e101c03f91270c761bac101871d1b9a33646af4203860a080c19a8d128dd71b0458d854b866a152a2afc05918ce0cd42af463b8cfe1a1c2e886f100f21b046ec8d311ce239546c5912b060a031c05e8a8f21be0ebc54244078cfe1a1c2e886f1216a1b0c35e8437033e101c3758dcd194e357c20d863b031623941ac89048dd71b0c21b8b9b196a2aaa203c6c11bb234c47388cc9080e0c1420d8335150d081e1cd83510de242d403c868b0cfe06b44d682070dd60a2418788c70a1636c47348d83224e351c66146eb970637b2203c0791ce2101c3758d8b1a8f106c0598d418062431269fc01919dd2e6e36184370d7a0c146928c971a3e106c31d85a106b22e6a555c6bf15562b3265ac6bd0b42392465a841b155a18cc5594aab95ce0ff455547198a163a0486e87189a571af436088f106a6238a4d6c67f0d0e174402c86bf0d7a318c6478c77127226b464346398c721c12694d0c3010d347602c8c6f075a1afc0b38071007600e40d090f71229337e11480708403080437389a919bd08062858201060a3742682c35711c533ee1808d0e84071b041828d1f1a622c7c1014cef84c601c22afc0590d82318c629855f191d33ae6c981c1041d339e35f86bd1bda04c4671c6cb15a52c6e6f986870cfe378c2e88b1b0e331824573460d9a9634fc3068718999b062c6644b179d021b0c6664207866a1af43608b170c1e2cec3658206962f19fc34385d10d863954740850b162e17fc666c57f199a39c266fc2ff1bb1336605e912106b9333635f86c1066a26a458a85651b152c5e35f86c1066a26a458b8dd90b3e3a122ffc2630cbe17fa658c23b017a3372651ce59017a)) (q (ReplayFast.packedGroup 6 0x1af4098864f0b32192c32d86510f0622f431384131b3e09dc12b82af05920a3420482b50a96117c1ad8d7b1ae6455c059837907a2327c1d991170eea356c3fb81c30ea635fa1adc8bd04ae41ac1ad445f866a0ad414682af0ca202ac385870d0fea1fdc3c5872b0ea609f46bf800f000a070c0ba83fd1a52182422f845d1ae60f448ab46099b560a7c65e454b8f06014402a81ad1a3d117e19a82b5055e1944055870b0e1a1fd43fb878b0e561d4c13e8d7f001e05d40b783fd036e117a204c2af0826358c6f48df11bc602f41e8805506f20ecc3b987f50f16117420c8403a08e37821adc0bd015e32f2157c445087a3922155c55f044109de02c8c6717b631fc63b8c8b056a10f402a837907a242f2098c1110826367c02c86bf026231bc70c8ddd1ad6388c12b84470a1609dc0ed89630c1e209468e8e1708121e143fb870d015602bc8358cac84ef388c223805918de095c6b58413117a1e0c70e8bf31c2e09dc2b2805506f202ac38687110fee1f4c3c287b10806151420c84af0952385468c8e21007e05540364131826209fe1b58d76826304442098131228e142c10389a9046f0dac6c5420786d6358a098c1110826367c35f86c1117a04c43c18207046e09fc12b82c9059e0a34328865b055e0aac05e8d631b060cd42858b1d065e259a157c36b1af50aae055870d0fee1d4c395870b0fea1e2c8a3850b0556358c6f18b351be10aae19a8d7f001e05d213fc2b506b637b46f4850b04ed08de2228708840f1b0c2bf86c100aa378c7268e491ae60cd42b28818826301646338335040d0446088813121f508c601f806e82230444098910e84071af4101835315650806360820106b20aac36e420195d218cc8684111826209cc09882310d8208040d6827f050e0a2c11b811106d2359a088c36d0d1619fc18b86bd0d8236f47089139187a185c1578a87152e024431586331526044437542af918e1af40b583531a560244559427f8d1619fc18b86c104f20db46af8d631b163424182854a84f32cbc61e42378d8241cc1434231826209cc09882370d820a2c0e480190d7a193c3258279035a0444118871d04ce01c2088c599037e008400c82af00b21a1c33f8c6b1b7a345c89c871d00a6031c10b85cd0e9e0ef43d9806f094e1c94096811084f3008400c86870cfe06c413c82310e3a17341de812100dd09e6010801900b21a1c33f8c6b1c161c7428585cd118e04a41de4237826208dc139ce0106da35da11bc6bd0c9e166409882af0d1619fc10081ad062e231c11b81670bfe00e40378071025a08a41398731066a01e402981c5214a1d3c3a587b30fca1c4c3aa827f04f20ffc14680ab218202ec0c391351a1109ce1578dbd1a2e44e402990a520ca3f6a11bc1310d1619fc35e864f0c9608040d68317118e166415780790d86067c139865902ce0cd430482370e630db46af423780a6071439890a5042e08dc1828d2e8e630714029874f0e961ecc3f287130eaa09fc13c83ff052243d405546098d1619fc18b86c11b7a359c89c860919551c762fd80708463016411846e78e2202aa100c13104021c744e142018402382a31bc6c3054a067c0b383350c6e1b9c38ec50b0e330db46c146e78d7e1b044ef836d0522327a31bc6bf0d82359c6558e0b0316142c47a45ff80b231ac118c36d18b5080628589c282d313ec03741678eb6376a098c6c10262350c6a58d3b00fa014c15c8167126e355c1449127050e0a2c2248d3919360a3400c803102d234a40578d3482d3016462b84170836353403882c708d1059e69d82b900a6352c03e82bf0d7a1b0445e864f1c8635342cc843d02ce0a24893828b1a72326c0df82310c6d059e6a588bd1a9a10f435e864f0b320afc7218d3b02ce02f469a41678572014c11d8e0482630164343867f0d8205a40988c6f0402059c2ff8ddc8c6f02cc66e4167826208040ed8dbf1c3201646378169075a1a2c343867f0c1e18dc18b8d1902ce1d5c373803919de1724713859d21b11b9e3618cad033e062c18188ec8c77387470c86c3195a10dc0cf841b031624020b3cd190d7e059c1818ace8c6f076c6df805918de0eb435f86870cfe06b40b38d1d04c61724713859d18010806098805918de1af4360864b04020a1c14582c70abf006403842018262386445e8e1d087a1af432785991312389c6df882300a601e45858bf3047633720b6d0471c2904c60b480590d161a1c33f86c102620d440b68c7b1b92080418b8d21060a157c6f285ff851600842ff455f9b92014c73180790d0e19fc35e86c1066a071454b8a910c6e18ac3198a93151e085c2e4874f0cbe1ecc65189a2840304c40b68e630d8606b48888d771cba1b2c10083351bca449c65c819f0316050469542018d7a1b040a08a9682db04c41a881690d861a2c343867f0d8205b418b82010512449c145819f004217fc03c80590d7e318c6298c8f18b6317c6268053060a1124018818b015e23b486283fd11cd101e3308e7119923a1420d8b9684030804345867f02da0c5c09881690d8619dc34386890abe101c01c8cef1fe201bc2e4812d077e3f941e182f5003e12e424e815d020e061c31d86e11bb234c402991348c7737c46c98de11bd642e42c983e116f1101e345867f062e1b0c0cf8407066a18ec370c60f187918ee3608dd91b16332469883050c13) (ReplayFast.packedGroup 6 0xe6c1fc812d080237247318da719e2398410082ef0b3a29e2200c39b034a05944e386c3163e080c180827907fe068c04882cc87ff06940d086bf0d82061487381a9003e1c8c1df87d304ea1d3482c43f984fa01ba1cdc93f054e0b321aec05b034a1a2c33f831702220a26038827d80761b0c35f86c1221509d658c8de2840318ac1004203918e2c7c1fe8203060a36ec3078dd88273016c0d2868b0cfe0c5c08888bd027208a41318167058e4184103c05b034a1a2c33f8317161609fc46381a5034205944e386c300fa0ffc1fe820715b60c041018437127e00e413c90590e9e1ecc84f827484f30dac6af42758e261c94055810d0186335405e8cf482cf1af43234139917a016c0d2868b0cfe0c5c0b289c70d861af40b3826f224e10dc4c4864b118e04e40a0c3fd15b60c0410141399b92050409c8e6082cf016c0d2868b0cfe0c5c088827502ce0b2213ac05b034a1a2c33f8317022209ce01e8ff0834301440298d0e82db014c35e800f0e06085a088c165138e069402c86bf0d7a318c63d8c5b18a6014c15c807d060a044464784490c1e319c8308289224e0a3462f8c4d015e00c469483fd03522b4c3658c86822301f402980590d8222f463f8bdb087a02ac38787e50e96044410b81bf038a0a2c63341118d7a1c0a02dc1110826016c3064167a0d60a9a098c25700e1020635e85b32261016e08884131b3e0164098808118de38646fb8ddd00b6076c307816700e200ec01e803903420a8c86990f71195059e0ed84131bba37dc02c8c6f04b6094c3318e271b360a8c32a828f1431016e6fb8d6b0176016463784130dde1af43c18b311c2e01541bc80ab0e1e1f943bb83f90c96193c32886590b32389c1d983cb1c2a00fc038822904a6016a040c13104e604c408884130d1619fc2ff808102da059c19a827504fa01c412d82530cc60a8c234835d04f243021aec6c3080210e4370835b843a3f9213ec1110262104c37785ff0102059c19a82750de209f41ad82530546430433f868b04f31d1c18882790dc20e6a1adc35b0bfd09f619a84131b3e1a1c33f80710452096c12985c706ba09f4200ce1107370db46c541fd838e07f20b3c41302cd05b60408111026217fc20986ef02da059c19a82750736096c12982a3080610242038400881310f42248e70880f1b0c04b90c1086606741bd806f01de0e9a200c111082604c40b383350d861afc36084370802205c40d83fd102910060888413026217fc1cd825304b608a40408167066a1bbc6cf8401043a0da413c4403854619fc11482751b3e1a1c37885c706ba100486086c3033a1afc33f86bd0d1201bc3a38157098e18e2200c6c3086e101c13ec27d0c1e1b8a1cdc111026217fc209816706b70cd413a807082db059c1cd87191c15020608881310bfe104c3778d9f0d7a1e0c0b6864b0ca202040b3833504ea01c4114825305460d74200835b04fb09f42018d670162327a201c0bb015e32aa1adc35b00dd1006222840086bb015484d8dfe86b71b0c35f867f0d7a1a248608097033a1d1c231815708bd09f6055870b0fea1c0413e8d671b2e32ac0c580310526020a13ed0d320ad09d636186bf0d8200ec01c81a1007e43dc21c88f511ee0ff447940818d7a192c32784130c6e01fc01c81b104ea231c2858719010109d610e811f00d905b608883f90263044402c86870cfe04c40b6827518de095c1ad82751c3204442098ddd02da076c307805918de095c6b5906b0c7509d60b6813102220164343867f04ea31ec12b835b026209d4201805918f6044412b816d1cc6104c6f289631b3e0abc72c8ca30cc2110c055827d06b9100e02881ad1a410d7612b870d0fee1d4c8818d7e84fb104c6f2805918f606fc0e182231b4e00f438e427582da04c408884131b3e1a1c33f827504ae09f4201835d06b71024157865f06b5117e263855c86bb028c12b841312c60abc328845f0c1e0d743fb87d10c7e1664167445fa0be362a201c2570826358c057906b195109f608884131b3e04c40b6827504ae09f420482570806197c15744098d8601c400d8039007e0ef421c855308cd100e343867f06b7171c167c55f044509f608884131b3e04c40b6827512c60b3c19a82af0cc209f41ad8cef0b72006c1df435b8d821bc405580551036183c72a427d866a095c38687f70ea60b24146827d1afe06fc0e182230e3a00f43078db8859f095c20989631be637a422482cf1bc60abc3308d3f06ab16e411142cf84ae1afc35e805506f202ac385870f0fea1f943c58777055e19441aa8413078e100a157c257059d09d6209896300b21b046478c670892183c19a881b06ba1fdc38687750fa202ac5ed81ad18a609d463b82af0ca2197c31f8c8b0b322c447f281c718e6317c2c98b26855f01642098c67066a183c3608b370dc616e464582af043a1b82157c6c1166e25b42f58b2684eb112402c837904ea194432f863f0b36322a13ac6c110361af459d8059166e18c41dc84ad08d615dc641416d8222016435e88bd0f06192c32786510cb6166413a8c6f1c322cc470e8bf31c2e389c12b805506f20f441d987730fea1e2c22e841902d909d608886bd0262193c2cc864b0cb619443c188bd0826367c35f82af1bca39646518e451cc20ad402a843f07a202ac385870f0fea1f943c5877708c209d41db42af8222))) (q (q (ReplayFast.packedGroup 6 0x3afa383c0510e0d249e02580228ebb162435a8692858b106c14b80870eba0b1248bd0a30229244e2998091034524164378160920311bc267849491cf11bc47348f788de133c29e902f092923d6267853d0a8623ce2b588eb8dae200a473c4cf0a8612543ca880091cb03b417b48e38bde1aea465c0f505ed231e29483508213120420041038212005c08148bd8dca1ee2459c383077d0eae02483a487430e8400d83aa874710ac1be83a290db14ec2b548478a4611ec20148258f26124a411c47b06950ce61a9833890371afc363481985b60be240bc2db05ed205609188138d6e132a3fec2d90fc91fe635b83108fef11e41ae47f588f2100a3f6c2d905f11f9635b812306211f8e3b683448fc3149c3ed47dd8d6e048c27c84c48fb705f420045118a7614423ecc4710faf40b43d447d58a4e05ec20047d383e61d5a07cc0f906951f46272849501a6068a3e7c6750d8d1f3607784028f93036c0ca47c58d2a400a19dc33b0ec31d8439947bf85b60bd20c9c1b70325144e23885128ef7014c3bd90bb13f642fc00582108f7b14941ff47b5882210541be8ff48f670ecc58280648f6300bc02880af0f4602043d5c9690e011e8e0c780828f431a5c0ff4799805a02dc12683e500c91e3e01683cd07661e1658280628f0700e404a478184be44f23bbc03f19dd1dd6182810c8ee702cc019841f010d1c6e024871a8edb19f4363476b8d2e1b1a3b4c52f207d1d9629886c68eb70e1c1c286928eb314ac219475785b2401a3aac0c501bd1d4e181810c8e9f14b4363474b8a6610ca3a3c65b059505d628481748e8b040408480cd200d1d061ba83b081bf00d417780de8e73005c03747358606128483282148e6311c428d472b86061282394c567037900562da80148e470dec25c83bc8e2f00841d246db92d21c5a07fc6e101fd146e36d851a8e43105c22e471b89360e9a38cc37b074d0e060a2806086ff0e041bf86928e2b018446284a08e271b5c2b44711807a01ba18ac13509410c36186868506291c3e85b83b287f7113c1fd470d80ee34a2385c05319b91c2602989168dbf015436f44c389861312381c0f11fd51bc603d8d7e8c5b110431646ef80aa43aa375c077222905ce03b817280cb013c0324061809e0182033c04f00cd018e027806280d3013c034420f80a6083a043c077010d022603b808884f701ec13d417180f205c20bac07902e90ed602a83b4876701541d9408380ee020a202c07d08090ec602a83b0877301541dc43b780aa0eda109c0530425085e02982168423014c108421580a6085208bc051022d043e028810e82270144089411580a20452042c07701091ba63f687a08dcb1fe439a44a38fca128a371c7e50e351b863fa87dc8dbb1db43b546db8eda1d9236cc76d0e711b5e3df87bc8dab1efc3d546d38f7e1e8a33bc7bf0f3119ce3ec87ce8cb31f643e646478fb21e0231dc7d90f8912963fe84a48c731ff43e446378ed21f5a306c7690f6918263b4878e8bff1ecc3ea454b8fa61ec228fc7d30e8114763fb87448a371f8c33945198fc219ca252c7db0ce50056374801489471b9400a44a1818e0436028810c893f00e4036449d8d7a410217cc69705f1118635e86da88bf1af436c44138d7a1b521a2c6c10689102635e86d2880f1af436b44038d2a127a200c6bf0a350ffe35f851c87f31afc28c439b8d2a12921aec69509410d4634a849c86971a5425142f78d2e0bda17dc69705f50d1e360834a86871b041a342f58d820d0a144c6bf0a3d09fe34b8ffc84fb0e0c1de405980b2321a13cc059190509de02c8c7e84eb016463b427180b231ca11bc05918d5081e02c8c668407016462d420180b231320edc05918ad068602c8c6e82df0164645416d807201ba0b3c079018a06240b7414180a60c147ed41398606276a088c03d201902ae3fa872880b7016c887805b06d22772040c0c3025e043202dc05b02ca01640558111045209c412b808118dd044602d805902220a2463741118156016c0d281650d1619fc18889c70442157c040c0ab0826016463d8c670102183c647408180fa104c35e8783117a020438182768157016c0d281a102ca1a2c33f8317138e0164088884718de38646df8d6b00fa02ac114825d04c6366c7138303038204e413790610e2a0b1c057816706a2076c84c859d19b904e603e8dbf1616377482c860f0e9e076c3d988bd0e2638745f9895681570164637827d1ad636fc0b28847034a1a2c33f83170d861afc360868900da02ac893828b003a06140d481a31c46055c710857d098a0c0c4ad856315b102ae02c8c6f04fa01b4096807d02ca211c6df81a503421a2c33f8317138e2c2c6ee860f03b622f470e8bf3087a02ac38787e50e421d2c181816d0219044602d8165034a1a2c33f8317138e1b0c35f86c1022209f41ae813920c2449c14582c7003a06140d481a3028201bc0ab857d08d50506361843704fe0504463413980b60694345867f062e04441ae82630d0e04e42e4825d04520d441038201046e0fe4096815d04fe06940d08165138e1b0c33b8689163e080c180827908c60ffc0d1842f094613fc25381150e461f4c3a6905919d508de33f86870b9209f40b289c7034a1a240d4806f02ae13141e18275046e183c13f42018d0e19fc08882630b921a2c33b825d05ea08a40b289c70d7a) (ReplayFast.packedGroup 6 0xe0630a8920832b33e46728ce919b633b462780330572112c056870c83071494205807f053610ac213808f030606521b6c6130c2a30520cac6bf0d8e060419d8195176a18545db419582ca09bc0ca836d01b6185448c436d834e0a2c00e810719a633941b68ce0832b246c0ca8b208677299430a8a6683070a6c03f85170d7e0e040c18d19034a069c0b2826f0d8e0cec5df8675080e1994334864f0b661c742d884cb09fe18d42b0cd0f0ac2159c6c0433b961a2424169833b03252efe3098615177d347e5e38d1d8c362ef268cca530c2a29520c1c1831a270a040114a319e3a3cbc2b28f3290af2184190885687030a6c1c0817f020e28c262fc32912452ca6194892a832b036c169833b032928c60d385170d7e1b1c33e8675146206040d28023039a0c5c68986130c2a2b844908c5f1651344e1948bdb9886186c61846359a46372c6bc8e1b1c0618d463e4a31834e19d420386690cca193c2d881a50996259c27f8d0f1cc90e0628b86bf070200740c1828a92cf133451885610ace259c2488f1e94632f6c7dc85631ecd28be68c8a310d361a8434c8317145d0e0614d83811a2528c668c86bb0fd21d8c68e861514620ce45394d1d94660ce453f4d1994e2185453e4d1789ca133c52e4d138cca2cba687cd7d0aca39ca1c0c29b020e069c1c04d0d865e253a684ca7d129e0c8c51443818d8e19d4203864b0c9e19a42cc871d0b6216cc67d81a5099613fc6408dcf19ee0e046934cfb89c613945224bdb89223cc42b18f1a965f2cbc536861314dd2cbe30d861514f510162248404935302e45ed4139847204e24c4c0531351075627c81d492af0cc459747a380562622378c5d712ad00be01787a2856b0ad4378462d817a18b2377c2b70ddd1bae01386ea810b00bc0424c6b8a6631aa3edc5270fb50206028808082e702b40b94cf58d7e1b040c2801f082a069c02d4cf18bf60efa677c17d19d71004348834899cf0b841874ce3803a005c0ff4cdf874e31ec1d242c1826a0b021c0c3030276030c086802904721c942da89fb0df60854050838099bb23140314cd98d220c4a66ac2db06891ece128904c8dbf1ecc36f4ccd838208b41074b9d808e041a58fcb1f173a187430d8b90973b2c7c617862117392c7e3098b1e9993301474c81331d25330e2948402997b1a9c34f86a5188104fe602813f028e3a322fbc5e90bed177e2f485df0be630aa65cc3290662216265aca3d16a2036c47d4cb181b6239a2fac5f716f217d44bd45f78bee17cc4de4971872e0e544b845d58baa17a42f38b7e8bbb2de42ee8b72995b05540b648c983820ae410744438166110c38648c38b16008a45bc69b1fb21b320f2c5b1077d07860a480b500c1077e0f281df1186078c46441df83be078446d41e5916e22fc0f288b89957071c1134ca989aa136c2708bb8994f006c1de4ca38a66068a64fc52f0695326e2388492992f1e4c3dc8570845707041154c8f8af21b1a251cfff0771082e01780770186021405787050e02424425186e104160432645c4af021d02160c780af0109321e29887f48c6b0c1431a46f38de61aea11ac0b7046a0ab437087070dea000c0304c838566431a0eac6b703a908ae1158b9698ff32041ea8c748b9f1a5c7f142c185720b022e5c5cf0d02172a63dc52f0fe931de63b8f51031a3bc263bc18f03123b92639c69b0d9931be18282b9122d31ae048843a98cf319c7488e8703163a3a633cc671d16063474d4c67831e06247444c6385de165a3d9c013000a1eca62fc34f036e036c78a4c5b882e0ea262bc46f2065314e292876a8f1f0dd43c74c4d827e3a5261ec1371d19307674a81331d2130160a4814502763c1208bc21720ca045a600c4990d8d1c4e368871310052fde3d082a697e7098c03a4bdb8df61de41e983b1000e018a5cdc1cd15160b1c1424b97855a1c2a09cc13b02711b7e36f821097270a2c170834497070dd41e483b096fb070415d821080e700fc03947898b72276a31fc37d08191016202863f0bfe1e2259dc483166b0e2c3494b31839a0a12597c32d064e254a58fc6170c2a2e4a58ec555080d223e58e888f10660364483488f81aa036c4474b1d90ba236c06b8a528fbf0b540b587de96371b043634b198c861ab42044b178d3a1aea58ac6b70d252c4623e83a49617048c35b8b0589020fe445984ca96071a6c35d4aed8d6e1302286c53b0a192ba604882a4893b1ab424e4adb9fae1b3a569c397159b146433b8492959314cc21b4abf8c4e1b3a549c52909ee1fd2548ca9315223c540c68eec95272a4c7a64ab38a76143a555cf551ec6062c77f4a97804e018c889817295273c240c78ee0952306240c58eca951f1abc2034a8b839a088a543c3e5048e164c4bd4a85a1c229e6462810c9407071c1288222930f26544c3839312e50756091847906a23f9426341d383a6075434949df957e136429c89dd8f4e1ee42b549db838e095411149c7818e1c1a4e1c40f082a26b6292810893530ae485f4989845e07040f4496d81e20bea09ec13d0229259e4b385610ace3daa4b3cfbf0aca3da2141c29903920a0a4b1c01f0eba18bc080495b807a01b24abc5ed0bce2df22eec5dd0bc2175c5bb47fb8ff61f9a3edc4810fb524fe20d84191d9924e62c2858715bd1e163c283b0858b170c113403180620b1249bc0c3018e)) (q (ReplayFast.packedGroup 6 0x15866b9861514e20cbc4a6419582f6105400f801b020e0df41c583890d8240241fa8417051a05941a0833f034a158414d8299058e1e94191832b084a197c32e86c700e219d426585c709fe2e6c0ca432b882e10ec36286930b5e351c2d78699003e006c08386150ada26c41958c168adb15bc2b68c5e8adf259c2e9865b0ade2444491851320421aea2d7c01f0036041c6a485af165215b410545af8cb62ca4105856f81b6259c0db88bd145e3b0478c8f1f1e463c5478780b3006e015422582bd0e1915b64b380db036e28bc4678f0f1e42164c31a4323803e006c083837d07160e2480483f50646109432f8d8f14aa3384533432388761b143498699064615bc6c188d711a6236446f88db0ada22e22b7ca5514c2299c4a78a6d14fa15b628989672042238a191c6b10d5e342458688df11720c8c466456182f606941a0816505021b042b08511855215b428887a5082a007c00d810706fa0e2c1c483f503fe18542b784511a9616bc5f88c1716da2464289847109d2036c3eb45af9a8234fa2b7c43b0d8a199433486930b5e098432781590d5e1414447856f176a336c518456f9aaa259c51845118ada0aa40d2833f0682059414086c10f4a105400f801b020e0df41c5838907ea07fc3e48451084a36044868bb112122edc5e58bc916a606dc29d851109de15bc69cd0230f6d24361058d3b117a2ca2470c693099613fc4868d4f099e34e467f8e730a7624523e4c43b0d8a199433486930b5e098432781590d5e141488687c9176e238451847c9965234c46a7456d8f4a10540d2833f068205941be838b07121b0480483f50ada1f242128d8f9a2e1b1a6c1cb0d0c2a1adc52f8a7314ca289c6abc53b036e0d5c7b24d178cea132c27f8b0d11b2236c46888d31a2e0e5471b4b0d8c2a297c5328a71161a29623e4c2a906820a04360843b0d8a199433486930b5e193c35787c8961b06dc4ef494b865e252a3e4c01f034a006c08381ff04c213fc68c861502b22994586885c8adb1e9420a801f0036041c1be838b07120fd452a8a6111ba299c28987a90f4e1fac3dc856c8f4b118c3da456d836e15b436284250cd21a4c4b385d30d321aec53e456d88763604228856d14fd15860bd8415003e069419f801b020e0df41c486c12012109c216833b0afe15846c147338c2a1c745e18bb5120e1e945d7471d8c6a1f2462f46358e66408c289832917fd15862bf8d810cca19a4363864f0cea1c742d984cb0c6a13fc2b08d569b07006c6c147a583261e942884d8b8f4a1f226c1cd810cca19a4363864f0cea1c742d984cb0c6a13fc2b08d4f176d36063e7840686771994334857f0d8e19d420384cb0c9e13fc38e85b30c6a158419d4d7f8c2a29920bdc525030602440bd819e9af718545954d7789ca125a6b9cd0d14f935ae1d785a28c23161c31986109acf0d4c59546078c0e1b32697c395202d060e0c1881a992f19dc3f88b0297af133c06d81b7192e2402486c90d17ae34ec697481b8a4a100433d881a9ac70ca46a1c6151a852f8630a861317c1357e30a8d5d8652354618c8ae29a9b0ca418c8af099632cdc6aa8329124632c45f14d299a3a2f241908ab89a3b33fc10583291a39349619088ec9a3b24ac6588bea99ff0ca46234cf994e233961908a2683070c5c0c14c15865230d259bc32918710c5e6a881811a52349435f8525034a1d0c59081a71a9a192c363867d0cea0c5c59b86150ace305467280db177d30563098c36966f30546ad8b3719ca036c68e4ce599f233943658cfe966f2cdc5778bc706b2036c6724d5b9866186c6224d518a4a2c845974d4d8a4a34d4590c4630afd082e1948c208307082c0c18181034e14942058d511a9a108c19d8d291a4a2c846abc6151aab0ca460b4b21976e246c6118c1316422dbc06d839506a63ca26a6cd291a99307e609861b183d35460d3833b080e1ac46a88615182e0c6c56a4d5198420c6c56b4d4f9236304c5b78bd701b60e542688f2c9a9b0e9c21d491780a2245a418c0d901b620c26a5c329178135261948bc899c329b45208ce10bda29f26a3c615132a0cac5e04d438c2630d26a0c4e309ca2de269fc8bd18bd34ee27184e51701338646e8a6d148206dc1ca8f6c982b247c30d8928945f036c4678737092d233e0db81908417060c292840b0d7e105c0c08d2919c2108c10587cf119d23865a984d71755233e0d38d291a4a069468c846b0e861afc3638a2f077a13fc839828d058e01c40cac19502b63052105c1811a52338421181830a4a102c35f84170f9e082a45ec0db1179145e46f83211199082e2358d291a4a069c0d285170d7e233c47087430d7e1b1c51783bd09fe38dc67b8cbf1c96373c7398d271afa036402a83750896082a517c6bf0d8e19e43a18b0520e6197c32e85c891c313342618d20919f09bc2038743034a05943638cfb0cfa0c5c51781b711c2233c46d88d106a60e547094a2f8cfa35b46b48d071aba0c145178591144d22f60db8571117a064269cc0db036e334a69ac45f080e1ab43244d3181b606dc78983691e2934be06d81b71e3934ae2b3861b123d06566488ccb00a20652694c0190515349606581069a43138c27284cf16c1343e53e8ced864228a2670c1830a4a10ec20583a699b704fc44984d9111530568868615111d2c362738cc892430ae438645678c26) (q (ReplayFast.packedGroup 6 0xbd2053c41507121f2480480a7069a069c0d583490d0a132c69440a7814e0bd214ec17b006e0a741af88cd1a1d0a763e482f505c222f20c1c349034e0bd20bdc0370a4a060467540a78d821db204ec61514a500de0bd86110f9e060c308803707ea0274053829d08c60e0403c8077104e204440288211b16144a14ec09d01ff14ac2bf40a7862e206a04ec6c1006e01e403b809d084a109c0538c990d8d029e518809d067e0cac20a801b084e109421186c1006e01dc2888299058e1b1c32f8071195e32846628a871895027619d83231462402401b865101fe02740068001014e01e403b8417085a10a47728ee71dd63b8c1e3845d0f1a42ec872877107620e6425484af1dd23b7414e81031d7e3b7c2b2883110190a7604e800100f201dc096815500c63a2207fc32314624024360803700f201dc1fa80ff082a0e241c5837d0f9210ec14e8341067a06ac1af8733119d0d0620a801f0036041c2b6432386460cee51883f511ae0db2195c3f51a6a0db2191ca310646007c20a4323867610b4518891f067e0d0414086c1006e01e41468023034a144414c82c707160e24214842d20120fd419583228a2306941a082810d8200dc03c8510867728c448f833f20121b0401b807900ee0fd46c0841507120df40d2843b05360cec399c7331052209c4168805104220ac06d87d69463060440d4a2f83420dac10149b78bf217844db48a1836e06cc4504a238cca0b1c30047c58a5e1f124efc32116f1259e2978695163525162f385ed148520d60db8834925b15ac80c86ba925314f45e74921865230c248fc01b082903e6297839f01f1245618d8ae092230c8454f488f9a320ca44478bc8921b0cbc4a2403782f600dc3084907864a272a471c01b03fd23861908ade91b30c9c45848d38906008a01bc7cf006d223e30a8bc08fb3125406989128fa30c8451147cf812214cc0bc819e8cd719ac35d47c188e214cc28687a90f2a1f4201bc17b006e1842339c7c10b2d194e35a830e8c230a2c01084148adf13942748b6e8acf0d5c514426f8ce2125201bc03702f640241fa88d70c9609ba1c0c6131ac6223a137c36d0a561b047ef86c70cfa19d433c8b2f0702184c6a18bbf04de159c06d86150ade30dc5fe8471092a1e5c33b86730fe218445818c290ba6171a2b7c4cd09a613045f043819a3e0e045ed8d2b1fbe036c4698d5b0d3611c430d856f092a1e4433b8fd720461fc42898b0302ca194c1a2834d0d9d15be26684d309822f7a1c0c32918850db6597856f177e0db4309838101b6350c30a84e5186e1f645fe456f9a3e307c3e788d9122a24b4495856f123d236606d861b17b62fec3eb8c328f9f311460387cf18861f5e286847109ca1f5a2b7c69b09ca179c2b748d7965e235c69a83611abd235e69a83611a9a2cba46ac1b7032d1f663ec850c91a7186c5fd488f8c2a29ba412c61514e51f8e1af83108f9f24a406d8bc68f4b13642778b4c8c6b0c944de456f8d7611c446a450d88e214322b0c4710a1a13948108b028a2f124c25883c70ad1065601182e9017f1214349405580960e9a01bc17b082e065405f829b05320b1c3d280ff084a158401b835f00aa16ba059c7e3184100de20a801f0036041c1be828120120a345c982210b5e18546a580371aa9015630a8319064a257201bc037064a22fa01bc0db036e3c547878f171d823c7c78d8f191e2200dc059844100aa248207fc41506fa0e2c14c829b0f4a0b1c00f801b020e0e24360900907ea10ec36387c90cbe19f433a8071068a0d7c0d5815901fe145c30a888f19ae33a46278a8719f9145e4708d4881ff345c68440bf82f6065405f829d0f4a105400d828103fe007c08388250f9203fc28b86151aaa185420a801f0036041c2b78907175e2f0c0db853b1de63d4c0c68f1e8adf185420a83890d8240242b7834d03561f3c31a451784161f2428b835f11a60c6455c48d399fe2ca40db80db06523c7c3f1c53b1811145e36087e281ff20943d283f50a2e03fa412c4250cca19a42fd864f06c6101c34283448a2f1e943e48d7f082a0df41c583890d8240241fa8825067a0d7c0d58d170a2e1a4a412c281172623323e4c6c106c6360207fca5514c223745338a6d14fa11c40db84e50f9203fc33286690bf6193c1b18a8e81ff11442b88a410f720e5441240bf87ea05ec804841507120e2c1be801f0036041c0ca86c10552109c216857f082e15b41a6833d06c60d7c0d588cf017e18546aa8d4b0ca218d407f8fd50b8216dc33340bf84163524328841711c233fc05f8d25125502fe06d81b7017e239c78f8fd50a761acc5e848cf919e345c3498d7f0a2f234c28b48d5a0421432469cb0d036e18543598a5f14e6193c535853b0c663dea467ca6111ba299c5368a7f0a7606dc7ad85951ed515b614086c1172636040d888bd0ada18544678bb51832305c56a8357066232c409088a0919f15bc4838baf1786355c55b456d8ada2edc6108c2315ae0d5c1988d1d0242228a2b6c56d17962ae45d88d57121122f645e88cd8c2a33e245eca6111ba299c5148d5714fd1f263e488bd161a236245ec7c9161a235c46f89df11a91f265308a6714fa277c52d40ff98be02fe06d81b71e3e3c6478b8f131e223c6c2208055078e0ab405f80fe8c6b132c65845af864a0ca44e2456f9a62317a2b6cd311651) (ReplayFast.packedGroup 6 0xc6c5364805911e0bc457688d7111e0bc430c833110a60ca481a880491af223c17888bd11ae0bc444788bd05e2223c17a8b9306422adc56587a915c92bb617082db117b0ca4672488f917a0bc644782e1178e1854178888f0c2a0b6c5764bcf8bd22912472c6b30d26230e2c488c2911f23944478615041528761d5802291cb223c30a8a67178e0cc44724a07873a0d2a259cff3096519c6338850e911f223c1948bc6925340a452a488f911e18545764825904a24a2447c8d7178e2874503888e979707bc0fb8022940f2e4c3d48a06943b0bd430a8a1c978f286c5094bc38d6e40f25d8c4830eb927461948a6485eb2ec44e88bc305ea0c844ea4bc39762274430c832105ea2b7a5dfc32914a52ec64e88a13942618646184ba7835e2c623dfc7bf201e09fa503c6230c2a281a50dc6230c2a286a4e8cba70c4618544e883291435223e311888e974f1a5c5d347d18fa2304a5d7c6a508ee15044f086d0811b02346514a118a6e23ce47986d08ac3158430986190c2a284244ac53b0a7a22523b6c17d0eda1f825d3c7c10f9d2e4e0be8b92973f1d6c1e24b9b89e22d525c8c47117352246196889091cb23944514adb95b61e42531c4830d251ea629d847105b613943ca87a91002298c81b8165069a33523cac79517212e6e16d8b91972212525c9d01104fd2e4606982f6966b1a8c5ae4b298722405a55ac4810f912ace3138408950f11c42874a6388e22aca518ca311415294627284e909da21da4a0c321065e2502518c4e709d62dc2516cad909c62a9a369c6d3148a29a42718a568da728b467d86d2945b28ec2748a5094332ad42748a9c941f32e4522832710fd208618c88209417229c4b3c87f09c6224a4a4c3251091215e41288568f4b259c69087a5129128164b38d21104e224c6548bac92cf282c502896694172e9c5dc84dd169d281626984e916b127d61de85ca92cf2dc42688bd892932eb426b8b549253218418f8a2c91af03ec17b482789e61364277887485d30ba427084f516b10ba643b84dd112d0b9e17382e9004520961948319064e21a2410c32512c1206e20a84388ad315a430c8613143d20461fe8b988fb3150463947c9877a17323b6c1af20391b56170836106890bd617083610d620bd22b4cc430c3e286a2b0c5610c3e186c5074561985e188c50c450d89de29021fac53b1251029e34a80a685eb209c17a43ab8d6a162c34943178a8214ec5ec40a78a622c6a01bc0a7006e259c20840ff88aa15a2053c0370d2a148c58d409d8a4611ec1a8884706fa0eaa01bc0a7013a2ef401b862313e9027630a80a71a960274053c0a706820c5c51880ff1a1e248440880a7062e0d042b3432388de2f4a18bc0a7068228c407f88050c2a186440d40ff8eda1f22053c0a7062e2c3407f8410814f0c8c18b803707ea287405388d70a1a304c3118a0a8a1b1a6c286853b09ca158436a87a70ba6200c3dc86cd104215a2053ca070c462fea01bc31708221db401b80a7163619f40bc83488faf0ca453647c18d823f8a3b6c533014d0c8e18b8323161a1f0407f876c8f830c8c18b841108c600dc0538c6b01220df402a82a68c0f18cc35186cc86470c5c1918a87100a23341fa86150f82181c3e8c6191411181e238869b0a1a14ec3eb86d505da200c30385188f8318645024635843a1f42191c32316520ca405380370c6a2ba2191c825062e0fd419180a70f82298c53484710a1a1ea43ca8cfb0fb11f0618b83f5014e00dc0488ae9058e25243e0894a92930cbc4a44825904a2ca4053803706522ba4163890696530ca42b64955865e2552586c46308212876619862314392bb631189d0951f139456a4a878c2a186450a4a31862e104231ac2c70c2a18d22bdc52b0af527ce2578ed693e31fbc4f7c6590b45273e2c386331ad5238e47186190c462ef2471c9f3111f18544fa46d389de28d228bc6d70da619dc352846f0a7a145a416c6b506250c5e18b882d111e0ca446bcc311023188c50d42f18c462042137c26f05e1233e35b81230989223e18b888f119b185445ec6191425223e18b8831865220b6402882b93a2188c536457b88c615ea414c4630cc1209e5988ce6900b1854402482188a2189c330481b8632275204dc0430135204618d89d6901b0e2459a48058c32273a3e7c76d0f9d1f4635a8ce68f9f1f3c311862113e11f3e507862517211dc63b68a1b0c4a2e7a3b6c6170c2a18644f747338086025214ec733053a295a399c3290fa11c762eb8b1683970ca40e54611885230c22b6c6170c2a2e522b3c32919d914464098aed0246141a212c1d900fe0aa21a0c3610d62101a18bc341062e1444212451389a613a45af45118c2a0ca4214c621173d10961a0831712420ca430b8b94871729b41c0c5ed14810db635985c686830c5c1a043438ace29fa1a0c323067b29b419dc62114950cae1c1840e8647185c30a8a48862f149401b8cef014d0a7618c8aba83970c944da417b92a60c7451640a7806e05ec053842d054a0a9c163829d034e10540e588e2853b0bd4173891f03fd029e590888f006e05ec20a837d064610ec03f83890f9240241fa829d062e029a191c01b0042109c58d82a5058e2fda18bc317069a069c0d5832306910c5e1a18165062d0c8e34284cb0c2a32c218bc6150e39029e01b831702f6029a18bc2e106be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371e0258db09b7f186c4974dbb8dea01823b7d06f0edd10ae02286951ae2316401480670dea41bc0428dbb1aea10ac1d44dbb810a0dcc1be83b1087e395a6a8c22704c9293e34b8d5114e1243e34b8dbe915336ec2668da7115123fe34a869716aa291406d88fe915336ec26680d30d8a1a5c5278a5d1152243a527c6950d2e371c19484e9149d371e34b8329146d370e0d7857c9b7f2974487c695175a036c4874dbb8d2a1e9426680d31b7535065e08d41182d2ed62748bb49b7b1a546dacb6d1a822d426cfcd9f0d7236d26ddc12102b92ed62778bb49b731b142c14db5899a1a546da8da7129536d62668da7099a034c0ae86950d2e048c3694db18d2a1c626d3c6c51b4d36ae3108b489b4f154c2be4da38d2e21842758a4492171a5434b8a5711260354485415b8242056a6cfc0d30d2a1a5c35c8a5d175a036c48784cd0d8a1a543d288a98afa06a4417489b9286036c45d4895912a226c45447658d2a1d926cdc4b904f9033606680228f7b1ef46cbc1a907f11c5e00c871697f72fec0114d938d5e156c2034d8f88f2362e35b8123098d12ce35284b30da1360e23786a50a8614f426784b2812f00e404b4d818df20df402d47dd88f21f726bfd01508de407a6b9c65b0c910d2e298834a8eb3118c3ac482f8d8a06720c6c839064220ba0c4c1891a66063c64c4189831a062464e4d6b9ad606340c48eee9ad73b8c0c78f4e9ac73b3c78c818b1e19357e2f88c3499eb00ac67a424d849a01a26adc1370292053474c4d578a5240fa6aac24f00c133d6120806083b733d40ed461f8c3e186c4f24d4f85aa0cda61ec143180a30f2394c0bd0e5135360e682209a9700ec80247398e7204aa3bdcc111776139461543b387060f12009c77b07660034009870a9a9305b41324d47819204aa69fc12302c134ee07a82fa9a6b14e42b54d31992e2d3c5e14d2b887a1172694cbe90046038c17b4c978b120eec2e64bd388de134c64b8494967f0b645e98b3e9a4b03ec8184c538d221a14262475d8d2e1d72617c21d06192e0e35f8c5280bf013c02f444584a64132062c029018a062405a8171185e018a1bcc44b1705021622283790761020604287ab010134863538acc8f9b14c43e64d1f89de441481d4d1d81b6125a68cc0950551345e8728062961b2c343da4d098b86088a67fd03103fd04be0978c1e93c702444f1402f815e00ba11bc521046d258e010896287f70af41fd4c6f80a631ba67dc051211d33e617f88c893530f7c01680628f0b04d44d483d30b6a340400880030f0933be03c89c699d7118c2074ce7858e07cc1364ce58d2e1d3a670c1f3200d2e9e5d3849c99b72ab465cc62115bd32c6069815890cf0cc44334ca989fa330a39bc1f304fd035e23880d7092a1cdc81c4ca3836e15aa62fc64f0cc115be2b78b5309de2eda3fdc7fb16052ee60938bb897f72d3c5fd4c4582360c4a61bc2530625215e35a821d0f91209642b8824985f41e437b4bf589da13a443a49d38d36274a2e0c5c10d25298e0ab826a90c70d4c4314a198d6a173244bca19112d25560248104862f0c5c4aa8bf491af1adc5314821997a208241dc8d7065220ea5e9c1c717851d7616c875c846f15340844207846e081c10040bf8d6602fa1a2c1a9035e0d1258ac353066d2ad63418ab493eb120458a4249979e27d2103d06104920a4410343fd97a60ff45f54c2386fa008a60fc0c3021d09ee307827a8df31be402d4c1986962ece34882f695330c4c0d5830e943328642778a9893a732f44e94b3f84462f0a0bbc17703392a7625789c690972cfc1a78af886470cbc198884a85e30bc41918bb295332a6454e84e5154d06c6233866882f305e41af811f0361301e5f482f697fb183c20248278652250a174c82705d12436194890c97f71adc05f4bf181ce008a5f4c2dd05be008a5a7c2e3169d2f860d6816097730efc2634b9b85a62b325a7c2e5004528c6518887309e62d3a518c4ed09ca21da11ac0530469282e22a857092ab14f45e9494b9462282c5cd8bb88397072c4a5490792aa0ca44834bd18d6e12141728692959311dc2a09032919f048c46784c909060efa516c09115912526091830c913f03b417d489d8a0e205427f46d38da60ca418c8897945a2aea438c34f10e1225644a889d0a82225a44dc89f0a72226a46bc8d712ae252241dc957065e20ea434c869063a0c7c424486990d20cb44b04b9393320c9452b4af786ae0d4c54a40cd819a033c349495592aa2a0a4f1c5330871252e4a58a689283154c09484ca90431a745f4417b928220840bd49418652250226acb9315ee13ac26a8b60909f1ed47fd484d909e13a4276884c909f278c27a884e911713a427a888a8a2718542898b5309ba2eaa5e7c6b30b912e4e5d6889309be2d5257bc87f09a22262576c4c7035a13024f0c69b0d422bda42bc33110ad274e3518be691af255c43045af8b5e29f2447cbcf1501214e2ec8c3e900b17b42f785e713010ff61fe8b8a8faf2f2c803476d872e1db2366c6a50a8211dc4f086cc8fa30d8c0bc83448edb0e545a442f58c46274a178c47108ee2eb2053c2f10fa2029c178880518620bd46198bbd0eda2fec3d487d68edb1db4170880505e230c45c987d68edb0bc44028c3105ea30cc5de8adf0eda2fec3d488528edb20141788adf18621db43488b9310a7) (ReplayFast.packedGroup 6 0x1ec46b6437d851a0b1c01a807500e200ec83581c9054e006c0a180190cea19f434b83e106fa19847328d0902aa2166189817a86fb01c400d803b00ea41ac33c86750cba0efc1de81210b92353417e8089197e33dc69387b11af90226038801b077a129c03a812d004a00ec83581c90d8a19d433e84fb0622068c23381a7082e022466b8c9119a6333c1228593031622fa044c69703120df438280891942091417788b886fb1b8c8488c1f1a161d546814143a0d619e433a8e6b198a33f432e83bf077a04842e48d2d1a9a0bf43d88d84806b0b1c228814307ba0f1c1ef8e4f191201c401d801b19fa2bec01a4143858e0df4835814307a238fc1f58c7087a301146d8414388a2050c1e883eb18e90df622886c50cfa1a5434b82c710b20e844178437054e0df442d83a690bb19f434b8db110b700641458345006d216636286971c7e32bc1f58c71039201c46ce803b1ada09140d18ce905de063c45c482f8d8a1a541d0804b086e20961be83a69017114421d8caf1c560cac0b9841b1c5d202634b89568f7b060466a4777937e17644c24551957a0d3c58744bb8d4a2cd2248cc05187a3072215c1b720710ec623784d309290dce10e826a853b31dc6b1425d9d86164c7664253843a1734347830e83bf1204144413383e6227a097c4870f7903760f982a2808713640a34035806a0ca402140d98d2e05ec091906b02b1010e06980d9006a0c9406e80430266036c097882f03be0bbc6ac836b034e36620efc04301a6036406e8273018504ce34a8697175a0dcc5c9412f81a6243c1b988c08087037401a832505de036409781df028e04cc06986c50d2a094c5d68be3121e26945b081a3072a010c12e8c6907a60a741b78d6d0e3235c214ec6951bf21c646fe425d8cea19f40aa8c3684a719d433e903d0246056412981c883bf36541b78d5881bb00d418c80d901a61a5434b8ac7053a293c0bd842b01b62b644778aa703be04bc22a8ab1122603720efc61b15ea0b1c06ec62313b100d606c814701a61a5c01a8a5d01ba077c1d8825c88571b1427d858287631a5c538861b10b22a021b9c6750cfa40f4091825702b10976362869702f6048c0ae815909f641ac53481a3036e237a0efc0dd0d2a1a5c52b8a711afa35e427d8a69148a11641ca8a811ada077c163895302f617c40918d850eee05620efc69705ea29c206ec6950d2e295c53880dd025e04cc27d8a69148a11641ca8a810cd222a40ef8d6d1ad206bc12e815918d212fc1e98d7084bb19d434a867b00d6055438c84ca83bf0dbc2b28df5035e3822099ce0706de35f201ac147006a04cc06e86950d8a09741b78d7d03be35a212ec69501ba1b147038df503bf13fc0d7857e826700d406c80d30d2e04cc1978321025e2534513812304ba28f40ae866909f629bc22c8a64826700d406c86970266174c2f685e70cd2290a099c0d30d8a1a5c099817b024605640e4906b115236cc0d182a9198a077c6c24133826638341b78d84826704cc12ec6750cfa40f4091825b02b104ce190869712cd04be6bc836f1c0500d606c80d30d2e0cbc19083b1006a05640978123144e04cc30d8a2a82671a5c1908a27058e188c4e6412f86421a5c51280d901a600d4061c11f02b100d619783210762051c33a867d0d2e01ac12b825d04c600d481e831314b204cc51b40358642051c34a8697053a289c4058809144217b41ca8e771ba636146d98e3f02aa070401a83a71a5a0dcc0618015025d0ec606986950d2e251c0bd890d129a048c0ac906b00e2250c164803f072a0a3468d8d6d0f6232ba0a1cc8910b639aa099c5ed02aa39da06cc14701b204cc0a18d7d1a0e06b43628695121505b62bf889c81bb0dac1b48d6481b3036434b887d10b9036619480d30d8a1a5c6cf8861115e0bbc06c81a301ba05b4248842b076236a2248c0d30d8a1a5c43080d9034622bc1d88c5c8857367c34b886105de037421583df10fd10ae34b88610d2a034c36280d9034622bc311885512260a7c1d08d9c87630a7c311885481bb034c36286971b3e218406c81a30d2a224c06e8899028e20ec412822905fa368c634855100c21bd48378969092212ec6be8d791a0e12fc6b8843f07a60ec421583751ad912ee362836f1c0e380c68a84bb0afe38242b288a698d331641b78c689b47034c36280d902da068a6cfc1330286341c19381471afa1b1434a869714ba12ec485c57f0a0d036648580d901b620e25fac3e507d60f647198dc71c8d259e30a8a28915319d433e869702f61804302903d0b661992440c3d31b4121f630a885e90f70cc4194885c90b70f4c7274859858e0bd2339ca590bda28da2a8c0b9016e380a248c0c3022507ee34b817a828f22a40a341df831e077a0e4c697007a07fc0e481fb20d609cc1524147828e123634b883a828f12340a388a910b2036442d84e9099a1b1434a857d146112360a38d9f1152216406c885b0aa213a406c848d0922133434a867310f2186c43d8a3110fa17ec6dc8e3f08c60e8243dc4e910f519ce43c869b0b0a0bbc17686728aa315440a388a910b2036442d84e9110115460a388a910b2036442d8bf50aa2294242dc69512ce1334453885b115e1b142c184630c42222242dc8af0c3622d242ccda30d2e13a42768858828f22a434a869710b622a434a81470652224a42dc14710b5)) (q (ReplayFast.packedGroup 6 0x1bd437b8969219a0454665802f192905e62538db31b3a04646a682fd0252342c09a8115118a438208ccdb70d2a0a9c6c882b7084e36941bb860f16ea2d4c1cb840480ab197c019865d058e015450182231b6636dc01083bf1b42166c08c4055804e197c019865d058e015488b829911520efc0bc8e3f03f63a0c6e98def1c9e0bf41ba844d0dde1684387417987ee04665bf897d0bde2dca064c377083a2ff202acdb31b6e36342ce823d12f9009e34a83a10cbe00cc01a86950d2e0b1c1468417085e015414c8ca1004e05cc38290e502f2018c66b812d12a900d63bb801d058e19d433e811901921a5c0bd83130446166417e883b025a032c01a8ce3003e005c34a86510f561c7c390802b0486078c1d3882707be1c32413cd450e2a346a390c6951a1634dc6d48da1094210fc1e9878f0e4e3674304872120251eae3bb82c70232032434b817b05fa20ec096803519c6030400f80170d2a197c01983a703c6342c6d98a851b39078e34b8243104e078a3bbc2c70232032434b817b05fa20ec09680cb006a338c05c80b51a0e34cc6bc8d590942197c01582430b6a00cc37d806682331a5c163883b006a015c08c81588e3f34242dc866083c71a5c5bc898303c62912386c3cd1c8d00d6163801700e200d231bc6750cfa1a5c42c43f787ee16742cf8e5287ef375c2cd8dc4806b0b1c01a8c7d0cbe00cc1fb441390b6312a1fbc65f19121a5c6718c5d002e007c34a83a707ab31c42c98b7901a30cbc4bd4035858e005c24681fb0236314417e869719c6317409680c1003e1a540688035074e180432d810d18e216646468725078e27ec63a85b918c20aec0e0821681a3316405e82c703f60bf4246812d0182194406880c901c2314408687270c120f5464280c90cea19f434b81af062205ea068c2c701a2316422886c50afe32142b2869703950f56220801f002e1a54316845d082e02541d48c9d083e35b2068c67d0cf606b40d480d082f305140314087913625ca019c2c7006a00cc04381791cd638cc72383d9208e31f20bcc2c70066021c0fd86790cea19f432e85c702f238fc71583d507b238dc638807520d605541be831282f3021c16381fb0d2a0e84823846302f1015634a82a7115201521beca8b14060a9a0bcc69710760df41fb817918fd0fde6448e4f07ae39da1bec67d0d2a19ec27f889d039306bc3f241798cea19f434a867b07da0f64725811f113a056e0d78310810f1a5c163808702b605ea043c08706fa00cc01a86c50d2a31f47198bf507420f44153885d086d056e043837d00660b1c32e815b05360a7c1e888b91bbe36746388e4104fa091c717860f137217b44e2415b8cba0df401986790cea0b1c146817918e212346d88fe50e7a048c02580490b920a9c3d5815a82f30bf401982c707ee1cf413e83bd195e38bc0e4817911510fde04383ed05fa0df40198035058e129c094880911261c7c08a41c9810e0fb41be8033006a0b1c14681ab034e2024449871f113e12846a241798532021c1f6865d06fa00cc33c86750d2a0b1c14681791c8239ec1d08fe50e7a118c2e481290f56141a0bcc6750826009c0568077009e1a5422481790e1a0fdc20b86370742119c71b8d9d1c2615dc1238e3b07f61b2c3bb41798cfa0af47098e1f0e7a12fc3fc408786fa00cc01a8695058e0a3471f8e6b191207ec1d08db107a21974027841708460064012804b198a3a0c72f82a7015a1124145870d06be0af4712403382f20f9401a8e6b0cba3a0c16381fb00ae19d433e86971076047c043831100660a6c14f81af1bde36cc6c28e7d00f60adc1219108806705e41f28cc5015a0b1c34b883b025a07ec17e83cd1c9e00b402b86750cfa021c18881c9115200cc1de41c9853236cc0d382430e2a354a0bcc0350cf219d433e82c702f239ac64481fb0cba0724835807506fa171c1538e4f15160f2473b8155062505e634b82c702f60f841e580350cf219d433e82c702f2391c63a8e4b00ea19740e4906b02aa171c18988df95160a9a0bcc2fd07c200d434a8697058e0df463e8c810cba237c246811f006613fc1de85770042007c00d88a9051605e46588107189d237e646829b053e319462e8593084e31e430789b90bf230c2213c427065522e601a83d1058e41ac14f829b1bbe36746388e331c7e01ec123865d07da390471b82b7097e12e44498e3b089e42046b648a98042006c5fb489f804e02b434a83a106f636c420b83bd009601240b984a70e0a307c8728cd7048e0182449c6951a4e348c68d83a11b62118c02485071962332a43ec2fd02f51c7e2da86fb06fa00d41f6887d0e3e0a7c1e88d9d0056091c03080b51ad921f62da86fb015a009c6aa471f8cf219d434a82c7051a32bc65d8cbf1fca0e846d8865d0b92118c02585070f560a9a019c12d094e0df40438115006633141f28c4a810f31441f28d2c806700cc1be86950d2e0a3438f90cd010e0e441c98861977e2f0242dc71f219a0a3420b8087810e05cc0578c588f57353417e81cd025a32c442d84a709f6119c20b88611b6201246278c910f56332a430ccaf18e2346c3d5c1730f56045242dc6950d2e1cf427f83bd19d215dc00f801b051605e4083437d806a19e433a82c7051a0724835807100ea00ec153801b007e0df47198caf19d219741df83bd0242172468d8d4d05fa) (ReplayFast.packedGroup 6 0x1adc26240278066009c0148c5880671a5c163817b006600a434b82c7006a00e40568cd3008635f201cc035058e1a5c064883a806b0b1c34b883b025a0bf401980290cea19f40aa8d0706260c4401c906b1ab2334c0d38d330312128436d875480670b1c43740298d2e0b1c43e82c7006602242468159058e009c044848d025a00cc628802918fa07ec02580350cea19f41888083018601141be40c3843e1c7a041c6750cfa00cc16381fb06220b1c0fd802901060312022c0bd0d2a1a5c0228199030e315425090910e7e06f40d7856519090226163869702f60b1c02580c5006600a433a867d062201c400c82230e3e020e0d786c50d2a19ec0b64039807a031a019c0c50096009c1638083007207ea014c0c50096009c33c8675058e197c32e80290066171c1be8225195a00e6185836b18d900ce34a84bf0186140a014c0c5009603541638029214e040c06340298cbe00cc22880270d8a0b1c14680d90032006c1108103208e01d401c815703460a9c0a18089005233a2081c01b077a129c0128027058e12346288159025a13ec08a80410826119a06cc1311b6232241ea8c5c81ab197c019865d0096009c33c86750cfa19ec16385c70446089400c8311035e132c0388c89191a314463a8c850b3612bc5ae40c5858e123406282c70185031606280c9858e21bc0ae40c5858e12340628160818f1a5c0e381fe8087010c0e5404b80960316163848d01871a5c08f817a80871a5434b81470086133c5c940ad8d8a06b42be40838d2e055441d404b858e18da013c04b0d8a020c01386750cfa1a5c163817b03c600cc32f85830afe02b40a9815a815b0b1c041869702f6015c06140838d2e0b1c41d404b8096015c01a86950d2e0b1c41d8083008a058c06c84fe81070b1c34b817b05fa20ec09680270486012c14d802b00ae0a340488083015a05640cc80c50386031c6998d0709421c542da80b90df635e4033865f0065031e121802b03c21bdc28e81eb03d20ca4310898e818b34f46888d61016a1c52056c695010f048c27f4083858e1a5c41d817b00ae047c0b0405586522532025c04b004e0b1c0f1404b804e0764153802b006a1b1434a82c7051a00cc32f865b0c0216640258cbb1cde02b402a8dcb0b72073472383cd1c660e8420b843702e6308c382804921ca33cc0a2808680ab02b401586950d2e08bc0e08b7d0e92419c866851d0dea05cc04187a303d6214420b818701aa0e4c09683a1020633a2025c2c70066180432d80270d2e02e41e9804b00aa255c01580878486018202ac3d307d20f7c34a828d0dea1bdc3d790cd02e6105c22a845308360e847178e371c56402c13e8d9b0a12129c2a28e3a809716642468cc7196604b42dc8ca5045e21444038b7c808b010408340298d2a1a5c47f8cb50bde021a013c2c7004e02d40568d59222e3272013c2c7004e015401480330cb61804022829f1b3a36a41e88880808b013c34a828d008a36746d48db707420f4c20b8da10b721c646c682bb1942009422140458d8a0a3414c882f1c6610ec6ef8e4107a60adc715880b0b720cac3808dc11c5e1d440e2827a805301540138695058e0a340148da91c66445c14c804b101232ec4548c5b152d00a602a8027006a1a5434b82c7051a011406380291ada32bc40486eb030e063c5ce8ce880530b1c14c88a90d8a1a5434b828d00960ea420b8437005232744ab8a9680531a5c163804b03fe071c34a829911520ea420b8035051a20240828b9d152e324401480630dfe18240648c99082a142406241058d8a0a340c3819f0dd63294064878d21ca08e403440c98ca218b40d48cc0818f1a5434b8d591b3a32840a486eb030e063c66b8049020d011602a8695053e367402283a300aa0a7c6ce80451ab2052401a86950d2e19446d280c700c600a466b810701220e82063c43d0d2a1bfc304845d082e0e8202ac027058e0a34328838f005a0154064829f1b520f7c0a4806321ca1bfc3c680c702323692063c29f0292018c37a80ab1b520a6c6c880350d2a1a5c32886090c5a36bc063841118d6023c08381a919ae34dc0b381af066a3662063c5090a2a34dc34a869700c6031437a86fb19ae02ac28f8041020e04140c3872902e236b406381531a15032614682c7004e0154016838f006a1b1434a86970ca210ec0648cbb19420f7c14c88091152018c37f86090c5a330408c8cb7081a142428a8c99033e03145ce8c908233106469540c9806a0b1c1468651023200cc1ef83cd0c02196c6d48e6f1c8e166414c8de7056e0cac0648e56823300b408c8da90ee61c14872814900c5046601686950d2e202403186eb0dee061c0c790cd173a1dcc6794055805a1a5c6ac8d79222e0f7c64e87730e0a43944ab8062804f0b1c146865f0cba00cc01380551ab235b46c49117053232744548d6102f235f401686950232105c23181730a0e1c140968d1682f319746c48c9d0cbe36146b680330232118c2c88dbc8233103c6ba841d0c1e2d1a02ac0270cbe00cc32e86790cea0b1c32880550b3217242e38ba70d8a19f434b8179077a09f4010801b044207fc6db8d9d1b4a046414d828b194210e41a2835f083a36bc6cc86cb169505e614684a702f2445c0e387b30f420bf40948025008e202403186f50dee25a48668397022a0ddc68d4397998a00bc67e4377a1c2))) (q (q (ReplayFast.packedGroup 6 0x1e7608007026e01b475e4007830e00344b48067000e06ac0d3802b1d7a24dc76780a1021e3b6c08c82c480e70dbc760402b8356069c0d78ebd126e322c76b400d800e1bd400680731d0d0036003800d1db2096412a8ec91d8602dc67a400d800e003406e8ec904a23b0c01581e11d8103760338007016e1e641268cf51d9a0fb41ec8ec31daa3b3c65585c30e7a3b6c25f80a11d79019e003821d01ba3a1c033825104aa3b2476c80b7024a1bd43cc81450499049606e800700ce3a1c1288ec905fa0492033c0dd1d0e001c10e82fd001a3b0c015813d1d92096476c80670dea25a408a818680cf019c1f2814587b23b347f28ece827b0374743802b05fa003405b80610dea04964b4811506d23b2a08ac1ab034e3b040ff8ebc81bb001c039c22f1d81001e003806d9d82013e0d58198800f003475e80071db601b40e2804e80db01cc06e806c80e70aac760855f03d101b615580071db63af40a280731d9d013e75e800d1d0e098c76080b5009e3b54036813d0b6a1bec034806107da0f5c0158ed91d9e1e247614007801a04540038ebd026e3b0208ac01900e23b047438ebd026a013c0e78ed4809f3a1c00680b5026a013c76d8007038e3b0c01580610dea25a40cc81a70232041649b810e809f3a1c09a80b5001a07ec0e2804f0002000c0158cfb1d860ac415b81991d9207ac763404f826a00340e280b5009e01840048a78809f098c027800d016a071438a907b1d7e0af40d38eca80db3b5425582168023329c038400d8452004475e81ab035a3b2c76b8ec1020a003408a82250442111400c8ec300da055476a814f048a158c76d8ed9089e1b2c82385b91d9a09ec7674115802206f475e4105845204b41318e8700da00f47618245047e01760828ed8802308a402e80111d0e04ec006405d8452088400c805d025a01b41318e8680bb08a4110801900e20032008c011045201742d985b91db63b3c03980dd825a01d2039c44d05fa05c40c3405d843e042c76c81c304963b22008c229059d003674380731db200344ed8188801b01cc76c8e87009e16642d985b90b6e3b6c767844d001a3af40d581a5035a3b2c75f8ed71d820af43658079016a1e3c88f89a31d9a43242ff86410ca200441108d4d037e3b1c15a828d05860b2c76440119926324410f8243061204940988ec2801b01cc76c85b31db616e4767844d1d0e0044006821680233a1c11081c70311003676784af1db6166417e81150e4e1df40e683b900ba00340088cfb057a0adc76580dd1d8d01ce1278e86800f088c2d98ed91a123b3c00380731d0e0f6441e40739db201b4039803d04ba2112003c221023e3af400384af042f3b5c0d7818683d3070c0f440078442047c75e8ed905fa088c2cc81150e4e16d43be86fb042e3a1c1ec8067000e0ed210bc221023e070c0f48ec0839f3a1c0e38ec30056073c0b68ecb0356069c0d78ec11d7a24dc76b80b509560184462810e839f3b0c12382411db2085c764414f869a3b540d28ebf029e047c22282250442353476185b3039e3b1c1a38ed9066a091435c896e829f3b540368019007a088c76185b31db209140a7414d829a3b0213dc4a906f215242a5877882973b540a58ec084c7052476041fb889a113c2248ecf1dae366c76841cd895e0eda050c229030e3b040508135045e3a1a0c3c1991d8102860d38ebf00f208bc74380a1030e07340fd422f84ae07a61b78ec8830f06bc76b844f034e3afc03c89371d0e02d40508a9d03d23b3a050c2b10142061a0e2c2fd0442353411281c71d8e3b0c03d82b7045e07340e28e86845f0c0476542178b66237c3a341ff862a3afa0fdc1c71d85028674380a1056e0af41588ec71d963b240d581a7035e3b0475e89371dae04d40f58ec30056091c03086f512d2340464584a71d9e056439e8ecd04ba0f9443c41eb8f660d7c14141e980f233bc59184a7005a1cf476641e3809e0aec2ce870b0dc200146dd41cd835e3b048848ed6838b086c2af4119838a170c08c41c5894e00841e2811982323b3a0e1c257044601c476c803f1d9a00f412e8ec30036166475e8ec104ae0bf46498c91026e0914422815d12f60f2c76785c3077a16fc76d84a70972020c08a8ed7060e1c9476585ff07f506f6760830b03330dac765418984863b0a0c3ced904b23b22086cec1017a04dc08685990b42167c76d8ed9035e3b5c0d384af1d7e01e44e3817b855a35cc764410d8382084c086874c82f307046668213055a167c7648ed904c6302a0b8d04700e206bc76680191dae0dd411184af0b32128c08a410d9d8204dc2da8115021a12bc0b8893682e70c040e0822d0572083c3a690e90b6a42fc004810c82e306a476b416d86d63b020b3c25b028b051400d8070822f3334761405191663b42005c051060a002c85f90df21d2003c10b400b8012002c08b415b970230842718bc8829f1ae44244147888227e20a2c5b9077d050e13e8ed082630dfc4934119835e27ca082cbf31d91040e12b82aa81bb35341af874281b3069c75f40d581aa3abc1e98fb681ab0f1c1e68eb68193252c5188a5109ea13bc44640c7a00e40c40238100818b2cdc53940c3858e0372056cae5069e2cb2044c35706a62a32041c4bd096e1a4a025c871008b218c435404380863a7c09d8f3c8087053c626403995ee212a01ac1290067) (ReplayFast.packedGroup 6 0x3b241398ec303823afc0028ed31d821594220800d1d9e0c0c395822d0e4a1c9c4fd860d042616641e188b3094e3b442858544801f3afc03c8937000a3b4c2208051000e3b141818cfa801700040028ed300a2003476780071d8a0fa41ef83eb1daa3b3476c8fe50e7a1c8c2cc85b1094e12fc76b8edb1d7a00ac13182bb001633bc06c8eca8003001476980010882085a000c0051da601440098ec100023a1c0b68ecb03563af409b81a71d7e001c76283030e561c941b789fb1d9209cc76181c1045a084a004c0071d8a0014769805100060ae40068ecf060a002c38484a704520042001c0051da601440068ecf000e3b1403e8079014a3b4475f8383034a069c75e8ecb15f6002a000cec1000a3b4c02880071d8a000c03c800100123afc0d281a71d7a3b2c09a8cdd0ee9000e0028ed300a2004c0038ec500063b6411e872d05723b2c0d581a7001e3af475f80690dea25a43954003801a3b3c0038ec500063b6c2d8817b000a3b4c0288013000e1cec7624003800a3b4c028800d1d9e001c762805304c60aec85f90e51352018c766802500060dec1de8719074a129c63d8707097e3af2028c0bd1d81004e2cc80131d0e003476780051da6001c76283bf078622cc00d837b070a129c768843500de01f449f812d02423af46378ecb034e06bc75f82891dae142c5a040138b32003476780071d8a004c1df88b306f63b44766807d005a08e402f4013800e3b1415c820d04123b2c0078051022900360038ec5001a3af40d58ecb057200147698ec1017a004c74383d3087e01942d080611db5019611c86de80c30014769800d1d7a3b0405e843f034a3afc03c80071d8a014c0d58ecb05721b843c581ad1dae15940098e8707a6116c20b81470ca21b9c2a585990b3e193476c86c90a8e180c284850b04523b4402f863f005a3b32009c0071d8a014c0028ed3001a3af476080bd087e069475f807903563b2c15c90bf21d242ec0308155002601bc17e803f0e723b3425383c70e8101860028ed3001a3af476081ad1dae159476a858100c20f3c254887702422d62030c14d1da900360028ed3087e001c76280531d8202f400684af1dae06bc0d48ecb1d7e24dc15c830500f242fc67d90e9025a04d47438013800e3b1438880751d8608a4464400d800a3b4c76080bd087e05b476581a71d7e003409b8cee801b001c76282ad1d9205b476580051da63b0421f80bd0f0a3a1c0038ec504e63b0c1168303021900160038ec5001a3b6411d806100e63b240028e87000e3b140098ebd03563b2c67c82731d85004e03280051d0e01840398ec9001a3b640038ec502160c0c0ae81111d8607041098013003601ba032c06100e63b240068ed9000a3a1c0038ec504e63b0c67c81c11d9606ac75e8303041e084c0bc82bb0b32004c7678edb00360f0c32e816908d5018676080071d8a1d342da806d1d7a04dc3958ebf034e0662009c5990b3e0efc767400d9d82001c7628c931922004c76482ad01760032009c65f08d63f74234400d800a3a1c7f78ec31d82001c762800d026e3af40d581a5035a01847658ebf1dae43a403c802b131100360038ec501423b5c015801300f2002475f81a5034e3af4765800d060a0192050c0a1035a3af2050c1a91d7e06bc76580071d8a0c140a08065a0ca0192015c44b00563b3a032c0071d8a00147438fef022d004e0028e871fde3b0c0038ec500a61b9c4d185b513f601840098ebc80c3001c76281ab1d960bfc6664013800a3a1c7f78ec3000e3b14029800d126e069c0b98eca801b001c3a98ec4800b001c762816d1d9606ac0d3800f1d7a3afc00285b50e5500160028ed902da3b2c0d78ed7001e069c76080b5001a3b3c0158ebf00f2001c76280530df6214476180130dcd00ae22784471db600ac7684013800e3b1415982ad002500360b68ecb034e3afc03c8ec1016a06bc76b81ab1d7a24dc00780051db2001c762844b095e322c11a8a9d0b6a3b2415986fb1d8e21440068ec280570e0c0f240139d8e3b24006c2990f01001600280b51d81001600680071d8a08f40028ecf0b3e0f6400982b91d96003c0158051918a01a2002c2630009003e0d58ec1026a3af2002c0511da201f40038ec5047a00346498c9103c63b6c0078ed500ca438442880611d9a3b0c01280050e7a0dec7f286b3096e16642dd86930e162e5c17382b31d920a0c763406580fa001c76286f521ca25a44c48ecb0356069c75e872b1d7d003e0038ec5047a003c76b83ed00d21bd4872896913123b2c0d581a71d7a12ac08240518706001c762823d001e324c64888b304fa40042cc80511d9a00b41f280650dea419c6418ec72012270c240818100cf074c145405184fa108c2338a93074100360038ec5047a028c0078ed70896111c7678ed1070600341f28ecd0846119c6758468801b028c0078ed708963b3c00686f5088e3b441c1806900ca052c012802d1d9a09f421186fd08cd003e0038ec5035a06bc75e80671d95003683380ab12d202a40038ec5001a16646418211042a3b1c0df800f00a23af41828ecb035e3b0476b8d01088e129c0a14051834a06b475f8ed7088e3b441c1828b082a0ccc0ba400d92d2028c0038ec500a23b2c0068ed7035a3af4033c2c11d8101460d581a7035e3b0475e89371dae340422384a707663b42006c44700a1)) (q (ReplayFast.packedGroup 6 0x78660a8a6e815b21ec0f04089811202b20f2ca3d06522de20f1c92100510786457832714e1019e342867d00cd077e48a8a6e83a71a14033c68b0d22019a06ec0dd07fd073e18b8c0e839b03940798022838f134428b412f881604ba0ddc68d0375017e359805e838b14bc50341c3a0ea081a0a8c1511a95070627d8da6837f13e46c741bd8d66325a058c6c913a500c605880308377121c55a41998d7e27d20c9c69b1041064635b89408283050426a418985c60eaa0c3c5ed136d05b65ab8b6b0a7a2d8a002c8b304fa12dc00285ab049103562958582816f1a0c66c404f809e03541eb83cf07923ab2027c04f016e0f8c1ed8eb2816f3ebc1f48eaa809f013c7d8407b837220d2022c0f5009500de4cb85ef177900a653e838b14fa05b4533803714b613640148a7f0a7a01ea014ca7d006e296c34f816d14ce1364014892d0a6e0c8451486b1080e02dc53e403794fa00dc53f8045016f0c841b28a28808b05b4533803714fe062453d849d14ea29f435784070a6e00a468f8a40806f00a40c48a7b14fa05b453386c9008a061c581807b0fd21fc429d86e50dae298424080b706a628cc01b87e107f2077c46e852502ca15c45258421032502de0b68a6714fa1b240c38029008a01ec29d8a61064228a458187f30dba1fc436b818914f6412419883710c4e217c0a782bf0ae2114433380b70bf62c2a0c3ca7d008a05b453384e509e6295442f87dd19d901ee53e802902da299c8828b02805329f40b68a670372217c0c8802914fe06640de807b030e1fea03dc02914fe29f40c88199037a2c0c3f48763008a05b45338a6d036e23740dd880f0a7e14ec53084810a4e1f6c2008623146605941a98b150672412416b82b700f506660148198837b29b41c08a7c805329040b68a67037a29545368191036e23740c48a7b14fa20ac19d83950bda1af448980911fc6034c0148d7705521e5c33b81d90c761fc43358596837b05b453381b711ba05f40b68a670372217c0db88dd2052066652d8a4102da299c53f853d14da064453e85ed06d61fea0c8c16d14ce06dc46e81b910be29f426c84e51252296a0c4c651165d060629e871282fb1af43b240b78a4a0cf2022c53714fe1a6c0b68a6703020624687816d14ce29fc0c886d110061b5c2b5818102da299c53f84a70aba064436888030dae01145198ca311ba1ffc3b181b910be02dc1688b1502ca05f406980ef11ce29520bec527033902de53f81910da220040d787eb035a0c4435a819914f901160b68a671946237429382e1008a029c0be8487091202dc6898348832329fc1a6836b06a60d0c51981910f761fac53e814f0c6a066653a903b148106460b6856b14cd062626b8a40830305b45338a7d0a1a06020c3c1870685060652d818110be29fc1908a29030e0e2c3fd4187869a0d4c3f282e1146506061988a7c82f7087c0eb417989fa1f320bac52b200505b6597816d067a05ce2958b2082db05b4231833c82db05b4332814f058e20aa0b6ca7d0a6e189c0b98583099a155453f869b18e622dc40085d30dd2317c2a78553035e298452d847709620eb40b6894f064228a435a825282e7189c53e85290a5a148452a88dd0aa6296c269855514b6298453e853714fe22dc0d481af0d9a174c0b58669029e28cc163901c82e316142ec85a2809f013c7e2416d8bf229020afc0db0321053e2d783291a19053618c832915e9052e0a58c3f0c66310a0a5c62b0c6230ea0a3cc41189218a462341459a5203c481841438d620d941874141828213744454141828213842768b4c828321cc2698874827f14bc1a8407b80f61cba09ec61513d104d60b58d4e824f2cfc3ab4125a0621d5c07881fc82430d4c2a141199e4a3d7477c8f3f1f063e1420d8080821b0f740864117a06e1ffc3b187a70ce20cda06ecd970309036606c80dd131504563ad83bc821f006400e8100821b107c2c98b42820b107c20e8f9481bb261c06c839112f503664b88986817b10ec2928415086902ee3568406816f067c020819c816b033c46940ab89ba0ebc4f8903a815314a407a84030d2211f423f8bcb05f1029616c875d1439028e4c285ef16f50286359821d207a25240918691035e131203ecaf715f101e629d89dd0a1d01b618b8c248017002c2ef806d0bda1784614406d8bbe01b461a4075954e0c6452240738cea19fc363406d8bbe214a034c47908fa215a032c11f05c21f8a031c39f193d018616c80f105f1017616c90070ff207e4093802280a7048c27d8051043a087c3ab805309060eec263405380ba014a02fc5890776171a02ec047007a057a029c02301c633fa028c2d9178500360068efd1df20a3c77d404f81aa0f7c75a40439ab6010a025c4f90fe9011617083450fc100ae011862f073a0d2a012c68f0d020c3a009c13f1991003e0228357009500360068f8d05263e02006c29705223dfa005c5dd0de217545c24009838e04c2003c4690a5611aa002c5bf0b8a1a4a001c5bd0b81000676080011dae06bc0cc400180163a1c00080051da601440068ecf000e3b142208009025a1c440378ec3003600fc1df8ecd0b320f74001822b00b900267608009009e3af2004c0051da611040058e8700a2003476780071d8a003c0d38ecb05720c140048599078622cc2538ed100fa245a007c0071d8a002c743800f055a) (q (ReplayFast.packedGroup 6 0x35e06b810d020a2de2086c0d7020a043206bc14b03a2035c0b480c90512225c190815a82d308f435e869701ae1b1c29281d10f8208ac0a6816903a2052c11e80d70d2e1f0435e86c70a4a08ac11f87930c2a2e445b3423f8fd20c8438e855b04ad08ae5bc8b6d11f62d9414685370456059436a8910847b07440a580d7047a08fa12bcb1906822a8211fc6af0d7a1dac29a855706c6101a11ec0d705b61f420a5c257020a095c11e8257029a07443d280d705b6052c35e86970d8e149412b823f0f7618541478b6f036e34d45b3428f8d7a173c47e42578296074406b86bd03ca1a5c2e786c70a4a095a12fc25f0cc90a361a0891085130d843fe425d92222de212bc7a516f22d6c5b688fb03ca2d940db82db1a6a1eec11fc46f09a61e5211ec61516bd035e06b814b047a2e0c082423d81ae052c5c181e484770cac1444239834e10020b3c62102cd04fe09f8b4284631a5c16c8114842714e411541cb8a36084a06bc0d7032b06545a840d781ae05fe09e803e81af07440e581690296035c0bf8104804f1af47f1802700ee41c4574417f81ae0a3430a8b8106422a8c197817e81af2d945bc8b6d021a139435e85cf11f605ac06b822b10f214dc29c8b1916b60c8454f87d3024d07460a581d1020a07920efc22f123e024a0e8c6bd013d04f6311813c820b185408241cb95fa185457f41c18d7a173a0cac61516a5063e04882a681a3186c068417f92fe1f4c4f44177865228e20b4c0d10c362e141908aa50c36188c4f5832914861f4c197898081a3277c54f8b7716f2187c1948a3d0fa603420a5c14b1686059e30a8b46829b18545c0414b8c4204fe30b8b74823b1af43b5411996aa1db45bc410d865228f2084c3290051041601483291701040e07187d681c3052c11c40df8aae1312066c39d027d030607b8bf0817b14a43b540af86ea0e6204fc52b0ed5025e3488cc28103148c411407781220aa203ac07500ee30ac2f88b7e80ef17942ed8b7880eb260c4de85d9138101c60a38fac807f2dd430c89e4806309043b8402f8a620e6a00cc3651b25001600285c30032095c0b38662803300142e181670032040c3314019800a01c483581670b8600f433185c500ca006466882c8801b0cbc4a14005877a0014035821b001a008c12b85bf0b8a170c01f811d015e00bc03a8031032a01dc23584fb02b901de03b803d0e961d0c151809680ef00f43c390c080631b140e08177006101d606680e10d8a0704018c78308d610ca017c00500d6086c00680232012121408485590faa14943c1400d800a086c03583bd00460034804817f0ab2270a006c03d000a095c00682a9166100362e285bf000a01ac01e81670b86095c10e83bd0436008c01780af045200340188075042217b42f3831b154901d60ef85f3147a0c6c54f4031800a01ac10d8023005e00c4538821d1ab900c601e8167077a170c2df85c5000a08a40358257043a086c057800d004600bc108814d0bd201d2006c023005e0474060800d02ae03340e681c10da639da006c12d02ba05a4235800c805f038c603400d80ee003405e802f1ec23df47ae8f751ee609741588030805f063c01787050dc6037c1b78f8080ef3c841b78f26800b0abc03b82ab060e00f443782f9055601dc185906b007e059c01e815d000a0ef427d846a800b0c2c0ae85c3013e0c1c17e85bf0506046405e810d1c1a3d847938f431f2600140828080823336cc0028118821b0dbc11f8f211efa09741778950817b3bf41b78ef480ef0ef401e8167007e170c2e285bf0556087c17e906b025a129c09187f90ffa02bc33e82e1019a057427c84fb097211ac230828f05060a840068077046208ec05e814f120e072c11e862b021902be04f86f880ef000403b81d11e563cdc7838f21089e0af4057891685070a0c40285f516ee17e44dd428385062e146af89c8850717dc2fa85eb130508c67808f6d0f623d1a0e8cf491ef23c0c3d88f34807f0dec1df82310506040c01f837b074e17142e18db1077a11e427c8cdf01ca0a440e880228523027c6c0428f85523f82141c03f06b601c201ec03d20ed09ee3c182a484e726ac4df88bf134225ac131c16b175d097632a86571ee9096646b8bfa84a7094c190831d1349094e4ac832f158d093e16c8310849b1afc349824b8912121c011424984922b8c197895c84930c8418e89bc848f2bd41a78b3c848b0e243ae424389a613944cf424183e60bea11ec32f143d085e7fc8bce841f085c10788f8847724ec49a83951265033601d80cc821305fc2ac81088297129c1748b7109b621fa0a3c14b028d08e6174889916c213c45ec42358d0a1a3c2e4422f886e1d9c21941b58bf6198a06bc1b509ce035a116c16b0425012e23c804b09f206fc0e6837b06a108ae5438d391945045e29d8116844b0d3c11040358aa600d2110c16b08e21eb46a7411782d6045a10bc20f1a0908560f681f5004504361d0821501b2085c0868f97047e3e1a086c5651dee3df40868f5e842f3f4c1258f9a842b3f0c7b785651f79084e1a78d4e84232514447420f86a60d3c478415b9a8218540ad420d86522922104c9bd064a29c2103cca311d6181a0ffca65036e236a0fec4630cd1078e30d861303c507ee2a6857a83d72b8430a8aee83d309643a182a08367221430d888680f701ec48d81b31145) (ReplayFast.packedGroup 6 0x45e1948a6b0fa618645064115807e17b406b40d985b2031c051d01b17a1020e1a980d8807f020c2f080a300d20ca451e87d3007d020e04180a3000604545928297204e095a041c0a30006045459282e10d8230b434d8c1100d22eec3bd832914d609fc40b81f703de034c3d48bf904960a5c81a8117123a020c5ee41178d6e1a5c81a81450ffa24743ad834d036e284440a41158146000c19888ab022a065412b41158146000c6168c11066222ac1a9869b00d22eec3bd832914d61f4c81a8a0d123a06dc08b88f311ea2fe429b8bdd16161494086c625171d03761b5856a81b306dc47940a38bda175c0018069065228fc16c8ce10c46279a041c1b711ed01a60018037830e04340c381a912f5009623d852301ba032c1ff40118c5e1a4a006c6950d7e11ec3494009932213644c940058036258a001c00d05b2000c46581288007003435a8003035e06b41274003804a00140048011001a0b6401b869701a2190c35a82310252020c001821f206a13fc03480a5065e0514051837f090e059c7e38fbf079625944bc88bb12ee0d4c08b40a58d6a0192041c5d31432162c08a4037804a00140048011001a00dc09440118d7a1afc2ae8010806f0b6434b86b50ba600dc10f81450b121d6c2e3403785b21a5c35a85d30b9617243ad858b0289004627f80690d7e059c73a4009801a0b6434b86b50022020c294812901ea13f401b8ca90fda0e6c3448008810700440068025010602942b98757214e2f82052c005001a0044068802500d2020c19782d9014a1dac17b8157035e28ba052c16d0742036471c876a806f0b6435a81af061d004600682d90d2e1ad406880110a5204a407a84fd19521fb41cd816d0d1211fc38b8130805703f415a4011804a034458c80a30d36003416c8697000a1ad403481890a0640d4008862700ca00ac361852105ee03c40718153014a0c44236834d0d9e0cbc40082730f2a185401b402b81a200940b9857f065e0e8432e80d9005635bc1b78dfa80571a5c6474011801a00140c4850301a20b6434b80250d6a174c414802b0742085c2e382350021085e10f81158b120512008c115002209c20c4c0250252047c0c442118a5e08442018351073a0732108c52f08fa18bc0e6839f073506ee2c5868d0b12073420141678146059c2fc85ed07ea26c2034c069037617bc0e4cb5b09a62d420ddc97509a625ca0c4c90502b90016002800d031204a40df85c300a100160128005001a0b640e48082825300940414005800a009400681890252087c2e18511090606ea0c4c5d300be00340128189043e06ee0a2808283130034094c02500a2020a051c0a30bf204a2006c025065e0ca400685ed129904a62f689be800b009400284fb01070cbc19888450bda20f2002c0050aa604a2002c0d10ba6001404185770cc1020e10882d90d2e174c06888290742001427d80250d6a062410b81bb01060bdc8508271046b0cbc06c42178ba6085c25f836d0d0e1daa0c4c5d30312001210bc5790cc1084600284fb004a20ea0ddc68d0b7e132a0c4c6b50b9608d425f8312800b154c35a800500a60b6401a84850afa14b40634005804a20ec2a98004825304a401a84c90b8602da002c5d30246017c10b84c9000a34fa034c5f90bda13a44ca4025804a01a410e86b50ba6048c698806b04d205de0238158804b0094034c2af0505009619480d100d2009415b867302ee13342698189057505de2e980d100d20ca415b82b90ce608741598025037605dc2f68a5e83770a3c2e9821d0a4206ec2a782388313087435a82b10ba60842034c21d0d6a174c321802b8b92172c2c483bc804b087435a802505120a0a012c329004a08742e9828f056e0d3415c82bb00d219cc0158a3b0bda2992015c5d30d6a00a4158853d09b2150c15988030dae328c01588d10bda236a015c6150d2a28f452f80ff0d7e29240c4802a857728d42f68a528573291c2f68a728507283c2f6887a805703bc015402581a22e9c194821d0d6a0a242e980250bda0a0a012ca3b148e009451b42b7843a1ad415b428394e629940128a5881a3002c0688282856f0b6408f8312830b032c0c242b388ee1ad415985410d1e0ada108c0691952231c07988c310ae0dec50c40d181a20abc1948210804b11bc29e84d90d6a0adc347802506260d340858d82856f1a6c35a8a190b920eb431384b11fe631ca050c4fb01410ad607480228567150423b830f06260d3408584b285630b94622400988fe0022157c6b505b2087454c42ab86522962150c32911b50a6e1948a7281a30a6c2f980d085370a0c00586b5043a0a241948a6e852f0cc44554293823e0c32148c21903de09a2109c16b042501860fb8060851f047c617428d97961d5a144c2d91531097616c90310e06401a12bc32914d508fe16d900703ee404440b80cb020108f631780cc8107140c041836c820b04140a68b78820b0c84082825c815313f4054422b8d7e14843b541d18a5213dc2be416d88c603520b3c16d0a7615045ac413f8a7211dc3ef40d7827e1af406b876902cd04fe35e80d70ed204fa084c615021106a62f18b7282ef05dc5b4419d88f223920cac0f5206105a6234857e81f3192422f402b81f200aa0adc06f04d101a63468068829714c407784fd0afa06a40ce410d8bde175c4be40d781ae0652082c6151545))))) (q (q (q (ReplayFast.packedGroup 6 0x338203ec12b047e04ac113806f01160324100836700fa3aa40a48f6280fb0c7c03e4235821e07ac6a3868505e6076c12142278256141a0edc2cd04da089a095c23103b608d417d82f705f207dc348868505be2fa41bd8aed041e04ac174423581fa03a40ed830103de2f2c31782348603076c07e90070d222fa411ac0cd0f9d076e11a81ef03ee06a40ed81c50f9d083e045820190aa186445841db846a07dc04984990d2e0a5436383670342076c10182010316083a09dc3011d5104de09d8149026e3a5a09dcf3902763a72081c1f3020617ec673418d95560632174c06f0921038600f812b01c214140218105019a0ba2184c331063e23ba000c3670002083c14e4227859a35420adc5fd044e056a183c8b10c2e22220fdc1fb17810c16610853d17d5073e097802280db0c5c03681cf0a722fba119c55318a501be388806f00760bea110cf8b04663e6207dc50701f502ce4668c4715e202cc110426d84da16e413241538996054c26040fb81f6032413c43019f4e0f7c7d042bf860a0afc1f683e107ce3ab214ec29d06020f341ef8fa2853b3e7c75183d31f39000614e8c67079a35ac000830703163c2a183cf17079a3c62182c2bf060a0f8c1ed8eb8860b3ac41f48fba860721344fb84eb10a9075e14381d6857f0afc18183dd07be3aea181ceb707ca3f3a138cfdd0eb2118c13e827086033a941e38ea685d3157417488951f990ba617488a508ae220a17fc68b0ed508d680382fb0d161a5c60040e1846a0382174c45508b2221a11ac2e904690be65d9835c85cf089c2fe8268858720dc30d8832857f3f047db83eb1d5d012602483a6844324ac5e48b390442302200dc01f00360402151c74505f50a26113826884ef140c0a0827884eb1884456427184ee09c41e3827484a7126c1ce82e6846b08d427884d7113108d645384df17b1018e03187d682cf1a3c2c48166842f18e43c841fb92462cac571822117fd07ae80382f7008e3fda0efc0490e36007c080417985860bea0a2c4150eb100be077802e82532cb457e8b13139e2c92055c69f0155022e045832103be04a40768145065e257c11a817903d504a619082350642022c56b814501da23b40db821703be07ec55c84e502520cbc4af8241047233840788ae705a22fa434e8b17127204bc3f384a508e22b3a0fdcad7025201140fd852f158a1a7c496853d023a2bca10bc08b0642336a076c3210116085c556808b0642051456f81df01da188c48989d6842f0c840458cb883bf022c2b34133812a3342045c1330642051404581df039207aa045c25301160c8409482170c2a2b041248ab7051208e435d8add05461fa20fdc045153504ce1908235064204cc30a8ad48267051419081df04a6022c30a824903f60904099873719c21fa406980f111d22a34372842b17d204bc565408b84a60c840a2808b0469094e30a88bc842f1a7c1298239042d07ee1908129049207ec11c8b1715b907ee5478ab683bf0c8430a86171551037e24086af01bd072627d816c808b14bc02241a389f614ac23181fb03be213a0bcc2bf02f104f609e81c88157161c05541798d2e09040f982c71fba03c468c408b81ea090430a8248805f14b40d1808b122605e427e8b11005d0b9e03182f685cb31ac6118a2c828b0c8443383210c2a051216bcc27075e2dd2081c2c702050a8e23785870dda0b44670823482070a8c1548fd51a91018e348806280eb0b6c0814037806e01d2167c4631fe904be292812e8597035c5bd41c588fa0712029c6b300a50b2635b8d308157178405540c785b2031a0f5c1eb0c36184c56f41b980f61854450883303722462161c0490e8903ee07d8c86847308e40c3c7d3030e0b0c30d861311c10b1634d86a113c2186c57242c3864207aa15ec6b30d1e0af45f442c183e6090467082dd031e1d140478cd0831f0a2c0c742bf8d16338211cc2af0471059e2c58166857b0eec2e842bb81ea2ecc65442b980562f2c17d42b58776090a031c2dd0056018c5f440bb86c60d1405d401d97d20072140c47d0fad086e10d8280803b34a400e87d6856704ac6a3847f1985040e0818816852f07dc4b642818502075a147c0db07610a2655b84d315810a0e81283b117a909ce0d58406849f07e4078881884970d8c6c942178d3a085a11cc321046903de07b81f703de08e2121c69115d903de80382fb01ee2fa211ccbe901820bda11ac23513aa18544eb42358c32188c56f423185b609fc3df81a72021085e34f86a11585074e012884683a3154c0e8419d8d2a06720d4cbe902cf00ac17b4129800604a408285ed0be60c84570415785460a9433e874f0e6504f626e84e9175104a609481670642000c0ab8329030e289a094c13d064204a20c4c68b0e9d04f62f6813c830f1a5c0f987370186074c8034167800617b40824157800625742fc8a9e828b0cc443241298006275430c8ade822f121408a40098486002201ac47909ee00d208ac6b7177104360db8a0a80d314f4651403f8d620d9458e4003800600fc06b85ed0bc2309c08b806881a31b0404f403f825204342f08003007e01a406885d303ca1f4c4f2811502890436001812901a200fc03485d3065229ac3e98a0d022a04320a2c625168504a6068803f0006174c2eb85ed0c422d1408ac64f105100fe01f811501ae01a400185e1184e) (ReplayFast.packedGroup 6 0x3c040548f5903163db205ecbe7178a133c60d40a99b7e248a049c09301471f4c3e740978d620c440d684068127003c053805a81130b640444031801e00c2038c00f0ee10186087809a802f1abc2ab8481017a101c26581a7002d01262ec8c1a808316142378ad2800f001c45a400f830e003a01dc2a300760b9a007c23901160b64007827f03de026a007c08b000615843e78071001e0114692852f0d6e0b6434b903101fa03a40208295012601241ce84390eae2cec0b7865f04aa070c187404980462f2c10c81030521010681880e901fa14bc692828d073a024c21d400f8ac2022c3e78071001e012401c86150add003e16c84630082401c6729043001d010629582d90d2e068c0209031012e006c08780cb0289012604580710f9e000c16c8049206a401c28385cf01f6098473c404980e21f3c04580610a0e010434b86c301b1010616c86972062006c08780490196030c40d804102010186038808b00c2024c051875680e315843e7808b00e2349429780f708c602a42c1810b01fa025c04982ce8217022c2b0846302161fb4327800e821714bc08e40f78f9e022c03880f70a0a0b64818810504322a6434081ef03ad041607e823d005503de045819500e315843e78071099a05b43d240718ac21f3c038850302da03da081c65f04c901c62b087cf011640d403080f70a56024c03840f78116000c27f817f11c603dc3f487ef0fce1e4c32c8fd70f3a040c0828193021618640948a09142a04844fe410b98662f7c6098121164d04160bf810301160b6434b86bd0d620a1c5cf81050c3227f450680ab075e182c7c741058d2e1af416c86b1173e000c6138bdf0d3a0ec416b846f096a034c7e4810b0fda095418941038c2a188c69789fe81ef1aec58b869f17ca18545ee40a383de1a5c3fe80510246094401e81c302b2028c35b82d90d2e01843fe8123035e096405a8023070e132a070c1af0525037e0d381af0801032e097858d0331030e0678114817f194c0d5882c817b155c357827301bd027604e81d2816715b461840a78ada10a204dc285030502662c5821a812f126c024407188c63fd4412822e80bf20947fd40498036012202dcae3063e22ba000c05f000203b40f9805a80bf000402f8071200d022616e85fd00de0a22038c6970311017e000805f05b63384053405f800203dc02f807100fb338403380c280e30004076805a80c7185461d405f80022c7c010856103e6063a02dca1b012d010e153819b0ed500e66da8bb51a81004e2688bc08003000439b82308003004c0008ce10d16027c02d40258c3618845d040018026338416e80010516030a000c01319c21a2c02d876b00020a5c00e82dd00fa07cc69d824101a60d9c0828025011600e4021843119a1010e32580430bfa002c03840438d1e1a440f983bb00be0af41c6842d03d100e627f87a50aba01b47d44025811200e401280430bda0e5424b86770fe20b1435d405b8002004c0f98ce105ba0a5c099404f809e018c5e040138ac2004c1b386970f9e3f7423186bf00b6022c3da80392182068204bc08b1425010e01c84e9004b15441a983571511004e02181f703de004c000808b00720094059807d825e34a2031c391072a2e52027c393072a2e22021d00705ba000417d80f101c6004c0458039004a073c059402581161dc200bc4b90475004e00080f51a760bdc0f782df01160ae40e28770801f097c3304007863e2bd2000c06f00020b6c40b827f03ee3384031810101964042000c367004a1a5c0318001002633840f9824102061a44345817900360414003800f002e08cc0a0401782763e8475483cd1f4a01f41de400f8086003a003c7450082006c0bc81a51a8e06b411b8581000e206c2344013802e0bdc3458001004a1a5c7ee804f0026083a027c2fb01360d9c0d2808b00722a441848838802f018c00d8049009e018c00d800106ce009434b801702da026437c80970086003c3b585210aea06140c6814118a63fe426487d7017e0efa04bc36700c6006c082800103d6351c348868515da022c6788039012e0c0c05e84eb041d02f630c8bc8812f3e8475483e51f55005e1b3800100c608d4021800f0342013c082801b021e009434b80bd002e07dc3eb8691012e3e8475483cd03b63e9205ec01b0202024c06780cb05862aac04bc14100fb3fa4261404f8002041402782bf00c6006c67882350086083a000c063000207cc0bc8ce10d16040c1b380250a06041404f807d017a15e404b829d097e04da05ec07d06ce025c09b81ad02d1025e0d9861d04e901f6044861b0c422abc5d18359160d000603e82f705f607dc3458063004a1a5c2818105012e00047ee83a0812f12441074001834a12fc0498c8f000101f603181df020a018c1b3807d011600e409b820080fb140c1b380250d2e07ac25f868b011600e4647829c80c7018c0128ce10d1602f2031c02500fa018c04b82f680c70094294807d01d204ac1a8806301c20acc021808b060d04ae348828081c307440124063873a018a03ec0250a5201f460c82530f9d01f624d802509ee15840128697020a09c43e7402580fa009467082db00de040c1608b1e804b01f467081f30d220b6c037810305ba090407e802b025603340128691019a119416e815b02920382012c09d0049052634282b4825701f4120849905fe)) (q (ReplayFast.packedGroup 6 0x2ba066c00901370424030c001013500260848757206203d481a81f101a6001c000800f0006031c0308b830011031e071804705b21a5c04a8051016a239401e816e80c30424000861500c101a6044852f0d6a01a2051c21903da099a034c1bb0f92087c1084065919e410c0d78fe90cfa1f92021c0910a66010c3f2868b0cfa3f8a029cbc301e209a2026c52f03a9009e3588026806b01ac026400f819a003c029810900ca1804063875703e207e4818803500d2039c04d846305c901a605a82d903d620b42dc819080cb042434b8053001e01bc0328d2504ee1d3a032c10300a604243ab903100d2140c0a0806480d3040c02981090d6a031c007875703e207e416c80cd03522a642d9809b073a427414f82ce80a7003c03481090eae014c04a4069801e0424115903101ea034c00380cd0006011628980690d361854379804480d3042c379869f0c2a2fb2022c10f065e265a007c0a30d6e01a408482d9200e40c4066800f02060324283804481d3412c189400f85b23494074860100de003c101861500f5028e03480cd0212028c2808a0505b2401c81881030d6a0116032806f04f2011404dc6210135028e08482d9200e40c402381f1035234940348697019a028c08180050a0a01bc13c40a3865e028a034c10905b2401c0f89031008e033403486b70fca01441aa80b5035e054a034c1092062038c07a903505b2401c0f8804701a6001c34b80cd0006040c35a88c3049a0026004869b0d3e0cbc4d340218b660082004c0090d7618543f487f10f261b5c085810f00d22eaa087d02507620cbc4ce410b85060cbc4cd4061865e0182083c615029d040e0668600818f0334302406585b21a5c35a81eb018e20b406785ad007a09e4349402780ca009a077c0ef122503f6345867d0e9d019e08f8067062503ee32780c081c303840b940f989fa022408f821d105a0584078c06b169d035623184fd01a903ae10c825b025e03ac0e7404d811e03cc1cf804c81db07b410a80eb839a046c0ac40cd80020422061c7930ebe1f0c2cb826f05da123c376408d81d60232060c463144620a205dcbd3132902a610c8bc281370cc4197883e813301ac083409783da026200fc01f022d02560008b3e80eb162c03a408988fa0332043c6a5030101a65db806912110026197800880fb058c043815880eb0b8c0bd405b9fca362a027c00700020c8a022c0e705b21a5c0f880c1026209144f14041865e211201bc001024d001e00382d906ca025a00ec49f02220a92003c00704960072018c4f90fed0076003801d0082001c16d80bb0002001c01882db0306022c0228d4d04fe0a6401b800101a21af43b480f90c021e9427f82208077038c07880228063001c16d80bb000e00040188045049e016c07a808b0076047429a83a10c02035c01b83c3009e3ecc03a8095161a3ed201dc03100b60114003808b049e025407a82db030600ec19f80a901ea0e8203ac3fd075e300c4088c3a80b7205c00340458462001e0038041838203b400bc56d0c21001e02086af000e155c20381a7002d001e03a8041000e00040458041006201f4022805b011226cc30a81028113022c4e08961135e1aa423880fc80fb000404580a70205005e0d589ad002d00c60008030808301045d38075811601c2030c9b90c422632020c0750d7a022c07d804115762b1c54a8ad911de02240308b8301350186045807c808301d435e80fb00c2022c0208b83136618540614041811600040208d7b167101860458001138a01845c18617131d03ee04580fb0002027c11582f1021603f604589c5138225844b788c1135e161c16a816b039501d608e85230d7a355c3b4808b000201d407e810b8ada26ca07ec96f01fa26f203ecae30c422ac2020c24901f60b5418e89c1134a266403e8041131d02260448ac681fb03ec4b080fd135d040e4de831d15c503f64e089a51182161409f407580ea26d207dc0fb158e1a9c57540fb8d521aac5f340f9937a036630a89c48147028c27984d91081028e4cf84e11085026e1098ad08113133c56c407d801226d44d284cf133101d618e8ad880c326bc4da89a50a7226bc4cc88c112c208944b7405b95760c744cc4031811621a200ec3630f79003e07e819c800f156c58c4001803a001c00782b70001008608f882c801f00745d3800f00e1001e00e8007055e0002003c01d000e0b6410e8142800f003c00e805b174e186c003401d803a0b6c6708031003a1a5c36087690f820b6c40b809b00c2008403a40719a862f6a01dc2db068a03e200ec00f003a00043e98bc6803b00c40e0801d00021f4c01d401d803a01f401dc00f178d0076018800f0d2e01c43e98ce104820b440698175011200ec14b801d025e028c30d8c3f179a2bd460680d90b0a1aa439840a39656248c5ff8c1701461d84215403b80e2022467082dd048207cc3e9803a81872ffc5f180c30a72305a07bc615179103664978b3d048e2bd409a8c0c8187030c0fd40a396562b8c1168bfe80e3003c2b44031801e03640184043834e067a018c0a300621af403881f319c2090416e828b008500c6007803101b30b6c6708770819718845d2404f809e0462051c0a30001024e6b38c38811333840f98d3b011100c6049803101e201c40f98ce105ba04ca054c0d7009e02a2061cb2b069e2b8a054c00b0bfa) (ReplayFast.packedGroup 6 0x18840154059805e40c40698009001600bc003800d0c2a06e44488beb188e23dc610403d801600bc024875703e20b6400a867f00120364310876900570cb4444400d936a272c4cc8025134900163ab82d9017e00f435a80070d2e059c006802b0aba01b402c800480b7002c004861511620cb44e240538eae00ba027c14b0122118c046805f059d00be0058106804b239c1b588f6803b0b64074401584462a62005c00b0002002430a88d90051002e00a803f00120054012800b006203ec053400b804a0074170800b00020024017835f0fc900be033802f0c4627b42ec8a16805f0bd431189ed1402285c1ca846f197a34bc2c2802e804b029400ec015007e012401882c7002a0074005800901ee00942e9866903fa198c313804f09f60192027cdab0bb2014a012c031002a00940e4804e804b002400580150092007401880f7000200945228b01170e2dfc5b084bb06a60b4c2c2862108de2d2437680c10ffe2afa012c00900160054024801d006203dc00080250182189c0708205072a1854029858500b619b42d287cb0f861e4c2cb8d2f05d6297202dcbeb09a2016a029cbe718822ccc1a98cbd15b634ba012c395019618840588b8b17322934584846f09a216145cd401d8092005410e8031058e17ec00d80a30516047c416830d208a055a00dc21d01c1005600d801900120534004861518421854000802900ba0024018801b004a012400583950b0a176430a84e300c21a8c31082c700a60054021801d1a3a24aa00ec7970c76165c16381d905de01dc154849700fe1e6c36c88d51255005600e87ff0f72048c253812d00120bf41d0881f103a00542cb87c70cee326c68e8b8d1206149c585853701ba1b4200ac0151e820dbc79d4061858e00040658a83008624c40db8d1d01b61e5c3cd863b0db2165c212819680bb00941ca80090062006c02480530002306c53b8c4109c618845cc8043124a06dc68e879b0f261b643dc815f194621b40b28537135a300a029c123043a17ec16481bd00d605dc02940478bf60dca01ac2c7043a17ec16481f504cd006e005800100121e9400d8025072a035c5228b7116c22e1c35285910b2a163c03040258016002407b401b801600c43d284ff0012012416380f700d2009406b86b1001200d400d861517d5006e1d786a7202a35fc3cb85370cb2006c20440358012018a012c009001600c402480f709fe1e941638069000201742c2802514d22dc40238bd9184a00742378cbd075e1dfc3cf87cb07e20fbc25a81710b4e02e431e8138804b002400580f70f4a00945b08b87202a1e443c98fd70f7200ca012c009001600c402480f709fe1e94163806900ba000430a8beb0bb216142378cbd202a00d43cb8677004a2a0a02ec7a518362dfc5f38c41038e405440187930f720172034c12d0452166435a821d0bf60dcc158806b1186173438c811f1f123e447a2830d055a1cd40d38f5680cf188c4fb406181861ee43ff803280bb2f9c05e80331881016e2378d20806b138c35183af0a7a35fa019c53d01ba150a017c7970cee009631d859705d6146200ac1e703ba0bac566847308ea0054089401189c611bc29e90328017004400580d5009d008e0a584fd0a5200040a8857d035e0c32005c01100120184012803f09fa0224108800f043207b4017800101f219140a3800b0bfa0f047e58fd104d2011465481510c2a3d2c2568bea8023013c3e280490062008c008804f009a14bc07280f300ba1a54000800900662c6c0374033858e11ec2978001039e07b410c826502a201d2008c0230092087402d801100620b1c2fd8a6300d10046024802301e603944618011043a017401282c70bf6028c145827b04d5004635a86950d820b8404b80108047008c3e2804e8063002403840238092013c29781c50062020464f881b08fe023c02280228063013c29786951636002401a804f0092019c018805d000200cc037c6150052082c6238b8112562fac604806f167100ce0e2839f169e0124163805d0002002442384cd00f2028c2c6800d0d32185401980290416311c4958083167101e61cf80eb00f20984076407988f614bc132815500eb037c186406f836e135c23b816b00f1019e16386b5043a17ec1588267042a07140d840358092002401281c5006a191400585fd028e3a143b440358a5e1a5435a821d0562085458d80350046019c03a402580120092030c0090ad1016e00781bf07760732018c47909f2016c018405d809203bc027c009002d01260048a1a808f01245b840458432047c05b4033860a311a016c001024900763e187930926125c3378c62801f0b8c0544009801e002430a862300020cbc49e401b8c4e05c2007c8310013002408487570002003c001801b003a027c4ad816e803b026c00dc003001e0424818875703e2031c00d800901a6001c000822b0089006e00481090d2e003c00182bb00de05bc7ee810900120aec0304009821200243ab81f100021a5c00780030036033429985cf163605bc145801c80370424004804f0eae07c4818804705b2003c00180cd005a04040f5801b019e01ec02e834d0192141c3fd8537006501ee50285010c2a01ec7bb402d882e1d5c0f89031008e0b6434b8003091606a4082839d0c2a01ec6c38f6d00de141475084a70d6e00b43ad880d1ee23dcc1e680850ede))) (q (q (ReplayFast.packedGroup 5 0x2c5c3f886d702460a8435b8019053600342928b050a6e328a008c0110012005400280ad0086005a008c0051246005c0028031002a002405680351856305c0db8a71009a00644308039018a036c0088bff0a4a2c2c6188537040d0046008886c801f02b427d80a1001e008400f81231a7e02640ae4011a0564092004c0150062004c0048003000a00bc00d8011007e0312008c20d03ca137443d82c716061fa43f387931fae1e745948bbf0d2a14a427e814b1636027400887d91592189c0da803c803700240028031005e005400981e509ba1a7c43d80030036030401e8627007e0ebc0628b030fde19642d4820501c1004e0048003000a00bc015869f09b21aec3f487930026083400e80c500460a840be886116520b2a011c005001200bc34f800309b21aec3f886d7021a0b2a00ec69f09b21aec3f886d70a7a03fc0f2401380120014018802f0d3e000c01584d90d761f9c3ce87e90f2621ec00a8013018a1ac45d38027007a0a840f287c510c20a3c62b80290a6e2acc05540138d3e136435d87f10dae1f9c7eb80328013002401f8031000a29c4056801500122de45f180c5186200744308013002e11bc352800516f20b1c027801b03fa248c61585d301b6273c10b8494803b0b1c002801d043207b40228265004632a200ec6950a5213f40a58b1b0422248c6b38b2b013a098c5ff4009802e00140188be3002a305c00480c5174e30ac35380ad14e20b1c01381e5124630c41d785870f8a21845eb80db08a2240433486650f2e174c31389ee801300c40028015182e2f8c05682c70d921a9429e80090d6a08742fd8047003a0ac40f28c3100d6135c2b688c311e6021c50c81b708a209f451689228013001400a8be3015a30ac5bc8005182e14f426b80091782005c0028c1701de248c65187b71fae181c6184013827a004a01ec257185500c600281e303c100be1558be28057274460b40218a52012a00ec005069a18d4049401590622f1a008c32914bd003658187f10dae0ca40ff886d14bd002e19780548013138c29e81c70022200c37485430f760372002c02f00b640d400282d90d2e002400587570062005c00a90cb03fa008484e400b805e016c002800b0012014c00b852b00e6003200acfdd08c61afc427400d823e0072002c02f009240c43ab81f903e2001405a805b04ba048c3fe8095077606bc4094005805e40c40698007001200ac004802f009240c43ab81f1001a001400380d3002900166928004801b00bc81880d3000e0024006802b81ea005630a8c4717922fac0128c20801b00bc024875703e240c406982d9000e002c00480150cfe00f400680590b9e) (ReplayFast.packedGroup 3 0x2ca007cc390126098c5954003937a000c0074011800a00441978c3917c62f040128c16802326844d889bf004a2652007c9a1137e02ec4de400d80120b64465800b8002001400589bd065a22ba005c33100810026004800500160822004c00500120034007852d01fa02b427d8dc30fc9003e0068009000a003a006c00d0022000c0188009002a001405689d103ca40a401a804309de218412b820d162e11541c887e90fde1e4c323849707e6034c02b807c801b0044002801500620024056803504ae0a844e8800303ca13bc58b87f10dae0034086820c801b001401880110006005400480ad006a095c4e881e509de)) (q (ReplayFast.packedGroup 2 0x1e001808a800b2bc430a8ae28007002416c8003000e002c34482f7000a1ff4028821f035e00ec1dd88148017000c00482d90d2e001c5d8800500a2097401640078006002401b800580160022001c009000640d40054003801200040028007001a40c4069801100060cbc115800712462f8c5ff800f01a2) (q (ReplayFast.packedGroup 1 0xc6400580010051001e0038af08017001c4e24009801600040044005863a001c0024009801229c40018d5c800b000c002400b80060922004c0031179) (ReplayFast.packedGroup 0 0x8615001100060018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32088 : (runProg 6 (evenMask 217) (s32088,get4 s32088 0) p32088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h79 h80 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s32088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),(R Z5283 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R Z5828 u117 117),Z1888,Z1888⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6512,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z267,(R Z4848 u100 100),Z267,Z267⟩,⟨Z1054,(R Z5415 u124 124),Z1054,Z1054⟩,⟨(R u121 Z2121 121),Z6014,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z488,(R Z5008 u117 117),Z488,Z488⟩,⟨(R u28 Z1347 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2291 u124 124),Z6168,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3372,Z7014,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z641 79),(R Z5135 u100 100),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1695 65),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6338 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3656,Z7520,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4575 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u67 67) u87 87),(R Z5315 u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u54 Z1940 54),(R (R Z5848 u117 117) u124 124),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6588,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4883 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z5449 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,Z6046,Z2186,Z2186⟩,⟨(R u57 Z3022 57),(R Z6791 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z5044 u114 114),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5568 u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2377 126),Z6212,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7080 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u94 94),(R Z5159 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5750 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z6374,Z2632,Z2632⟩,⟨Z3719,Z7772,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5359 u100 100) u117 117),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5868 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z6626,Z2850,Z2850⟩⟩,⟨⟨Z387,(R Z4919 u124 124),Z387,Z387⟩,⟨(R u32 Z1187 32),(R Z5475 u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2236,Z6090,Z2236,Z2236⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6886 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z557,Z5073,Z557,Z557⟩,⟨Z1490,(R Z5655 u100 100),Z1490,Z1490⟩,⟨Z2413,Z6252,Z2413,Z2413⟩,⟨Z3472,Z7240,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R Z5185 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5777 u114 114) u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2657,Z6418,Z2657,Z2657⟩,⟨Z3775,Z7813,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z162,(R Z4797 u124 124),Z162,Z162⟩,⟨Z1012,(R Z5393 u117 117),Z1012,Z1012⟩,⟨Z2055,Z5978,Z2055,Z2055⟩,⟨(R (R Z2925 u118 118) u128 128),Z6668,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z467,Z4951,Z467,Z467⟩,⟨(R u121 Z1274 121),(R Z5496 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z6126,Z2252,Z2252⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5100 u124 124),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1592,(R (R Z5678 u100 100) u124 124),Z1592,Z1592⟩,⟨Z2459,(R Z6302 u80 80),Z2459,Z2459⟩,⟨Z3589,(R Z7442 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z877,(R Z5231 u117 117),Z877,Z877⟩,⟨Z1832,(R Z5804 u114 114),Z1832,Z1832⟩,⟨Z2674,Z6464,Z2674,Z2674⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4253,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R Z5292 u114 114),Z924,Z924⟩,⟨Z1897,(R (R Z5833 u117 117) u124 124),Z1897,Z1897⟩,⟨(R u54 Z2722 54),Z6522,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z272,(R Z4857 u124 124),Z272,Z272⟩,⟨(R (R Z1074 u69 69) u117 117),Z5421,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z6715,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z492,(R Z5017 u117 117),Z492,Z492⟩,⟨Z1381,(R Z5540 u124 124),Z1381,Z1381⟩,⟨Z2295,(R Z6176 u80 80),Z2295,Z2295⟩,⟨Z3378,Z7059,Z3378,Z3378⟩⟩,⟨⟨Z653,Z5140,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5715 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6346 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z7608,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4659 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R Z5323 u117 117),Z970,Z970⟩,⟨Z1955,(R Z5854 u114 114),Z1955,Z1955⟩,⟨Z2826,Z6600,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z4888,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5458 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z6056,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z6852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5051 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5574 u114 114),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2386 126),Z6220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7137,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5165,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1763 u114 114),(R Z5755 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2638,Z6382,Z2638,Z2638⟩,⟨Z3737,Z7791,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4766 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),(R Z5367 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),(R Z5872 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6636,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4931 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5481,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2240,Z6100,Z2240,Z2240⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨(R u28 Z563 28),Z5080,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1498 u94 94),(R (R Z5661 u100 100) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2426 u15 15),Z6268,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3500,Z7290,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R Z5190 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R (R Z5784 u117 117) u124 124),Z1820,Z1820⟩,⟨Z2661,Z6428,Z2661,Z2661⟩,⟨Z3784,Z7828,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z166,(R Z4811 u124 124),Z166,Z166⟩,⟨(R Z1020 u92 92),(R Z5401 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5986,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6680,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z476,(R Z4960 u114 114),Z476,Z476⟩,⟨(R u121 Z1280 121),Z5500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3323,Z6928,Z3323,Z3323⟩⟩,⟨⟨Z606,Z5108,Z606,Z606⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5685 u100 100) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6314 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z7464 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z885,(R (R Z5254 u100 100) u117 117),Z885,Z885⟩,⟨Z1836,Z5810,Z1836,Z1836⟩,⟨Z2678,Z6476,Z2678,Z2678⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5300 u114 114),Z940,Z940⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5838 u114 114),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R Z2745 u61 61),Z6532,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,(R Z4864 u117 117),Z293,Z293⟩,⟨Z1079,(R Z5427 u117 117),Z1079,Z1079⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z6733 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z516 u15 15),(R Z5030 u114 114),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1390 u92 92),Z5552,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6186,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z7069 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5148,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5739 u114 114) u117 117),Z1723,Z1723⟩,⟨(R u54 Z2572 54),Z6354,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3707,Z7708,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4744,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5334 u114 114),Z974,Z974⟩,⟨Z1968,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1968,Z1968⟩,⟨Z2830,Z6608,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4899 u117 117) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5462 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z6072,Z2210,Z2210⟩,⟨(R u121 Z3057 121),Z6861,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z548,(R Z5056 u124 124),Z548,Z548⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5578,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u126 Z2393 126),Z6232,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7164,Z3447,Z3447⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5172 u114 114),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1787,(R Z5764 u117 117),Z1787,Z1787⟩,⟨Z2645,Z6392,Z2645,Z2645⟩,⟨Z3754,Z7799,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,Z5375,Z997,Z997⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨Z2878,Z6648,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4940 u100 100),Z436,Z436⟩,⟨Z1235,(R Z5486 u124 124),Z1235,Z1235⟩,⟨Z2244,Z6108,Z2244,Z2244⟩,⟨(R (R Z3234 u61 61) u64 64),Z6895,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z5085,Z574,Z574⟩,⟨(R u32 Z1555 32),(R (R Z5666 u100 100) u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2433,Z6284,Z2433,Z2433⟩,⟨Z3517,(R Z7300 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R Z5204 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z5792 u117 117),Z1824,Z1824⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3820,Z7851,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4825,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1025,(R (R Z5406 u114 114) u124 124),Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z480,Z4965,Z480,Z480⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5504 u117 117) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2260,Z6148,Z2260,Z2260⟩,⟨Z3328,(R Z6939 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z621 u15 15),(R Z5127 u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5691 u100 100) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6322 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3635,(R Z7472 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z895,(R Z5264 u117 117),Z895,Z895⟩,⟨Z1842,(R Z5817 u114 114),Z1842,Z1842⟩,⟨Z2682,Z6488,Z2682,Z2682⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4393,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,(R Z5307 u117 117),Z945,Z945⟩,⟨Z1925,(R Z5842 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6580,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4874 u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1103,(R Z5444 u100 100),Z1103,Z1103⟩,⟨Z2175,Z6038,Z2175,Z2175⟩,⟨Z3018,Z6760,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z520 79),(R Z5036 u114 114),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5562 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2342,Z6200,Z2342,Z2342⟩,⟨Z3413,(R Z7075 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z5155 u124 124),Z683,Z683⟩,⟨Z1734,(R Z5745 u124 124),Z1734,Z1734⟩,⟨Z2613,Z6366,Z2613,Z2613⟩,⟨Z3713,Z7728,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4749 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z5355 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1975 u118 118),(R (R Z5862 u114 114) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2840,Z6616,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z341 7),Z4905,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5469 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨(R u28 Z3091 28),Z6876,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z553,Z5065,Z553,Z553⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5582 u117 117) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3458,(R Z7193 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5179 u114 114) u117 117),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1791,(R Z5772 u124 124),Z1791,Z1791⟩,⟨Z2649,Z6400,Z2649,Z2649⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z152,(R Z4787 u100 100),Z152,Z152⟩,⟨Z1003,(R Z5384 u114 114),Z1003,Z1003⟩,⟨Z2047,(R Z5970 u80 80),Z2047,Z2047⟩,⟨Z2910,Z6656,Z2910,Z2910⟩⟩,⟨⟨Z456,Z4945,Z456,Z456⟩,⟨(R u121 Z1265 121),(R Z5492 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,Z6116,Z2248,Z2248⟩,⟨(R Z3261 u128 128),Z6899,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5093,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1566,(R Z5673 u100 100),Z1566,Z1566⟩,⟨(R u79 Z2440 79),(R Z6294 u80 80),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3524,Z7375,Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z5220 u124 124),Z864,Z864⟩,⟨Z1828,(R Z5800 u124 124),Z1828,Z1828⟩,⟨Z2669,Z6448,Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4843 u100 100) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5411,Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z6006,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z6696,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,Z4978,Z484,Z484⟩,⟨(R Z1339 u94 94),(R Z5508 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z6158,Z2272,Z2272⟩,⟨Z3353,Z6957,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z628 79),(R Z5131 u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,(R Z6330 u80 80),Z2491,Z2491⟩,⟨Z3647,(R Z7486 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z907,Z5277,Z907,Z907⟩,⟨Z1876,(R Z5823 u114 114),Z1876,Z1876⟩,⟨Z2686,Z6502,Z2686,Z2686⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u114 114),Z5284,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1893,(R Z5830 u124 124),Z1893,Z1893⟩,⟨(R (R Z2717 u100 100) u124 124),Z6514,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z268,Z4852,Z268,Z268⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5417 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2123 121),Z6016,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z6710,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z489,(R Z5010 u124 124),Z489,Z489⟩,⟨(R u28 Z1349 28),Z5537,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6170,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩,⟨⟨Z644,(R (R Z5136 u100 100) u124 124),Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R Z5704 u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6340 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3661,Z7555,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4595,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z966 u67 67) u87 87),Z5317,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1951,(R Z5849 u117 117),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6592,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4885 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5450 u100 100) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨(R u57 Z3029 57),Z6848,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z529,(R (R Z5045 u114 114) u124 124),Z529,Z529⟩,⟨(R u28 Z1403 28),Z5571,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2380 126),Z6214,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7081 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5161 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),Z5751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,Z6376,Z2634,Z2634⟩,⟨Z3722,Z7777,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R Z5360 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),(R (R Z5869 u117 117) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z6628,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,Z5476,Z1195,Z1195⟩,⟨Z2237,Z6092,Z2237,Z2237⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 Z558 28),(R Z5076 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1495 u94 94),(R (R Z5657 u100 100) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2415,Z6260,Z2415,Z2415⟩,⟨Z3488,Z7246,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),(R Z5187 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5778 u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2658,Z6420,Z2658,Z2658⟩,⟨Z3776,Z7816,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,Z4799,Z163,Z163⟩,⟨Z1015,(R Z5395 u124 124),Z1015,Z1015⟩,⟨Z2070,Z5980,Z2070,Z2070⟩,⟨(R (R Z2926 u118 118) u128 128),Z6672,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z469,Z4952,Z469,Z469⟩,⟨(R u121 Z1276 121),(R (R Z5497 u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6128,Z2253,Z2253⟩,⟨Z3320,Z6924,Z3320,Z3320⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5101,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u79 Z1595 79),(R Z5680 u100 100),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2461,(R Z6304 u80 80),Z2461,Z2461⟩,⟨Z3591,(R Z7457 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z879,(R Z5248 u100 100),Z879,Z879⟩,⟨Z1833,(R (R Z5805 u114 114) u124 124),Z1833,Z1833⟩,⟨Z2675,Z6468,Z2675,Z2675⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4255,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R Z5294 u117 117),Z928,Z928⟩,⟨Z1902,(R Z5834 u117 117),Z1902,Z1902⟩,⟨(R u54 Z2723 54),Z6524,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z290,Z4859,Z290,Z290⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5423,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u121 Z2960 121),(R Z6716 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,(R Z5019 u124 124),Z493,Z493⟩,⟨Z1384,Z5541,Z1384,Z1384⟩,⟨Z2310,Z6178,Z2310,Z2310⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z5142 u114 114),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5723 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6348 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7628,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4715 u117 117) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5324,Z971,Z971⟩,⟨Z1957,(R (R Z5855 u114 114) u124 124),Z1957,Z1957⟩,⟨Z2827,Z6602,Z2827,Z2827⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4889 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1132 7),Z5459,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z6060,Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z5052 u117 117) u124 124),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1409 28),(R (R Z5575 u114 114) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2388 126),Z6224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7143,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5166 u114 114),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5757 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2642,Z6384,Z2642,Z2642⟩,⟨Z3739,Z7792,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z988 28),(R Z5369 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6638,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4933 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5482 u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨Z564,Z5081,Z564,Z564⟩,⟨Z1499,(R Z5662 u100 100),Z1499,Z1499⟩,⟨(R Z2427 u15 15),Z6272,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3501,Z7292,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z5192 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z5785 u117 117),Z1821,Z1821⟩,⟨Z2662,Z6430,Z2662,Z2662⟩,⟨Z3786,Z7832,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z181,Z4812,Z181,Z181⟩,⟨(R Z1021 u92 92),(R Z5403 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5988,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z2939 57),Z6682,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z477,Z4961,Z477,Z477⟩,⟨(R u28 Z1290 28),(R Z5501 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2257,Z6140,Z2257,Z2257⟩,⟨Z3324,Z6929,Z3324,Z3324⟩⟩,⟨⟨Z609,(R Z5109 u114 114),Z609,Z609⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5686 u100 100),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6316 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3619,(R Z7465 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z887,(R Z5255 u100 100),Z887,Z887⟩,⟨Z1837,(R (R Z5812 u117 117) u124 124),Z1837,Z1837⟩,⟨Z2679,Z6480,Z2679,Z2679⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4367,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5301 u114 114) u124 124),Z941,Z941⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5839 u114 114) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6570,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4866 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1082,Z5428,Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z6032,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z6744,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z517,Z5031,Z517,Z517⟩,⟨(R Z1391 u92 92),(R Z5553 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6188,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7071 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5150,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R Z5740 u114 114),Z1724,Z1724⟩,⟨Z2576,Z6356,Z2576,Z2576⟩,⟨Z3708,Z7710,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4745 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z975 28),(R Z5336 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1971 u118 118),(R (R Z5859 u114 114) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2836,Z6610,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4900 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5463,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z6864,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z5061 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1447,(R Z5579 u124 124),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z6234 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7167,Z3451,Z3451⟩⟩,⟨⟨(R u32 Z770 32),(R Z5174 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1788,(R Z5766 u124 124),Z1788,Z1788⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4778 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z5376 u114 114),Z999,Z999⟩,⟨Z2031,Z5964,Z2031,Z2031⟩,⟨(R u54 Z2879 54),Z6650,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z440,Z4942,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5487,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6110 u80 80),Z2245,Z2245⟩,⟨(R Z3258 u128 128),Z6896,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z576,(R Z5086 u124 124),Z576,Z576⟩,⟨(R u32 Z1557 32),(R (R Z5668 u100 100) u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u79 Z2434 79),Z6286,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3519,(R Z7304 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R Z5206 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5794 u124 124),Z1825,Z1825⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3823,Z7852,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4839 u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1027,(R Z5407 u114 114),Z1027,Z1027⟩,⟨(R u57 Z2091 57),Z6000,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6690,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z481,Z4968,Z481,Z481⟩,⟨Z1322,(R Z5505 u117 117),Z1322,Z1322⟩,⟨Z2261,Z6150,Z2261,Z2261⟩,⟨Z3337,(R Z6943 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z623 u15 15),(R Z5128 u100 100),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1659,(R (R Z5693 u100 100) u114 114),Z1659,Z1659⟩,⟨Z2481,(R Z6324 u80 80),Z2481,Z2481⟩,⟨Z3642,(R Z7477 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z901,(R Z5271 u114 114),Z901,Z901⟩,⟨Z1844,(R Z5819 u117 117),Z1844,Z1844⟩,⟨Z2683,Z6492,Z2683,Z2683⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4405 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,(R (R Z5308 u117 117) u124 124),Z947,Z947⟩,⟨Z1928,(R Z5845 u124 124),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6582,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R Z298 u69 69),Z4875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1105,(R Z5445 u100 100),Z1105,Z1105⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨(R u57 Z3019 57),(R Z6764 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z522,(R Z5038 u117 117),Z522,Z522⟩,⟨(R u28 Z1398 28),Z5563,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2344,Z6202,Z2344,Z2344⟩,⟨Z3415,(R Z7077 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z696,Z5156,Z696,Z696⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨Z2619,Z6368,Z2619,Z2619⟩,⟨Z3715,Z7731,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z979 28),(R Z5356 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1976 u118 118),(R (R Z5864 u117 117) u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2842,Z6618,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z342 7),(R Z4909 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5471 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R (R Z3092 u58 58) u64 64),Z6879,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z5067 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5583 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6244,Z2404,Z2404⟩,⟨Z3469,(R Z7194 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u32 Z778 32),(R Z5180 u114 114),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1805,(R Z5774 u114 114),Z1805,Z1805⟩,⟨Z2651,Z6404,Z2651,Z2651⟩,⟨Z3760,Z7810,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z157,Z4789,Z157,Z157⟩,⟨Z1006,(R Z5386 u117 117),Z1006,Z1006⟩,⟨Z2052,(R Z5972 u80 80),Z2052,Z2052⟩,⟨Z2911,Z6660,Z2911,Z2911⟩⟩,⟨⟨Z459,(R Z4946 u114 114),Z459,Z459⟩,⟨(R u121 Z1268 121),Z5493,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,Z6118,Z2249,Z2249⟩,⟨Z3263,Z6900,Z3263,Z3263⟩⟩,⟨⟨(R Z594 u80 80),Z5095,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1568,(R (R Z5674 u100 100) u114 114),Z1568,Z1568⟩,⟨(R u79 Z2446 79),(R Z6296 u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3545,(R Z7408 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z868,Z5221,Z868,Z868⟩,⟨Z1829,Z5801,Z1829,Z1829⟩,⟨Z2670,Z6452,Z2670,Z2670⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4844 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5412 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z6698,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z485,(R (R Z4996 u100 100) u114 114),Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5524 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2275,Z6160,Z2275,Z2275⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5132 u100 100) u114 114),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1689 65),(R (R Z5697 u100 100) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),(R Z6332 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3649,(R Z7487 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z912 u114 114),Z5278,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1877,(R (R Z5824 u114 114) u117 117),Z1877,Z1877⟩,⟨Z2699,Z6504,Z2699,Z2699⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5286 u114 114),Z917,Z917⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6516,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z269,(R Z4853 u114 114),Z269,Z269⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5419 u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2125 121),Z6018,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z6712,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z490,Z5011,Z490,Z490⟩,⟨Z1358,(R Z5538 u117 117),Z1358,Z1358⟩,⟨(R (R Z2293 u100 100) u124 124),Z6172,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3375,(R Z7038 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u69 69),(R Z5137 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R (R Z5705 u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6342 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7559,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4633 u117 117),Z35,Z35⟩,⟨(R (R Z968 u67 67) u87 87),Z5318,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1952,(R Z5852 u124 124),Z1952,Z1952⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6594,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4886,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5451 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2188,Z6050,Z2188,Z2188⟩,⟨(R u57 Z3030 57),Z6849,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5049 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5572 u114 114),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2382 126),Z6216,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5163 u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5752 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2635,Z6378,Z2635,Z2635⟩,⟨Z3733,Z7778,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4762 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z985 28),(R (R Z5361 u100 100) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),(R Z5870 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6632,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4928,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R Z5477 u117 117),Z1205,Z1205⟩,⟨Z2238,Z6094,Z2238,Z2238⟩,⟨(R u126 Z3205 126),Z6888,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u28 Z560 28),Z5078,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1496 u94 94),(R Z5658 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2423 u15 15),Z6262,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3489,Z7268,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5188 u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5781 u124 124),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2659,Z6422,Z2659,Z2659⟩,⟨Z3780,Z7823,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R Z4807 u114 114),Z164,Z164⟩,⟨(R Z1017 u92 92),(R Z5397 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5982,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6674,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z470,Z4955,Z470,Z470⟩,⟨(R u121 Z1277 121),(R Z5498 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6134,Z2254,Z2254⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z5103 u100 100),Z599,Z599⟩,⟨(R u79 Z1598 79),(R (R Z5681 u100 100) u114 114),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2463,(R Z6306 u80 80),Z2463,Z2463⟩,⟨Z3596,(R Z7458 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z882,(R (R Z5252 u100 100) u114 114),Z882,Z882⟩,⟨Z1834,(R Z5807 u117 117),Z1834,Z1834⟩,⟨Z2676,Z6472,Z2676,Z2676⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4287,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5298 u114 114),Z935,Z935⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5835 u124 124),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u54 Z2729 54),Z6526,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z291,Z4861,Z291,Z291⟩,⟨Z1076,(R Z5425 u114 114),Z1076,Z1076⟩,⟨Z2140,Z6026,Z2140,Z2140⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z5025 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1388 u92 92),(R Z5547 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6180,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z5144 u117 117),Z657,Z657⟩,⟨Z1706,(R Z5730 u124 124),Z1706,Z1706⟩,⟨(R (R Z2556 u114 114) u117 117),Z6350,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3691,Z7641,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4719 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),(R Z5325 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1959,(R Z5856 u114 114),Z1959,Z1959⟩,⟨Z2828,Z6604,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R Z4891 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5460 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨(R u121 Z3055 121),Z6858,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z546,(R Z5053 u117 117),Z546,Z546⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5576 u114 114),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u126 Z2390 126),Z6226,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7148,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5168 u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1765,(R Z5759 u124 124),Z1765,Z1765⟩,⟨Z2643,Z6386,Z2643,Z2643⟩,⟨Z3741,Z7796,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z87,(R Z4772 u100 100),Z87,Z87⟩,⟨Z989,(R Z5371 u124 124),Z989,Z989⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6644,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5483,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6893,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R Z5082 u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,(R Z5663 u100 100),Z1553,Z1553⟩,⟨Z2428,Z6276,Z2428,Z2428⟩,⟨Z3503,(R Z7298 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),Z5193,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5786 u124 124),Z1822,Z1822⟩,⟨Z2663,Z6432,Z2663,Z2663⟩,⟨Z3789,Z7843,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4817,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R Z1022 u92 92),(R (R Z5404 u114 114) u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6684,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z478,(R Z4962 u117 117),Z478,Z478⟩,⟨(R u28 Z1291 28),Z5502,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨Z3325,(R Z6937 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z5111 u117 117),Z618,Z618⟩,⟨(R u32 Z1614 32),(R (R Z5687 u100 100) u114 114),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6318 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3620,(R Z7466 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z891,(R (R Z5256 u100 100) u124 124),Z891,Z891⟩,⟨Z1838,(R Z5813 u117 117),Z1838,Z1838⟩,⟨Z2680,Z6484,Z2680,Z2680⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4377,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5302 u114 114),Z942,Z942⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5840 u114 114),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6572,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4868,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u54 Z1083 54),(R Z5429 u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6034,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6749 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z518 u15 15),(R Z5032 u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1392 u92 92),Z5559,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z6190,Z2336,Z2336⟩,⟨Z3390,(R Z7073 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5151 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5741 u114 114) u124 124),Z1726,Z1726⟩,⟨(R u54 Z2579 54),Z6358,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3710,Z7718,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4747 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R Z5353 u100 100),Z976,Z976⟩,⟨(R Z1973 u118 118),(R (R Z5860 u114 114) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2837,Z6612,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),(R Z4901 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5466,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z6076,Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z6865,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,Z5063,Z551,Z551⟩,⟨Z1461,Z5580,Z1461,Z1461⟩,⟨Z2396,(R Z6236 u80 80),Z2396,Z2396⟩,⟨Z3452,Z7170,Z3452,Z3452⟩⟩,⟨⟨Z771,(R Z5176 u124 124),Z771,Z771⟩,⟨Z1789,(R Z5768 u114 114),Z1789,Z1789⟩,⟨Z2647,Z6396,Z2647,Z2647⟩,⟨Z3757,Z7806,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4782 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,(R Z5378 u117 117),Z1000,Z1000⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨Z2885,Z6652,Z2885,Z2885⟩⟩,⟨⟨Z452,Z4943,Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5488 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R Z6112 u80 80),Z2246,Z2246⟩,⟨(R Z3259 u128 128),Z6897,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z581,Z5087,Z581,Z581⟩,⟨(R u32 Z1558 32),(R (R Z5670 u100 100) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u79 Z2437 79),Z6288,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3521,Z7366,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R Z5216 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z5795,Z1826,Z1826⟩,⟨Z2667,Z6444,Z2667,Z2667⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4840 u100 100),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1032,(R Z5408 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2093 57),Z6002,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),Z6692,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z482,Z4971,Z482,Z482⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5506 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2262,Z6152,Z2262,Z2262⟩,⟨Z3351,(R Z6944 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z625 u15 15),(R Z5129 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6326 u80 80),Z2482,Z2482⟩,⟨Z3644,(R Z7481 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z902,(R Z5273 u117 117),Z902,Z902⟩,⟨Z1871,(R Z5821 u124 124),Z1871,Z1871⟩,⟨Z2684,Z6498,Z2684,Z2684⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4545 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z5309 u117 117),Z952,Z952⟩,⟨Z1931,Z5846,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6584,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4876,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5447 u100 100),Z1108,Z1108⟩,⟨Z2183,(R Z6042 u80 80),Z2183,Z2183⟩,⟨(R u57 Z3020 57),(R Z6784 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z523,(R Z5042 u114 114),Z523,Z523⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5564 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2346,Z6204,Z2346,Z2346⟩,⟨Z3422,(R Z7078 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5157,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1743,(R Z5747 u117 117),Z1743,Z1743⟩,⟨Z2620,Z6370,Z2620,Z2620⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4756 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R (R Z5357 u100 100) u114 114),Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z5865 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z6620,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z343 7),Z4914,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5472,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6884,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z555,(R Z5069 u117 117),Z555,Z555⟩,⟨Z1484,(R Z5584 u124 124),Z1484,Z1484⟩,⟨Z2407,Z6246,Z2407,Z2407⟩,⟨Z3470,(R Z7198 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5181 u114 114) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5775 u114 114) u117 117),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2652,Z6408,Z2652,Z2652⟩,⟨Z3762,Z7811,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,(R Z4793 u114 114),Z160,Z160⟩,⟨Z1008,(R Z5388 u124 124),Z1008,Z1008⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨Z2914,Z6664,Z2914,Z2914⟩⟩,⟨⟨Z460,(R Z4948 u117 117),Z460,Z460⟩,⟨(R u121 Z1270 121),(R Z5494 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,Z6120,Z2250,Z2250⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5096 u114 114),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1579 u15 15),(R Z5675 u100 100),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2448 u103 103),(R Z6298 u80 80),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3546,(R Z7409 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z873,(R Z5223 u100 100),Z873,Z873⟩,⟨Z1830,(R Z5802 u114 114),Z1830,Z1830⟩,⟨Z2671,Z6460,Z2671,Z2671⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4846 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5413 u117 117) u124 124),Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z6702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z486,(R (R Z4998 u100 100) u117 117),Z486,Z486⟩,⟨Z1341,(R (R Z5526 u100 100) u114 114),Z1341,Z1341⟩,⟨Z2281,Z6162,Z2281,Z2281⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩,⟨⟨Z635,(R Z5133 u100 100),Z635,Z635⟩,⟨(R u65 Z1692 65),(R Z5699 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6334 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3651,(R Z7488 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z913 u114 114),(R Z5279 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1879,(R Z5825 u114 114),Z1879,Z1879⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6506,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4221,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,(R Z5288 u117 117),Z919,Z919⟩,⟨Z1895,(R Z5832 u117 117),Z1895,Z1895⟩,⟨(R u54 Z2720 54),Z6518,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z270,Z4856,Z270,Z270⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5420,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2126 121),Z6020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z6713,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z491,(R Z5015 u114 114),Z491,Z491⟩,⟨Z1378,Z5539,Z1378,Z1378⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6174 u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3376,Z7051,Z3376,Z3376⟩⟩,⟨⟨Z652,Z5138,Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R Z5707 u100 100) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6344 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,Z7560,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4635 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5321 u114 114),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1954,(R (R Z5853 u114 114) u117 117),Z1954,Z1954⟩,⟨Z2825,Z6596,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4887 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5452 u100 100) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,Z5050,Z535,Z535⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5573 u114 114) u117 117),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2384 126),Z6218,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5164,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5754,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2637,Z6380,Z2637,Z2637⟩,⟨Z3735,Z7787,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4764 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5362 u100 100),Z986,Z986⟩,⟨(R u7 Z1992 7),(R (R Z5871 u117 117) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6634,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R Z5479 u124 124),Z1221,Z1221⟩,⟨Z2239,Z6098,Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6889,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u28 Z562 28),Z5079,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1497 u94 94),(R (R Z5659 u100 100) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2425 u15 15),Z6264,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,Z7270,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z5189 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5783 u117 117),Z1819,Z1819⟩,⟨Z2660,Z6424,Z2660,Z2660⟩,⟨Z3782,Z7827,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z165,(R Z4809 u117 117),Z165,Z165⟩,⟨(R Z1018 u92 92),(R Z5399 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5984,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2929 u128 128),Z6676,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z472,Z4958,Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5499 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6136,Z2255,Z2255⟩,⟨Z3322,Z6927,Z3322,Z3322⟩⟩,⟨⟨Z605,Z5107,Z605,Z605⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5683 u100 100) u117 117),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2472,(R Z6308 u80 80),Z2472,Z2472⟩,⟨Z3610,(R Z7463 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z884,(R Z5253 u100 100),Z884,Z884⟩,⟨Z1835,(R Z5809 u124 124),Z1835,Z1835⟩,⟨Z2677,Z6474,Z2677,Z2677⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4297 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5299 u114 114) u117 117),Z938,Z938⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5837 u124 124),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2735,Z6528,Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4862 u114 114),Z292,Z292⟩,⟨Z1077,Z5426,Z1077,Z1077⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z6732,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5027 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1389 u92 92),Z5550,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6184,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R Z7068 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z663,(R Z5146 u124 124),Z663,Z663⟩,⟨Z1712,(R Z5738 u114 114),Z1712,Z1712⟩,⟨(R u54 Z2566 54),Z6352,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3696,Z7669,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4736,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5326,Z973,Z973⟩,⟨Z1963,(R (R Z5857 u114 114) u117 117),Z1963,Z1963⟩,⟨Z2829,Z6606,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4892 u114 114) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5461,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z6070,Z2207,Z2207⟩,⟨(R u121 Z3056 121),Z6859,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z547,(R Z5054 u124 124),Z547,Z547⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5577 u117 117),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u126 Z2391 126),Z6228,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7163,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5170 u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1773,(R Z5762 u114 114),Z1773,Z1773⟩,⟨Z2644,Z6390,Z2644,Z2644⟩,⟨Z3750,Z7798,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4774,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z990 28),Z5373,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),Z5958,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6646,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4938,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5484 u117 117),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z6894,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z5084 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1554 32),(R Z5665 u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u79 Z2431 79),Z6280,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3505,(R Z7299 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z5202 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5790 u114 114),Z1823,Z1823⟩,⟨Z2664,Z6434,Z2664,Z2664⟩,⟨Z3806,Z7844,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4822 u117 117),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1023,(R Z5405 u114 114),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z6686,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z479,(R Z4964 u124 124),Z479,Z479⟩,⟨(R u28 Z1302 28),(R Z5503 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2259,Z6144,Z2259,Z2259⟩,⟨Z3326,(R Z6938 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z620 u15 15),(R Z5113 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5689 u100 100) u117 117),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2479 u64 64),(R Z6320 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3632,(R Z7467 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z892,(R Z5262 u114 114),Z892,Z892⟩,⟨Z1839,(R Z5816 u124 124),Z1839,Z1839⟩,⟨Z2681,Z6486,Z2681,Z2681⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4389,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5305 u124 124),Z943,Z943⟩,⟨Z1924,(R (R Z5841 u114 114) u124 124),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6576,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4869,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1088,Z5430,Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),Z6036,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6755,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z519 u15 15),Z5035,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1393,Z5561,Z1393,Z1393⟩,⟨Z2339,Z6192,Z2339,Z2339⟩,⟨Z3412,(R Z7074 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5153 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,Z5744,Z1729,Z1729⟩,⟨(R Z2584 u58 58),Z6360,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3712,Z7726,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4748,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z5354 u100 100),Z977,Z977⟩,⟨(R Z1974 u118 118),(R Z5861 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2839,Z6614,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),Z4904,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5467 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z6874,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z552 28),Z5064,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5581 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3454,Z7172,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z774 32),(R Z5178 u114 114),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1790,(R Z5770 u117 117),Z1790,Z1790⟩,⟨Z2648,Z6398,Z2648,Z2648⟩,⟨Z3758,Z7808,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4784,Z141,Z141⟩,⟨Z1002,(R Z5380 u124 124),Z1002,Z1002⟩,⟨Z2042,Z5968,Z2042,Z2042⟩,⟨Z2888,Z6654,Z2888,Z2888⟩⟩,⟨⟨Z453,Z4944,Z453,Z453⟩,⟨(R u57 Z1253 57),(R Z5490 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z6114,Z2247,Z2247⟩,⟨(R Z3260 u128 128),Z6898,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z587,Z5088,Z587,Z587⟩,⟨(R u32 Z1560 32),(R Z5672 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2439,Z6292,Z2439,Z2439⟩,⟨Z3522,Z7373,Z3522,Z3522⟩⟩,⟨⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨Z1827,(R Z5798 u117 117),Z1827,Z1827⟩,⟨Z2668,Z6446,Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5410 u124 124),Z1038,Z1038⟩,⟨(R u57 Z2095 57),Z6004,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),Z6694,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z483,(R Z4975 u117 117),Z483,Z483⟩,⟨(R (R Z1337 u92 92) u94 94),Z5507,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,Z6154,Z2269,Z2269⟩,⟨Z3352,(R Z6945 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z626 79),(R Z5130 u100 100),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1666 1),(R (R Z5695 u100 100) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,(R Z6328 u80 80),Z2485,Z2485⟩,⟨Z3645,(R Z7484 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z904,(R Z5275 u124 124),Z904,Z904⟩,⟨Z1873,Z5822,Z1873,Z1873⟩,⟨Z2685,Z6500,Z2685,Z2685⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4547 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5310 u124 124),Z958,Z958⟩,⟨Z1937,(R Z5847 u117 117),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6586,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4882,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1114,(R (R Z5448 u100 100) u114 114),Z1114,Z1114⟩,⟨Z2185,(R Z6044 u80 80),Z2185,Z2185⟩,⟨(R u57 Z3021 57),(R Z6789 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z5043 u114 114) u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5565,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2347,Z6208,Z2347,Z2347⟩,⟨Z3424,(R Z7079 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5158,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1756,(R (R Z5748 u117 117) u124 124),Z1756,Z1756⟩,⟨Z2623,Z6372,Z2623,Z2623⟩,⟨Z3718,Z7771,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R Z5358 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),(R Z5866 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6622,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4915 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u28 Z556 28),Z5072,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,(R Z5586 u124 124),Z1487,Z1487⟩,⟨Z2409,Z6248,Z2409,Z2409⟩,⟨Z3471,Z7213,Z3471,Z3471⟩⟩,⟨⟨Z811,(R Z5182 u114 114),Z811,Z811⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5776 u114 114),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2655,Z6416,Z2655,Z2655⟩,⟨Z3763,Z7812,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,(R Z4795 u117 117),Z161,Z161⟩,⟨Z1009,(R Z5391 u114 114),Z1009,Z1009⟩,⟨Z2054,Z5976,Z2054,Z2054⟩,⟨Z2923,Z6666,Z2923,Z2923⟩⟩,⟨⟨Z461,(R Z4950 u124 124),Z461,Z461⟩,⟨(R u121 Z1271 121),(R (R Z5495 u114 114) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,Z6124,Z2251,Z2251⟩,⟨Z3318,(R Z6917 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z596 u92 92),(R Z5098 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u79 Z1591 79),(R (R Z5676 u100 100) u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2454,(R Z6300 u80 80),Z2454,Z2454⟩,⟨Z3564,(R Z7410 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z875,Z5227,Z875,Z875⟩,⟨Z1831,(R (R Z5803 u114 114) u117 117),Z1831,Z1831⟩,⟨Z2672,Z6462,Z2672,Z2672⟩,Z3837⟩⟩,⟨⟨⟨Z247,(R (R Z4847 u100 100) u124 124),Z247,Z247⟩,⟨Z1049,(R Z5414 u117 117),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6012,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z6704,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z487,(R (R Z5000 u100 100) u124 124),Z487,Z487⟩,⟨(R u28 Z1346 28),(R (R Z5528 u100 100) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6166,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3359,Z7005,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5134 u100 100) u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1694 65),(R (R Z5700 u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6336 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3653,Z7510,Z3653,Z3653⟩⟩,⟨⟨(R Z914 u114 114),(R Z5281 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1885,(R (R Z5826 u114 114) u124 124),Z1885,Z1885⟩,⟨(R (R Z2715 u100 100) u114 114),Z6508,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32088 ok32088)
