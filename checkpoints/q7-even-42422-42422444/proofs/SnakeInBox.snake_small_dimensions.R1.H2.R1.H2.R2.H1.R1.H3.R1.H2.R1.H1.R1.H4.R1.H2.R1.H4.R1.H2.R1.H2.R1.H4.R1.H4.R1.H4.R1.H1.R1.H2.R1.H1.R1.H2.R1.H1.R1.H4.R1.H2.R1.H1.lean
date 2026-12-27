import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s40446 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 1130534362313244752) (lf 90117)) (node (lf 10847144904496058220550) (lf 1035953265466703883) (lf 1071984262045827108) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 918828888023990316) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 65428391780391) (lf 8855392030659290234956) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 221195) (lf 3506533) (lf 6494001586253917896712) (lf 221195)) (node (lf 26941055131661) (lf 8264979100320919928860) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 954862082686779444) (lf 16040714439) (lf 16040714439)) (node (lf 1117024664621465768) (lf 8486529212276024311894) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14027071633) (lf 1116978478823964700) (lf 720652908609404940) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 7527046293573482151976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631447) (lf 864793387868880954) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191877809) (lf 137997836386312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 837755303000948874) (lf 1053944574500093959) (lf 7674566193072293806102) (lf 837755303000948874)) (node (lf 15235326147) (lf 954855488435683368) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 1080969471202115648) (lf 53332690001951) (lf 53332690001951)) (node (lf 210015244632158) (lf 137999446999072) (lf 210015244632158) (lf 210015244632158)))) (node (node (node (lf 1597573) (lf 3473729) (lf 7453115184498247565320) (lf 1597573)) (node (lf 26940786663433) (lf 126453166358630) (lf 8781695110963702595632) (lf 26940786663433)) (node (lf 129206375243971) (lf 8634040091381441675308) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941383) (lf 1008918475173527628) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 3309935) (lf 7674728314962298044424) (lf 112710479093893)) (node (lf 3288719403) (lf 1116978477548503068) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 8855355988668131672116) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444022773874507946) (lf 1053967664244621402) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3557007381) (lf 1008898684568207400) (lf 675621310382129172) (lf 3557007381)) (node (lf 3557072917) (lf 810740297943646248) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 102263037837370) (lf 5973401685) (lf 5973401685)) (node (lf 2023669) (lf 1130488178260787212) (lf 2023669) (lf 2023669))) (node (node (lf 87971467575444) (lf 126450682888203) (lf 8191291199919214952470) (lf 87971467575444)) (node (lf 125907840311491) (lf 9150593959243499175976) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 9150639008433912496192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 138002265882660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 8781316786604770230280) (lf 1409392645)) (node (lf 128104984289447) (lf 756690505345335324) (lf 8560262142076933308496) (lf 128104984289447)) (node (lf 114912724082885) (lf 8855464070661142249516) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243881) (lf 1080980466318393428) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647199) (lf 3424633) (lf 8560262102494514708488) (lf 647199)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8634040095779488186420) (lf 14430134467) (lf 14430134467)) (node (lf 69826572574799) (lf 9150612004428334268512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 6125039689778361270292) (lf 1237015)) (node (lf 991285) (lf 7822284270745919422504) (lf 991285) (lf 991285)) (node (lf 8120901705) (lf 1026926274868215872) (lf 8120901705) (lf 8120901705)) (node (lf 2007269) (lf 1130494775867523092) (lf 2007269) (lf 2007269))) (node (node (lf 53330676293661) (lf 1035944469373550603) (lf 891800691847495712) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1116985075021316136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 116556688949320) (lf 7181475939) (lf 7181475939)) (node (lf 3227927) (lf 1130512369530224682) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3473751) (lf 720650709586149384) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 9150359765465805717532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 8633913994989921583156) (lf 6376005711) (lf 6376005711)) (node (lf 108807751456828358694338600) (lf 9150639019429028773972) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 8559955859918876213260) (lf 3288473613)) (node (lf 106114751783081) (lf 1008892086894460956) (lf 106114751783081) (lf 106114751783081)) (node (lf 48934106488855) (lf 1008905281033994292) (lf 48934106488855) (lf 48934106488855)) (node (lf 8855513644349823500462) (lf 9150666049822886068324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 172041) (lf 963869285364187188) (lf 7969786154746709934100) (lf 172041)) (node (lf 1581243) (lf 1053934678895558696) (lf 1581243) (lf 1581243)) (node (lf 794715) (lf 8486457142587358347328) (lf 794715) (lf 794715)) (node (lf 2039929) (lf 1130522263792844822) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 131950455947354) (lf 999892582073188388) (lf 12013854883)) (node (lf 48933703852103) (lf 864785691287486508) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603336999258325028) (lf 1117018059967332424) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162407) (lf 1103509465208782916) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286727) (lf 3326257) (lf 1130534362850115672) (lf 286727)) (node (lf 11745435815) (lf 1117018060974129252) (lf 7674728331454972461094) (lf 11745435815)) (node (lf 99135754527527676485861384) (lf 918828890439909420) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798886) (lf 1008918473160212556) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3424615) (lf 7674593206973476683784) (lf 1269899)) (node (lf 1351106279510458380) (lf 7822284264148849655836) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 1026919677798449204) (lf 62127843434569) (lf 62127843434569)) (node (lf 1630363545429098570) (lf 9150621006130030886998) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 774711497837576203) (lf 7305631306099873546252) (lf 1812127763)) (node (lf 3959857203) (lf 8264916056523206393896) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 1116994970222919738) (lf 135804653068439) (lf 135804653068439)) (node (lf 132506789224625) (lf 1130511267736879112) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 792716001010810902) (lf 1286173)) (node (lf 14161633475) (lf 9150548923247225389096) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451359) (lf 8486511185782886891584) (lf 69825364451359) (lf 69825364451359)) (node (lf 3219847) (lf 1130512368859136032) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3227973) (lf 5534689829625983565832) (lf 1597575)) (node (lf 57727112241161) (lf 1117021359777448042) (lf 7969930296323065118788) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 1026915279752085548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394278) (lf 9150611993433217990732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 3441009) (lf 7453376393276635529224) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8265060165114212745244) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670284) (lf 954862083089530932) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 15906726061) (lf 1053968763756265562) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 1035920282600914984) (lf 7969669061156398088212) (lf 99516339626131)) (node (lf 1466535) (lf 8633886966795087544360) (lf 1466535) (lf 1466535)) (node (lf 66526426882121) (lf 8855473085556978401338) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056439) (lf 1130496974353940492) (lf 2056439) (lf 2056439))) (node (node (lf 2214846491) (lf 136348770959432) (lf 6125039693076896153626) (lf 2214846491)) (node (lf 125907840311429) (lf 8855464068462118993960) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738332016672) (lf 954875276826345544) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195149) (lf 1130496976098770982) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 7231799291609604079624) (lf 4630814725)) (node (lf 127555161366694) (lf 8633832917002489233436) (lf 8781650096957661364312) (lf 127555161366694)) (node (lf 130306155323589) (lf 8855473077860397006892) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642341) (lf 8486511196778003169364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 3219847) (lf 5682263784414951669772) (lf 1187975)) (node (lf 62125695672337) (lf 1008892084881145884) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385299) (lf 1008905279020679220) (lf 5973385299) (lf 5973385299)) (node (lf 69826438324303) (lf 1035951068054077536) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117657878806662) (lf 1116987274648551468) (lf 7453205263087864905748) (lf 117657878806662)) (node (lf 991273) (lf 8412580081105698816040) (lf 991273) (lf 991273)) (node (lf 136904298930389) (lf 1116998268757803072) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523817079) (lf 1130517865612050452) (lf 8523817079) (lf 8523817079))) (node (node (lf 123705863938193) (lf 117656804606038) (lf 8191102054232423186464) (lf 123705863938193)) (node (lf 127007486173379) (lf 7896017206044386557996) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789635) (lf 1117010363385823304) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 1130531061228175402) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3473755) (lf 7969714090555602108424) (lf 1122313)) (node (lf 102815948431523) (lf 7822230220953321111580) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 7527136372163099492404) (lf 7449731147) (lf 7449731147)) (node (lf 128108608659625) (lf 1117009264277127252) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957257) (lf 85770967253020) (lf 6493929530858903093260) (lf 5435957257)) (node (lf 97318390276241) (lf 8855473069064303984668) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 9150611980239078457396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 1053968765098475622) (lf 1974385) (lf 1974385))) (node (node (lf 729121) (lf 1008905281906409524) (lf 8191237155624174780436) (lf 729121)) (node (lf 1581121) (lf 918826689000734760) (lf 1581121) (lf 1581121)) (node (lf 794709) (lf 954868682575216704) (lf 794709) (lf 794709)) (node (lf 136905708437736) (lf 137999044345882) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1017911383730471075) (lf 136348770959450) (lf 999895880608120868) (lf 1017911383730471075)) (node (lf 48933166964745) (lf 8265006130714777223212) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229124) (lf 126452293746760) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 1130517868967493702) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 5460866824533992112136) (lf 286739)) (node (lf 15503581351) (lf 1053968763756265483) (lf 8781442906086034505770) (lf 15503581351)) (node (lf 58829979639883) (lf 8412670155297269645356) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608643239) (lf 1080976068271882316) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 3342697) (lf 7305676339897124077576) (lf 42334217805837)) (node (lf 130304007577771) (lf 8412580074508629049372) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192777) (lf 1116991671688036404) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411962059) (lf 1080981566769725526) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013707411) (lf 837761898996252712) (lf 999876089398722572) (lf 12013707411)) (node (lf 12148170899) (lf 8855211866882985787432) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8633995063081749282874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 1130522262853320712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1946378253) (lf 117656804573256) (lf 7305793441184017317910) (lf 1946378253)) (node (lf 55530236715075) (lf 1053934678895706152) (lf 55530236715075) (lf 55530236715075)) (node (lf 123160269340878) (lf 1008911878103760960) (lf 123160269340878) (lf 123160269340878)) (node (lf 3318163) (lf 1130525562998865952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3260743) (lf 6272559592575707807752) (lf 1335443)) (node (lf 2751766537) (lf 131950724497520) (lf 8560226107782356140102) (lf 2751766537)) (node (lf 1679437) (lf 1116987273641672748) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 8634040113371674230868) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3359091) (lf 8560181037701221892104) (lf 253969)) (node (lf 1450159) (lf 8855355975473992138780) (lf 1450159) (lf 1450159)) (node (lf 1080987069898653840) (lf 8634031088580233429044) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 15906676941) (lf 1080992560946430042) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 1080956278874701864) (lf 6272586620770541846548) (lf 117108525670533)) (node (lf 2023591) (lf 7822257249148155150376) (lf 2023591) (lf 2023591)) (node (lf 66526963769429) (lf 1053944575842664506) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 1130517865075179532) (lf 2056419) (lf 2056419))) (node (node (lf 6375596059) (lf 112159514902604) (lf 7453205266386399789082) (lf 6375596059)) (node (lf 1026932878448541828) (lf 8855473075661373751336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 1080976068271767624) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211535) (lf 1130514568285077542) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 7969669054559328321544) (lf 10000375941)) (node (lf 127555161366664) (lf 6641602571436743295004) (lf 127555161366664) (lf 127555161366664)) (node (lf 1062963875027697860) (lf 9150638997438796218412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500738601) (lf 1008922873220038740) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 3408255) (lf 6272559594774731063308) (lf 1695883)) (node (lf 91882494649641645491191848) (lf 1080949679992815644) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 117112149942421) (lf 1080962874132348980) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090831) (lf 9150666047623862812768) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214780937) (lf 94567329153068) (lf 747678904554389524) (lf 2214780937)) (node (lf 172627285393450) (lf 9150449844055423057960) (lf 172627285393450) (lf 172627285393450)) (node (lf 136354006221012) (lf 918839883140268096) (lf 136354006221012) (lf 136354006221012)) (node (lf 8523800663) (lf 1130488178931875862) (lf 8523800663) (lf 8523800663))) (node (node (lf 123156108116112) (lf 1117010364392734806) (lf 8781587015776552484896) (lf 123156108116112)) (node (lf 1035941177349128326) (lf 8486313016404165951532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 131948912263240) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 1130517867491098672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 756683911430455428) (lf 3318163) (lf 765686706262540296) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 8412526031313100505116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 8265006135112823734324) (lf 14027448523) (lf 14027448523)) (node (lf 136905372803301) (lf 1053959967663145046) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731940489) (lf 954848892238331932) (lf 8191029985643268849676) (lf 9731940489)) (node (lf 132503030833297) (lf 9150638988642703196188) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 9150620987438333214772) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 1117021358905032810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859676187) (lf 1053941277911760948) (lf 7674755343157132083220) (lf 50029859676187)) (node (lf 12953452704) (lf 9150503887250951602216) (lf 12953452704) (lf 12953452704)) (node (lf 696349) (lf 8634040102376557953088) (lf 696349) (lf 696349)) (node (lf 2056427) (lf 1130511268944838682) (lf 2056427) (lf 2056427))) (node (node (lf 55528894308389) (lf 1035951066443415563) (lf 936857579513495588) (lf 55528894308389)) (node (lf 44535120437257) (lf 864785694911365164) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008067021611204) (lf 1117024657037197384) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244331) (lf 1130534361642156102) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 630578717038575624) (lf 1106053)) (node (lf 2751782949) (lf 1117019160485757030) (lf 7969930285327948841008) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 954857687458938924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805324288199) (lf 8486511192379956658252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 3457387) (lf 7453277314084833198088) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 963856087936204828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 918833286070501428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224444023324234498250) (lf 1053965465221333082) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161207443) (lf 954855489039663144) (lf 8560226075896518934540) (lf 14161207443)) (node (lf 12550824099) (lf 810740296735686696) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 963872580879171642) (lf 1777753) (lf 1777753)) (node (lf 811091) (lf 1130534357481406472) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 123151745351691) (lf 7674737329858134196246) (lf 88521223397517)) (node (lf 55531042086981) (lf 8412724196293774934056) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967029966) (lf 8855473088855513284672) (lf 14967029966) (lf 14967029966)) (node (lf 3482023) (lf 138000118136868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3457353) (lf 7674512142180183867400) (lf 1089541)) (node (lf 7046832169) (lf 6641584557038233780252) (lf 8781623065464292442182) (lf 7046832169)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 1008922871206723668) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 3539315) (lf 8191291192222633558024) (lf 385035)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 963869282344288308) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 131949851967578) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 94564040146951) (lf 7674539170375017906196) (lf 954848892909928580)) (node (lf 532533) (lf 9150422822457658785832) (lf 532533) (lf 532533)) (node (lf 8120901717) (lf 954868679756546112) (lf 8120901717) (lf 8120901717)) (node (lf 1859763) (lf 1130488178797658132) (lf 1859763) (lf 1859763))) (node (node (lf 6509830175) (lf 1117004866834595916) (lf 8191246166121964421146) (lf 6509830175)) (node (lf 1630279) (lf 9150638995239772962856) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1008922871206674504) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326223) (lf 1130531060959739942) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3490133) (lf 6272586614173472079880) (lf 73735)) (node (lf 58827831894059) (lf 8264916049926136627228) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027648652) (lf 1116987274044571692) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129453998121) (lf 8855473099850629562452) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927837190414745734) (lf 3539327) (lf 7453151215494289850380) (lf 927837190414745734)) (node (lf 91882494649641645356941328) (lf 8486511165991677591580) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1098995421161226388) (lf 8486511179185817124916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 131407411994831) (lf 8855473108646722584676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5972877321) (lf 98965375221812) (lf 999880487445233684) (lf 5972877321)) (node (lf 12550824107) (lf 92365017120808) (lf 12550824107) (lf 12550824107)) (node (lf 6376087579) (lf 7896161332227578953792) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 1130500273559961622) (lf 2040055) (lf 2040055))) (node (node (lf 2617548835) (lf 126450683035659) (lf 999890383049900068) (lf 2617548835)) (node (lf 44535120453701) (lf 837764094731173932) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1117015860944044104) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1130534360165761072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92368641532038) (lf 3375461) (lf 936823494652755976) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 9150395794262824747036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 8855301945472603127860) (lf 13893198023) (lf 13893198023)) (node (lf 1117024664621465828) (lf 8412724221582542372950) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10805715081) (lf 1035913685531148316) (lf 7231817308207136849932) (lf 10805715081)) (node (lf 132504104607889) (lf 6641602578033813061672) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415303) (lf 1053941277307781172) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792259289136) (lf 1130485978969063432) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 85231410240267290920763402) (lf 1116991672963498036) (lf 8560262109091584475156) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8412670153098246389800) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 1008911876090445888) (lf 53332690034775) (lf 53332690034775)) (node (lf 16779215084) (lf 1130525562596212762) (lf 16779215084) (lf 16779215084))) (node (node (lf 88255274378863047984037892) (lf 1117015861950873696) (lf 972891874627551268) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 1035922479140896812) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 8265096220299510841420) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 1130531063375659082) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 1130525566756962392) (lf 155653)) (node (lf 10847144907794660253702) (lf 1035953267949748324) (lf 8781415882289246978086) (lf 10847144907794660253702)) (node (lf 99135754491495030974873608) (lf 8265060173910305767468) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 61029808136231) (lf 9150539935839179931724) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3539301) (lf 7231871349203642138632) (lf 352267)) (node (lf 24741897609229) (lf 8633913981795782049820) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 963869282075738164) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621449384) (lf 8855464093750886432854) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14027202705) (lf 85771236130844) (lf 6125039685380314759180) (lf 14027202705)) (node (lf 8855301943827497287824) (lf 7822194198753371848744) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 118211661586583) (lf 7896071256936496496698) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 1130494775062216712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85772310036618) (lf 1053944574500093963) (lf 7969714098252183502870) (lf 85772310036618)) (node (lf 13624729795) (lf 963862685274521640) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701855) (lf 1116998268757950528) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 1130494776672829472) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138823) (lf 3522881) (lf 7674476113383164837896) (lf 1138823)) (node (lf 57727649128487) (lf 1080992560946429959) (lf 7674737355146901635140) (lf 57727649128487)) (node (lf 129206509461699) (lf 9150548925446248644652) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407143297191) (lf 8486529206778466173004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 3342703) (lf 7969876220142187741192) (lf 112711552835717)) (node (lf 3288719399) (lf 7822338307344378200092) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 9150503893848021368884) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177963) (lf 1080989262411497562) (lf 16175177963) (lf 16175177963))) (node (node (lf 5704491029) (lf 1008898684836642856) (lf 7231799298206673846292) (lf 5704491029)) (node (lf 1387137825643986964) (lf 8264952085320225423400) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 9150593969139103825978) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056437) (lf 1130491476795719692) (lf 2056437) (lf 2056437))) (node (node (lf 87971467575436) (lf 126453166161992) (lf 8191327228716233981974) (lf 87971467575436)) (node (lf 125908377182403) (lf 1008898683964227624) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 9150666030031676768320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 138002668584996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 5682272789415183171592) (lf 2483134469)) (node (lf 128104447402121) (lf 8264898035527627112476) (lf 8781623070961850581072) (lf 128104447402121)) (node (lf 114912724082829) (lf 9150611975841031946284) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755017) (lf 1117009263874228308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 3449251) (lf 8781650052977196253192) (lf 647215)) (node (lf 35737416605737) (lf 954848891365916700) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8855401024664405458996) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 1026943868799320160) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838725143) (lf 1035922481624170540) (lf 6272613642368306118676) (lf 5838725143)) (node (lf 532521) (lf 7896071247040891846696) (lf 532521) (lf 532521)) (node (lf 123709622509781) (lf 1035933474257174592) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007253) (lf 1130496974890811412) (lf 2007253) (lf 2007253))) (node (node (lf 6510092321) (lf 1117009264881107028) (lf 936836688792289312) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 117653784674376) (lf 7181492323) (lf 7181492323)) (node (lf 3277079) (lf 1130514568553513002) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3490135) (lf 7231844327605877866504) (lf 1237127)) (node (lf 96218878664867) (lf 7084360458003596869660) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 9150422829054728552500) (lf 7449747535) (lf 7449747535)) (node (lf 108807751488355205487591464) (lf 1053958869493825620) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957261) (lf 810733703893778460) (lf 8781316788803793485836) (lf 5435957261)) (node (lf 132503030849705) (lf 9150611967044938924060) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470535) (lf 8486529193584326639668) (lf 52232641470535) (lf 52232641470535)) (node (lf 1080995317913600174) (lf 1117018060370149476) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 729109) (lf 98965106933812) (lf 7305793440084505690132) (lf 729109)) (node (lf 1581231) (lf 1080956277062434856) (lf 1581231) (lf 1581231)) (node (lf 745557) (lf 8634031095177303195712) (lf 745557) (lf 745557)) (node (lf 8121032793) (lf 1130525562327777302) (lf 8121032793) (lf 8121032793))) (node (node (lf 15235080355) (lf 131950724382810) (lf 1071950177184858148) (lf 15235080355)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727093284) (lf 1053968763756265544) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211559) (lf 1130531062973005892) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 1130531064717836382) (lf 155659)) (node (lf 15503532199) (lf 1117018061242564708) (lf 7674737338654227218470) (lf 15503532199)) (node (lf 1663051) (lf 7896161321232462676012) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 1026932871938129996) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1400971) (lf 3457383) (lf 8191102041038283653128) (lf 1400971)) (node (lf 1351104630041640972) (lf 7896071240443822080028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 1035926877187407924) (lf 53331750395977) (lf 53331750395977)) (node (lf 1630363545429098538) (lf 1035945570495938646) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 82814444134824463330082835) (lf 774711504212951080) (lf 7453205258689818394636) (lf 82814444134824463330082835)) (node (lf 1482931) (lf 8412490009113151242280) (lf 1482931) (lf 1482931)) (node (lf 135804116066455) (lf 918836584605384762) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 1130512367248523272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18143888236565) (lf 1116998270033264704) (lf 8191102048734865047574) (lf 18143888236565)) (node (lf 15235375299) (lf 1008898681950912552) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418639) (lf 8634085138372831739968) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3162439) (lf 5682263782215928414216) (lf 1204363)) (node (lf 3288670245) (lf 128652189614186) (lf 8560226106682844512324) (lf 3288670245)) (node (lf 1053955576194228362) (lf 1035922479141044268) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8781695141208057757862) (lf 9150666036628746534988) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7674737322161552801800) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8412634117704157593628) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 8265096207105371308084) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175177957) (lf 1080990361923141722) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 1053934680841994280) (lf 8781325800401094754324) (lf 117108525670547)) (node (lf 1466519) (lf 8855247895680004816936) (lf 1466519) (lf 1466519)) (node (lf 5973401673) (lf 9150620990736868098106) (lf 5973401673) (lf 5973401673)) (node (lf 2023651) (lf 1130500272888872972) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 9060728904) (lf 6272613645666841002010) (lf 2214846487)) (node (lf 125908377182341) (lf 9150611973642008690728) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179345) (lf 112156226453576) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 1130500274633703462) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 7305586267904576503816) (lf 9463472261)) (node (lf 1044931881915957384) (lf 8855193845887406506012) (lf 8781695132953935151192) (lf 1044931881915957384)) (node (lf 114912724033677) (lf 9150620983040286703660) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227529) (lf 8634085149367948017748) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433745) (lf 3416479) (lf 5903624713299868942348) (lf 1433745)) (node (lf 62126769446953) (lf 1026906483659063324) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544182333624451366932) (lf 1026919677798596660) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 110620845065368920025317422) (lf 8855491120846208843872) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675913) (lf 1116987274916986924) (lf 7969714097152671875092) (lf 1543675913)) (node (lf 1405189058732654632) (lf 8486367057400671240232) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1117015867454570708) (lf 105561572573248) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8121147495) (lf 1103500665894404116) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454621) (lf 1008923973335646294) (lf 7305793446681575456800) (lf 123708011454621)) (node (lf 127008023044291) (lf 810742496966901804) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 117656200593480) (lf 15369789603) (lf 15369789603)) (node (lf 3244315) (lf 1130534359763107882) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 8191075019440519381000) (lf 40134926016521)) (node (lf 129204227498147) (lf 7896017197248293535772) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 7822284277342989189172) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803303) (lf 1008923970718351446) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 85771235688476) (lf 7231799293808627335180) (lf 3288604689)) (node (lf 132503030833321) (lf 9150620974244193681436) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 1026919679543509044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913489) (lf 9150666050922397696102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 729097) (lf 1026919680415924276) (lf 8560172037099036901396) (lf 729097)) (node (lf 4362477601) (lf 8265060171711282511912) (lf 4362477601) (lf 4362477601)) (node (lf 794701) (lf 963875879414054976) (lf 794701) (lf 794701)) (node (lf 136905708437720) (lf 1130494776270176282) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 55528894275619) (lf 9060728922) (lf 1044931877552914468) (lf 55528894275619)) (node (lf 57729259986953) (lf 8412580083304722071596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008067021611234) (lf 1080992560946430024) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326247) (lf 1130522267014070342) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 5534653800828964536328) (lf 548883)) (node (lf 8486285992611741450374) (lf 1053968765970890854) (lf 8781541985277836836906) (lf 8486285992611741450374)) (node (lf 58829979607107) (lf 8634031084182186917932) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805726957799) (lf 1117004865827717196) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 7453250292487068925960) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 98964502806580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411962027) (lf 1117010363788755030) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161191059) (lf 864783496760524840) (lf 8781415867995595816972) (lf 14161191059)) (node (lf 1532083) (lf 9150359772062875484200) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 918836587021303866) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085497268139327664) (lf 1130525561388253192) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143888187405) (lf 9060433992) (lf 7453367393773962166294) (lf 18143888187405)) (node (lf 46734412161093) (lf 1080956277062582312) (lf 46734412161093) (lf 46734412161093)) (node (lf 15034212566) (lf 8486529200181396406336) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 1130531060557086752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7231790284410349322248) (lf 1597587)) (node (lf 7046766629) (lf 136348502573176) (lf 8781587036667273412678) (lf 7046766629)) (node (lf 44535388921925) (lf 94566456442924) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 8855401042256591503444) (lf 1908841) (lf 1908841))) (node (node (lf 385041) (lf 3391859) (lf 7674755336560062316552) (lf 385041)) (node (lf 16040468655) (lf 9150503880653881835548) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8855392017465150701620) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1117021358502264922) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 1116985075625295912) (lf 7231817312605183361044) (lf 117110136348821)) (node (lf 2023575) (lf 837761895707918376) (lf 2023575) (lf 2023575)) (node (lf 6510288981) (lf 1080966173606936634) (lf 6510288981) (lf 6510288981)) (node (lf 2056403) (lf 1130525561656688652) (lf 2056403) (lf 2056403))) (node (node (lf 6375596055) (lf 1008918476045942860) (lf 7969714100451206758426) (lf 6375596055)) (node (lf 1026937276495052932) (lf 9150620980841263448104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958062288) (lf 1117004865827602504) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244303) (lf 1130517866820010022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 8191029983444245594120) (lf 13221601413)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 1053936879261270060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 57731139051561) (lf 9150611997831264501844) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433735) (lf 3441023) (lf 6493920523659648335884) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 1116978477548650524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1116991671688183860) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090799) (lf 1080987064327864416) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 270359) (lf 864790093561856052) (lf 765693303332306964) (lf 270359)) (node (lf 172627285393434) (lf 864783495888109608) (lf 172627285393434) (lf 172627285393434)) (node (lf 136354476007638) (lf 8265060184905422045248) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986798679) (lf 1130491477466808342) (lf 7986798679) (lf 7986798679))) (node (node (lf 123158188531868) (lf 1117010364661170262) (lf 8560262115688654241824) (lf 123158188531868)) (node (lf 1035945575395639430) (lf 8633886968994110799916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772442819) (lf 136347495645256) (lf 15772442819) (lf 15772442819)) (node (lf 3211553) (lf 1130522265537675312) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79174032212100) (lf 3342687) (lf 792708304429416456) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 8486313007608072929308) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027448519) (lf 8412580087702768582708) (lf 14027448519) (lf 14027448519)) (node (lf 132506789388457) (lf 1080981565830021206) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715085) (lf 85771235835932) (lf 693631310845132812) (lf 10805715085)) (node (lf 106114751733905) (lf 1053928083168247836) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441748119) (lf 1035926878798266420) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792662138960) (lf 1117024657439916144) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 50029725442067) (lf 1053941278180196404) (lf 7969930269934786052116) (lf 50029725442067)) (node (lf 1597507) (lf 7896161319033439420456) (lf 1597507) (lf 1597507)) (node (lf 630813) (lf 8855401031261475225664) (lf 630813) (lf 630813)) (node (lf 2056379) (lf 1130512368456482842) (lf 2056379) (lf 2056379))) (node (node (lf 55528894341157) (lf 1035951068926492768) (lf 1044943972181000228) (lf 55528894341157)) (node (lf 57730333745221) (lf 954857684640268332) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 131949851967560) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 6272523563778688778248) (lf 1138821)) (node (lf 22542605918217) (lf 1117019159478976523) (lf 8781587024572645507120) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 963864884297777196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608413863) (lf 8634085144969901506636) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 3162479) (lf 8191147077034557440008) (lf 112710479126669)) (node (lf 129753983303820) (lf 85767947354140) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573325) (lf 8265060178308352278580) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224444023324234498218) (lf 1080987063388209242) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12013756563) (lf 954855489308098600) (lf 8781587004781436207116) (lf 12013756563)) (node (lf 12550824083) (lf 7527082322370501181480) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1008908577555562554) (lf 53332287348821) (lf 53332287348821)) (node (lf 811059) (lf 1103463281961631756) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 123154631229512) (lf 7969885235038023893014) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 8486511172588747358248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 9150620994035402981440) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 138000520839204) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3490121) (lf 7969660047360073564168) (lf 872488965)) (node (lf 57727649128457) (lf 7084306414808068325404) (lf 8781650087062056714310) (lf 57727649128457)) (node (lf 5167996941) (lf 1008900882987483180) (lf 5167996941) (lf 5167996941)) (node (lf 57731273498665) (lf 1026937269984641108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253959) (lf 3252619) (lf 8560226073697495678984) (lf 253959)) (node (lf 1433767) (lf 8412670146501176623132) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929895) (lf 136347898544218) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954862087519248530) (lf 94567060422700) (lf 7969687075554907602964) (lf 954862087519248530)) (node (lf 8120705077) (lf 837761898123837480) (lf 8120705077) (lf 8120705077)) (node (lf 66526963769417) (lf 963875879145504832) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 1130491477332590612) (lf 1728691) (lf 1728691))) (node (node (lf 2214830097) (lf 1117004867103031372) (lf 8781587012478017601562) (lf 2214830097)) (node (lf 56630151028807) (lf 1053934680238014504) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709555343520) (lf 1053958868151468104) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522835) (lf 1130534359494672422) (lf 3522835) (lf 3522835)))) (node (node (node (lf 188423) (lf 3359063) (lf 7305604282303086018568) (lf 188423)) (node (lf 58827831861283) (lf 8412490002516081475612) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 7822257255745224917044) (lf 1695823) (lf 1695823)) (node (lf 66527500509225) (lf 9150621005030519259220) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 9060286475) (lf 7674512144379207122956) (lf 1187857)) (node (lf 97318524526761) (lf 8634085118581622439964) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070629994644) (lf 8634085131775761973300) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 131407411994799) (lf 9150621013826612281444) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 729111) (lf 918833289358835764) (lf 1071938082556903444) (lf 729111)) (node (lf 12550824091) (lf 1008898681950765096) (lf 12550824091) (lf 12550824091)) (node (lf 6107521051) (lf 954868680159297600) (lf 6107521051) (lf 6107521051)) (node (lf 16577781975) (lf 1130512368188047382) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885984291) (lf 126453166162010) (lf 1044926379994693668) (lf 2885984291)) (node (lf 48933166964805) (lf 8486340038001930223660) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139018789) (lf 123153758814280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 1130512371275055172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92368641532036) (lf 3391845) (lf 999873890375467016) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 810733703289798684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 9150449850652492824628) (lf 14966972619) (lf 14966972619)) (node (lf 9150666052579048063144) (lf 8486511197877514797142) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11879456905) (lf 1053928084040663068) (lf 7305604284502109274124) (lf 11879456905)) (node (lf 7084346957107568115856) (lf 6862963506918730334248) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311441649815) (lf 9150666023434607001652) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 1130488177992351752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85232590831888008332066826) (lf 98965107228724) (lf 8781623037976501747732) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8486457129393218813992) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 1026926274868363328) (lf 69825498701915) (lf 69825498701915)) (node (lf 1720444884563640414) (lf 1130531060154433562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1368103) (lf 1117015862219309152) (lf 1071971067906097188) (lf 1368103)) (node (lf 48933703852041) (lf 1116987273641525292) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365639) (lf 8412670172889455689804) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457325) (lf 1130534361910591562) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 1103509466550960216) (lf 286725)) (node (lf 10847144907794593103878) (lf 1053967666459263076) (lf 8560081975002093977638) (lf 10847144907794593103878)) (node (lf 99135754527523827993837576) (lf 8633995055385167888428) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 65427854647335) (lf 954875279644983372) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 3359079) (lf 7305658325498614562824) (lf 614411)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 98962086887476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 9150611998930776129622) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 774711497837576199) (lf 6272613637970259607564) (lf 1204243)) (node (lf 8855301943827363070096) (lf 7895981175048344272936) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804653068487) (lf 9150449853951027707962) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856689) (lf 1130496974085505032) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102265051635850) (lf 1080966174479351866) (lf 8191075027137100775446) (lf 102265051635850)) (node (lf 14161600707) (lf 8265105207707556298792) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451415) (lf 105561572720704) (lf 69825364451415) (lf 69825364451415)) (node (lf 3187075) (lf 1130496975696117792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3547567) (lf 8190984947447971807240) (lf 1204359)) (node (lf 2751782921) (lf 1080992562758418538) (lf 7969885260326791331908) (lf 2751782921)) (node (lf 1053955576194228418) (lf 963864886713696300) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 135805189808295) (lf 8634103159368411021388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 3375473) (lf 8191237149027105013768) (lf 112711552966797)) (node (lf 7449485359) (lf 7896125283639350624284) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 918833288486420532) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906726117) (lf 1117018059967332442) (lf 15906726117) (lf 15906726117))) (node (node (lf 5704687637) (lf 1026913083346157608) (lf 7305586274501646270484) (lf 5704687637)) (node (lf 16376045746) (lf 8412526037910170271784) (lf 16376045746) (lf 16376045746)) (node (lf 66526963769431) (lf 8634103149472806371386) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 137998104821772) (lf 2007267) (lf 2007267))) (node (node (lf 86321998758028) (lf 128652189450312) (lf 8781650060673777647638) (lf 86321998758028)) (node (lf 125908377247941) (lf 8486529186987256873000) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510223393) (lf 1080969472141819968) (lf 6510223393) (lf 6510223393)) (node (lf 3326217) (lf 138003608223780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 5903633718300100444168) (lf 4630618117)) (node (lf 128104984289417) (lf 8412471988117571960860) (lf 8781695128555888640080) (lf 128104984289417)) (node (lf 130305886871749) (lf 1026915281496997932) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500754985) (lf 116556688998484) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 8781695088973470040072) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 8265105201110486532124) (lf 62125695672361) (lf 62125695672361)) (node (lf 963886882651390098) (lf 9150548929844295155764) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 69826438324327) (lf 8634112177562782056544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256777031044682629126) (lf 1053936880133685292) (lf 7231844334202947633172) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 864783493472190504) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 1053947873035092032) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007221) (lf 1130500273425743892) (lf 2007221) (lf 2007221))) (node (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 1044923081459793952) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 810742495758942252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 1008923970718318664) (lf 15504023779) (lf 15504023779)) (node (lf 3293463) (lf 1130517867088445482) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3359067) (lf 7305631303900850290696) (lf 1368199)) (node (lf 102816082665643) (lf 810733699665920028) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 837768495193604148) (lf 5302214727) (lf 5302214727)) (node (lf 132506789404901) (lf 9150666041026793046100) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731785) (lf 810733704162213916) (lf 675616912335618060) (lf 2214731785)) (node (lf 132504104607919) (lf 1026906485403975708) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470487) (lf 8634103146174271488052) (lf 52232641470487) (lf 52232641470487)) (node (lf 1080995317645164718) (lf 8855491124144743727206) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 270345) (lf 98965375369268) (lf 7453367392674450538516) (lf 270345)) (node (lf 1532079) (lf 1116985074618269736) (lf 1532079) (lf 1532079)) (node (lf 745549) (lf 8855392024062220468288) (lf 745549) (lf 745549)) (node (lf 1693419988264484952) (lf 1130534358420930582) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013887651) (lf 136347495645191) (lf 882802288551657508) (lf 12013887651)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474425541) (lf 1080990361923141704) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227943) (lf 1130534361507938372) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 1130534363252768862) (lf 286731)) (node (lf 11745419427) (lf 125353654730852) (lf 8781587019075087368230) (lf 11745419427)) (node (lf 50032947060803) (lf 954857685043019820) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777123) (lf 1035940071327088716) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 3506535) (lf 8560036922513145774088) (lf 1663115)) (node (lf 1351106279510409228) (lf 864776896402423836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 1053941275965325364) (lf 62127843418185) (lf 62127843418185)) (node (lf 1630363545428901930) (lf 9150639020528540401750) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10134659219) (lf 810740300963545128) (lf 7969714092754625363980) (lf 10134659219)) (node (lf 12550840499) (lf 8486276985408123666472) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 8265060181606887161914) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587504) (lf 1130514566271811592) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236557) (lf 112159514787912) (lf 6494019608349008805910) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1026913080728829992) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 8855446067257749012544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 1130517866417356832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3211591) (lf 5903624711100845686792) (lf 1335435)) (node (lf 26940786647049) (lf 1117024658043895920) (lf 8560262135479863541828) (lf 26940786647049)) (node (lf 1053954476615417994) (lf 1053936877918961708) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076843046387410583718) (lf 963886874530332756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7969885227341442498568) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 8486421093999130017820) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360118928) (lf 8412670159695316156468) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175177933) (lf 1117019159478976602) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 1053934681110429736) (lf 693635708891643924) (lf 117110136283283)) (node (lf 12013854871) (lf 9150395800859894513704) (lf 12013854871) (lf 12013854871)) (node (lf 8120901719) (lf 1035930177333149754) (lf 8120901719) (lf 8120901719)) (node (lf 2023635) (lf 1130512367516958732) (lf 2023635) (lf 2023635))) (node (node (lf 6375612447) (lf 9329164360) (lf 7231844337501482516506) (lf 6375612447)) (node (lf 1026937276964839618) (lf 1026913082473742376) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179297) (lf 1008918473160097864) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293453) (lf 1130511269750145062) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 7453160220494521352200) (lf 10000343173)) (node (lf 127554691580040) (lf 9150341751067296202780) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323533) (lf 1035922480751755308) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227497) (lf 8855446078252865290324) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695889) (lf 3359103) (lf 666609713080860684) (lf 1695889)) (node (lf 62126769446929) (lf 1035913683048022044) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 1035926877187555380) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332299202606) (lf 9150639026026098540640) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 188437) (lf 94566456066055) (lf 8191075026037589147668) (lf 188437)) (node (lf 1531963) (lf 8633941009990616088616) (lf 1531963) (lf 1531963)) (node (lf 123159866687700) (lf 7822338327135587500096) (lf 123159866687700) (lf 123159866687700)) (node (lf 8121147479) (lf 1130522263658627092) (lf 8121147479) (lf 8121147479))) (node (node (lf 123708011454609) (lf 1026938372113596502) (lf 7674728328156437577760) (lf 123708011454609)) (node (lf 127008023109831) (lf 8264952087519248678956) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 123151745499208) (lf 15772475619) (lf 15772475619)) (node (lf 3277083) (lf 1130512369932877872) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899282953) (lf 3162463) (lf 8560009900915381501960) (lf 4899282953)) (node (lf 129205167038635) (lf 810733700873879580) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 7896071253637961613364) (lf 7449731143) (lf 7449731143)) (node (lf 132506789404841) (lf 1026938369496268886) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088337) (lf 918820095219302428) (lf 7453160222693544607756) (lf 5436088337)) (node (lf 106114751766673) (lf 1035913684658733084) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215052822) (lf 8634112153373526245428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913457) (lf 1117019159881777254) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 7674737328758622568468) (lf 1269787)) (node (lf 175926222913568) (lf 8412634124301227360296) (lf 175926222913568) (lf 175926222913568)) (node (lf 794653) (lf 8265105220901695832128) (lf 794653) (lf 794653)) (node (lf 1121531563521933528) (lf 1130496975293464602) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 29140078370853) (lf 1026943869403299936) (lf 1071953475719790628) (lf 29140078370853)) (node (lf 48933703852101) (lf 8486367059599694495788) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099005867797004484) (lf 1117021358502264904) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162411) (lf 1130525565549002822) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 5682227753418909384712) (lf 548899)) (node (lf 1384489) (lf 1080990361923141643) (lf 8781587021274110623786) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 8855392013067104190508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 112158642487372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 8191120055436793167880) (lf 81000833945388945089052676)) (node (lf 96768634470540) (lf 918820090991411228) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 7822338320538517733428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411765419) (lf 1026943867054456922) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403111059) (lf 92368037019688) (lf 7305703363693911605260) (lf 10403111059)) (node (lf 1466531) (lf 774711503340535848) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 954865381624414266) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 1103509461182251016) (lf 974947) (lf 974947))) (node (node (lf 2214830093) (lf 9328869448) (lf 7674728322658879438870) (lf 2214830093)) (node (lf 55530505183301) (lf 1116985074618417192) (lf 55530505183301) (lf 55530505183301)) (node (lf 15034212558) (lf 9150611986836148224064) (lf 15034212558) (lf 15034212558)) (node (lf 3416479) (lf 1130534359092019232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7305577260705321746440) (lf 1597603)) (node (lf 57727112224777) (lf 136348771008632) (lf 8191327255104513048646) (lf 57727112224777)) (node (lf 5436448843) (lf 8412724198492798189612) (lf 5436448843) (lf 5436448843)) (node (lf 62129454243941) (lf 9150548947436481200212) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 3473779) (lf 8191264170624869285896) (lf 647185)) (node (lf 11745452199) (lf 918820094346887196) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150539922645040398388) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 128651317035098) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 1116985075893731368) (lf 7305604288900155785236) (lf 117110136283269)) (node (lf 135251876954262) (lf 8264979106917989695528) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526426865737) (lf 1116994970625966138) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 1130534357749841932) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 1026932874555457612) (lf 8781415875692177211418) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1035920281728499752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958062240) (lf 963886874261880904) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260687) (lf 1130522264866586662) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 5903651732698609958920) (lf 13221666949)) (node (lf 32438747504683) (lf 7822194192156302082076) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 9150666019036560490540) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528037642313) (lf 1026937271729553492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695879) (lf 3473791) (lf 7231790286609372577804) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 85770363420700) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070630109380) (lf 98964502954036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192058063) (lf 1117015861346893920) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5972959255) (lf 864790093830291508) (lf 792714901499183124) (lf 5972959255)) (node (lf 172627285327898) (lf 918826688061177896) (lf 172627285327898) (lf 172627285327898)) (node (lf 136354476007636) (lf 8412634137495366893632) (lf 136354476007636) (lf 136354476007636)) (node (lf 16712130791) (lf 137998775910422) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531856) (lf 117656804900950) (lf 792724797103849508) (lf 123158188531856)) (node (lf 1035945575865442438) (lf 9150395803058917769260) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442787) (lf 8456454216) (lf 15772442787) (lf 15772442787)) (node (lf 3277089) (lf 1130525564072607792) (lf 3277089) (lf 3277089)))) (node (node (node (lf 756683911430455428) (lf 3490145) (lf 882780298319003656) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 8633886960198017777692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 8486367063997741006900) (lf 14966989007) (lf 14966989007)) (node (lf 136904835899561) (lf 1117010363385856086) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 6125012663782550487052) (lf 11879456909)) (node (lf 132504104607913) (lf 9150666010240467468316) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881991) (lf 8855491096656953032756) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662138928) (lf 1130480481410842632) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 50031738724379) (lf 1080962875944468532) (lf 8560226080294565445652) (lf 50031738724379)) (node (lf 4765294659) (lf 954855486019764264) (lf 4765294659) (lf 4765294659)) (node (lf 12839366270349736509468) (lf 9150548936441364922432) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 2056429) (lf 1130514567479771162) (lf 2056429) (lf 2056429))) (node (node (lf 55528894275589) (lf 1053965467436007520) (lf 1071965570347876388) (lf 55528894275589)) (node (lf 48933166948361) (lf 94564040376364) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 136347898544200) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375405) (lf 1130522267282505802) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 6493884492663606050824) (lf 1204357)) (node (lf 57727112241189) (lf 1117019160754192486) (lf 8560262124484747264048) (lf 57727112241189)) (node (lf 113813212455107) (lf 8265105209906579554348) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526599) (lf 8855446073854818779212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 3244399) (lf 7305793433487435923464) (lf 112711552868493)) (node (lf 129754184654988) (lf 1008892084880998428) (lf 129754184654988) (lf 129754184654988)) (node (lf 132505178595533) (lf 8412634130898297126964) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224444023324234301610) (lf 1117015860944044122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 963862688562855976) (lf 5682272796012252938260) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 1053944574500356154) (lf 48934106603593) (lf 48934106603593)) (node (lf 679987) (lf 1130484879725854732) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 125353654517832) (lf 8191246163922941165590) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 8634085125178692206632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338129) (lf 1035933475868033088) (lf 6510338129) (lf 6510338129)) (node (lf 3178761) (lf 138001863180324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8191020976244990836744) (lf 2483101701)) (node (lf 7046766601) (lf 7527028272577902870556) (lf 8781695123058330501190) (lf 7046766601)) (node (lf 44535388872717) (lf 8486529189186280128556) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 1035944469373599828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385031) (lf 3375481) (lf 8781587002582412951560) (lf 385031)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8412679166894570913844) (lf 14295916739) (lf 14295916739)) (node (lf 69826572574827) (lf 8486529217773582450784) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087049461892) (lf 94567328858156) (lf 8559982885914686996500) (lf 954862087049461892)) (node (lf 434217) (lf 864783492264230952) (lf 434217) (lf 434217)) (node (lf 6510288969) (lf 105559156654144) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056518695862450) (lf 134700106809364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4362346525) (lf 116557561413716) (lf 747685501624156192) (lf 4362346525)) (node (lf 56630687899719) (lf 9150666016837537234984) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 1080980466318344264) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 1130500274902138922) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3408215) (lf 7453178234893030866952) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8486276978811053899804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 837768492777685044) (lf 5436465227) (lf 5436465227)) (node (lf 108807751488355205487820840) (lf 1035944470984310868) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140957193) (lf 126452897726475) (lf 7969660049559096819724) (lf 1140957193)) (node (lf 106114751783085) (lf 8855446047466539712540) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 8855446060660679245876) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796814) (lf 8855491123045232099428) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2214764553) (lf 954862086109429812) (lf 7969741118750436147220) (lf 2214764553)) (node (lf 12550758555) (lf 1026913080728682536) (lf 12550758555) (lf 12550758555)) (node (lf 52232909840411) (lf 8265096213702441074752) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023655) (lf 1130514567211335702) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 128649974726663) (lf 882798990016725028) (lf 2886000675)) (node (lf 57729259987013) (lf 8633913990591875072044) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339076) (lf 1035953265466703944) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227941) (lf 1130517868833275972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3424613) (lf 1044909887320260616) (lf 1138699)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 864790092957876276) (lf 16040714443) (lf 16040714443)) (node (lf 1080992019110461608) (lf 8855446079352376918102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14026940553) (lf 1080949681804935196) (lf 7453178237092054122508) (lf 14026940553)) (node (lf 8855301943827497320616) (lf 7084324435803647606824) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804250415255) (lf 1080962875072053300) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 1130491476527284232) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590957989897410068490) (lf 98965375664180) (lf 720658406167543830) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8634031081983163662376) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034719) (lf 1035933474257322048) (lf 53332690034719) (lf 53332690034719)) (node (lf 210015244697710) (lf 1130534358689366042) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10846892702916925472774) (lf 123154363039840) (lf 1071975465952673828) (lf 10846892702916925472774)) (node (lf 57729796874249) (lf 94566456295468) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365607) (lf 8486457149184428113996) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522861) (lf 1130525566220091472) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 1130531064315183192) (lf 548869)) (node (lf 11342766243) (lf 1080989264223535204) (lf 7305793449980110340134) (lf 11342766243)) (node (lf 99135754527527676485877768) (lf 9150503889449974857772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108203214782563847118798918) (lf 963882476483821644) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 3408231) (lf 7453232278088559411208) (lf 1155211)) (node (lf 1351106279510458404) (lf 864776895194464284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1008905279020531764) (lf 1712209) (lf 1712209)) (node (lf 61030076604459) (lf 1026938371241181270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 774711503944515624) (lf 7231844329804901122060) (lf 1812111379)) (node (lf 1466419) (lf 774711500924616744) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1053944574500208698) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057660081) (lf 1130500272620437512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102264984453258) (lf 1116994971498381370) (lf 765694402843934742) (lf 102264984453258)) (node (lf 15235342531) (lf 8412679160297501147176) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451407) (lf 8412724209487914467392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 1130500274231050272) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3195205) (lf 8559919828922833928200) (lf 1335431)) (node (lf 7046766631) (lf 1117021359509012586) (lf 8560181070686570725444) (lf 7046766631)) (node (lf 927853687049044106) (lf 1008900880974168108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394310) (lf 8855464088253328293964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 8560172030501967134728) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 918820091930968092) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 7896161325630509187124) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906726093) (lf 125352782102618) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801187861) (lf 1035920280117379083) (lf 7674521155976508391444) (lf 46732801187861)) (node (lf 134152566751380) (lf 8486313014205142695976) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288983) (lf 8634112156672061128762) (lf 6510288983) (lf 6510288983)) (node (lf 2007219) (lf 1130494775330652172) (lf 2007219) (lf 2007219))) (node (node (lf 87971467526284) (lf 136348502523976) (lf 720660605190799386) (lf 87971467526284)) (node (lf 117111747289221) (lf 8634103139577201721384) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 1116998269160849472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 138004682096676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 675614713312362504) (lf 2483200005)) (node (lf 96768366002312) (lf 8486258964412544385052) (lf 8560289168072744091736) (lf 96768366002312)) (node (lf 112713566560397) (lf 8634112148975479734316) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273269289) (lf 8412724220483030745172) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187979) (lf 3187075) (lf 5534689831825006821388) (lf 1187979)) (node (lf 62126769446957) (lf 9150548916650155622428) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 963869284760207412) (lf 1744981) (lf 1744981)) (node (lf 61030076833871) (lf 8855473106447699329120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14429642899) (lf 1080958477897957420) (lf 7305631310497920057364) (lf 14429642899)) (node (lf 991297) (lf 8265006128515753967656) (lf 991297) (lf 991297)) (node (lf 136904298930391) (lf 1080969471201968192) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 1130514567077117972) (lf 2023543) (lf 2023543))) (node (node (lf 106113677893777) (lf 116557293273172) (lf 1071944679626670112) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 7822230229749414133804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 1026938369496236104) (lf 15772459235) (lf 15772459235)) (node (lf 3326231) (lf 1130525563669954602) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3391835) (lf 7674566185375712411656) (lf 1630343)) (node (lf 129204361732267) (lf 7527082315773431414812) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 864790089333997620) (lf 6375989323) (lf 6375989323)) (node (lf 136904835916005) (lf 1080980467258097748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473609) (lf 837755301926486044) (lf 6272568601973985820684) (lf 3288473609)) (node (lf 106114751766697) (lf 8634112140179386712092) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 8855464075059188760628) (lf 52232641372183) (lf 52232641372183)) (node (lf 1076488969238724782) (lf 9150639029324633423974) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5972959241) (lf 1008905281637974068) (lf 7674728321559367811092) (lf 5972959241)) (node (lf 12886425774) (lf 7822338313941447966760) (lf 12886425774) (lf 12886425774)) (node (lf 745501) (lf 9150539929242110165056) (lf 745501) (lf 745501)) (node (lf 1121531563521933528) (lf 1130491477735243802) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15235113123) (lf 136348502523994) (lf 936845484885409828) (lf 15235113123)) (node (lf 57730333745223) (lf 864785692495446060) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132933) (lf 1117019159478976584) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 1130514570432561222) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 1130534363923857512) (lf 548875)) (node (lf 15503515811) (lf 1053968763756265479) (lf 8191327237512327004198) (lf 15503515811)) (node (lf 58829979623499) (lf 8265096202707324796972) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643271) (lf 1053954470105006156) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 3309929) (lf 6494019600652427411464) (lf 1155085)) (node (lf 97318390292621) (lf 8265006121918684200988) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1080962874132201524) (lf 62128917192781) (lf 62128917192781)) (node (lf 1630361895557480490) (lf 9150666042126304673878) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403094675) (lf 810740301231980584) (lf 882782497342259212) (lf 10403094675)) (node (lf 12148170915) (lf 8633850937998068514856) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 8486421110491804434490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919390896) (lf 1130517864806744072) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944730714125) (lf 116557292929096) (lf 8191147084731138834454) (lf 15944730714125)) (node (lf 1613893) (lf 1035920280117788712) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 9150593972437638709312) (lf 123710025162959) (lf 123710025162959)) (node (lf 3285391) (lf 1130522264463933472) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3227975) (lf 666607514057605128) (lf 1597579)) (node (lf 57727649128485) (lf 1117024658312331376) (lf 7969930297422576746566) (lf 57727649128485)) (node (lf 1053955576127045770) (lf 1080958476085837868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076870068535266164902) (lf 8265105231896812109908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3539313) (lf 8191246156226359771144) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 8633995046589074866204) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 8486457135990288580660) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177901) (lf 126452293746778) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 1080956277062172683) (lf 6125012668180596998164) (lf 99516339626117)) (node (lf 1368215) (lf 810740300359565352) (lf 1368215) (lf 1368215)) (node (lf 53332287332425) (lf 8855491099955487916090) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023603) (lf 1130514566540247052) (lf 2023603) (lf 2023603))) (node (node (lf 2080595991) (lf 954875280517398604) (lf 7305631313796454940698) (lf 2080595991)) (node (lf 954875284410613892) (lf 8634112146776456478760) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025113761) (lf 1026932871938015304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 1130512369261789222) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 7674521149379438624776) (lf 13221568645)) (node (lf 1044931881915957384) (lf 756690507761254428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 8855491092258906521644) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 9150593983432754987092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 3383707) (lf 6124985642184786214924) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 1053928081825939484) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 1053941275965472820) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090855) (lf 1053965466563592288) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972877333) (lf 94567060717612) (lf 8781370836397368541204) (lf 5972877333)) (node (lf 32439015923739) (lf 8855301938875533361192) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 7896125303430559924288) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8523800679) (lf 1130534358286712852) (lf 8523800679) (lf 8523800679))) (node (node (lf 105563922071696) (lf 1035945568885194763) (lf 7674737335355692335136) (lf 105563922071696)) (node (lf 963883583311200390) (lf 8412526040109193527340) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007363) (lf 128649974726728) (lf 15504007363) (lf 15504007363)) (node (lf 3326235) (lf 1130514568956166192) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760605864921497911300) (lf 3211615) (lf 747672307484622856) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 8264952078723155656732) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 864790090541957172) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915945) (lf 1035945568885227606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 7674521151578461880332) (lf 5436219409)) (node (lf 132504104607917) (lf 8855491083462813499420) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 8855473082258443518004) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129856716849) (lf 9150666053121420951658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 32437673631771) (lf 1035926877187244043) (lf 8560181044298291658772) (lf 32437673631771)) (node (lf 12953460897) (lf 8855355982071061905448) (lf 12953460897) (lf 12953460897)) (node (lf 696397) (lf 8486466149786613104704) (lf 696397) (lf 696397)) (node (lf 136905574121688) (lf 1130500273828397082) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 55528357437477) (lf 1035951068658057312) (lf 1044942872669356068) (lf 55528357437477)) (node (lf 57729796874309) (lf 9150449846254446313516) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008066820260036) (lf 128651317035080) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195179) (lf 1130531063107223622) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 5903588682303826657288) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1080990363735162982) (lf 8781695107665167712298) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 9150539918246993887276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777063) (lf 8412724216084984234060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 8781415865796572561416) (lf 81000834017446539126980612)) (node (lf 129754184655018) (lf 954848888547246108) (lf 129754184655018) (lf 129754184655018)) (node (lf 101553901350691461298487312) (lf 7896125296833490157620) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 129207851638955) (lf 1035951066443415642) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013723795) (lf 92368305455144) (lf 8781442889593360089100) (lf 12013723795)) (node (lf 1466515) (lf 7084360464600666636328) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 8265096210403906191418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974899) (lf 1130531058946473992) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 123154362794056) (lf 8191237156723686408214) (lf 88521223397525)) (node (lf 55531042054213) (lf 92367433187368) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269340878) (lf 8634112159970596012096) (lf 123160269340878) (lf 123160269340878)) (node (lf 3449251) (lf 137999849668644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 7453151213295266594824) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 6346436651858344083484) (lf 8560262136579375169606) (lf 3288670217)) (node (lf 44535388921869) (lf 8486511174787770613804) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 963886876946251860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 3506547) (lf 7969930263337716285448) (lf 253963)) (node (lf 1433771) (lf 954848888949997596) (lf 1433771) (lf 1433771)) (node (lf 6107603027) (lf 954862085505450036) (lf 6107603027) (lf 6107603027)) (node (lf 8855504637150434525356) (lf 1117024657037197402) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 92368305897512) (lf 7453178241490100633620) (lf 810733704834072708)) (node (lf 4362510377) (lf 8486340035802906968104) (lf 4362510377) (lf 4362510377)) (node (lf 5973385289) (lf 918839882200711232) (lf 5973385289) (lf 5973385289)) (node (lf 1859795) (lf 1130485979774369812) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 1035940071326973963) (lf 8191237158922709663770) (lf 53328528793629)) (node (lf 1026937276964839556) (lf 8855491090059883266088) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709957996704) (lf 116554273030216) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293455) (lf 1130525563401519142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 882786900221427845) (lf 3473749) (lf 6125012661583527231496) (lf 882786900221427845)) (node (lf 58827831877675) (lf 774704903854850076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1080958477025542188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642281) (lf 8634112170965712289876) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695919) (lf 3506559) (lf 7305577262904345001996) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 8412724189696705167388) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070630109332) (lf 8412724202890844700724) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192058031) (lf 8634112179761805312100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 188425) (lf 98965106786356) (lf 882786895388770324) (lf 188425)) (node (lf 1414162721943142426) (lf 954855485617012776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087627) (lf 9150503900445091135552) (lf 6376087627) (lf 6376087627)) (node (lf 16712130775) (lf 1130496975025029142) (lf 16712130775) (lf 16712130775))) (node (node (lf 1335331) (lf 123154631229530) (lf 936839987327189028) (lf 1335331)) (node (lf 8486466157489704943750) (lf 810742499382820908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 1026943867054456904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326241) (lf 1130531061630828592) (lf 3326241) (lf 3326241)))) (node (node (node (lf 92368171745412) (lf 3514795) (lf 891787497707962376) (lf 92368171745412)) (node (lf 8633913991695816810634) (lf 8855247889082935050268) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 8633941016587685855284) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803241) (lf 117656200626262) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 6272586616372495335436) (lf 14026940557)) (node (lf 132503030800529) (lf 1116978477951549468) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881943) (lf 9150639001836842729524) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792661942320) (lf 1130484879457419272) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 50031738740763) (lf 1116991672695062580) (lf 8191327227616722354196) (lf 50031738740763)) (node (lf 5033730115) (lf 8265096200508301541416) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 963875881829974080) (lf 1826911) (lf 1826911)) (node (lf 2007277) (lf 1130517866014703642) (lf 2007277) (lf 2007277))) (node (node (lf 88253503491431971867082756) (lf 1080987064931844192) (lf 972888576092618788) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 1026915279751938092) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 954875277229064268) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391789) (lf 1130525565817438282) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 7231754255613330292744) (lf 1335429)) (node (lf 3288670247) (lf 126452293746699) (lf 8781623053369664536624) (lf 3288670247)) (node (lf 129206509478091) (lf 8486466138791496826924) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 9150593979034708475980) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3285391) (lf 7453367386077380771848) (lf 95118293049477)) (node (lf 1433647) (lf 1053928081825792028) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8633995059783214399540) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224435015574619766954) (lf 123153758814298) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1220629) (lf 92368305602600) (lf 5903633724897170210836) (lf 1220629)) (node (lf 3557187621) (lf 7896017203845363302440) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 1116994970223067194) (lf 66526426882133) (lf 66526426882133)) (node (lf 1666396739890462770) (lf 1130485979237498892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 720662262378037388) (lf 126452897726536) (lf 7674755344256643710998) (lf 720662262378037388)) (node (lf 117111747289283) (lf 8855446054063609479208) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338081) (lf 8855491103254022799424) (lf 6510338081) (lf 6510338081)) (node (lf 3211529) (lf 138001997414436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 8559955857719852957704) (lf 4630585349)) (node (lf 97318121824393) (lf 7822176177757792567324) (lf 8191327260602071187536) (lf 97318121824393)) (node (lf 12248998395249496195084) (lf 8634103141776224976940) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454243913) (lf 1053958868151517268) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385055) (lf 3408249) (lf 8191327221019652587528) (lf 385055)) (node (lf 1958063) (lf 8855392004271011168284) (lf 1958063) (lf 1958063)) (node (lf 14295916691) (lf 8486466143189543338036) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574823) (lf 8855464099248444571744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248516) (lf 1026915282369413164) (lf 720657306655916052) (lf 954862087519248516)) (node (lf 8120606761) (lf 7527136365566029725736) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 1008911876090298432) (lf 8120967257) (lf 8120967257)) (node (lf 2040053) (lf 137998641692692) (lf 2040053) (lf 2040053))) (node (node (lf 6509830173) (lf 1026937272601968724) (lf 882793492458536992) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 1080956278002286632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 1117009263874179144) (lf 6913040483) (lf 6913040483)) (node (lf 3211543) (lf 1130511270018580522) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3424599) (lf 8191047997842755108872) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8633850931400998748188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 8264979113515059462196) (lf 5436465223) (lf 5436465223)) (node (lf 108807456308923179341512744) (lf 8855491114249139077204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 756690508633669660) (lf 8191020978444014092300) (lf 2214731789)) (node (lf 132503030849709) (lf 9150593952646429409308) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 9150593965840568942644) (lf 52232775721031) (lf 52232775721031)) (node (lf 1080995317913796782) (lf 1053967665586847844) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 270357) (lf 954862086377865268) (lf 6494019607249497178132) (lf 270357)) (node (lf 1126002723126591642) (lf 1035920280117641256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765570287405265141786) (lf 8412670166292385923136) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2023639) (lf 1130517865746268182) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 128652189450330) (lf 972870983906312228) (lf 11476983971)) (node (lf 40136939708425) (lf 837764097147093036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603338648727339044) (lf 1080989262411497544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309861) (lf 1130525565414785092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106507) (lf 3457381) (lf 6272640657369000624136) (lf 106507)) (node (lf 26941055131685) (lf 837755298638151708) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 918833285130944564) (lf 14966972615) (lf 14966972615)) (node (lf 1117020816129425576) (lf 9150593984532266614870) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 7969687071156861091852) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 774711499716657192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 1116991672091082804) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 134699301502984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102814874558611) (lf 102263910252602) (lf 7231844335302459260950) (lf 102814874558611)) (node (lf 14161584323) (lf 9150539916047970631720) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 1053947873035239488) (lf 69825498701911) (lf 69825498701911)) (node (lf 210015244697694) (lf 134700912115744) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 88859811084653856798556166) (lf 123154631475296) (lf 1044957166320730148) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 7822338316140471222316) (lf 57730333745161) (lf 57730333745161)) (node (lf 56631493189671) (lf 8634031101774372962380) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178801) (lf 1130531063778312272) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p40446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c1b480bf016e02c43b882c1059e0dc43ff88010f0a1e243f0882b0f524c1c0688277260a3f2c806847508f640047fd930d1f760cbc7b281af1efa06140cb81991e9e3cd421b8041012d4c3605f80bb261307740fe5307818202fc05d93071efa06bc0d88f65201a0cbc2cc85af1f76137427b8507200207f48048ff1002a0f841df530781124c1c98285952019053e05f80bb016e02c43b980cf01ae0aec15882b7260a3eec7ec8fcb201a07742cc859503fa1f843f187850f121ffc3f782cf04ba4c247be8187022a043c7b28f4f03563e540a7930b8b5a4022984c7290e4606bc0bb8f6509ee1dac1a38c30a60f1dcc0c28187039604547ca81ab1ec94c163b981b303623d947be9303822a061a980c2cf25df0314402c7ff118e1eba3eac77101de0b3c3ff87850f5e031422e845f18111e3e3b980eb059e1ffc40287850f1e1ebc3ea80c5188240342ca859b038a062495a81851ef94ad60c4818b031a3d3c79a8fe580a2029a620c77108d6119c604cff1255e3fea455d2b50ef901de030807685970b2c5fe88ab1e3201849804bfd8e521c8c33a876891570b2c394872311561da2466c4d3027922ae16587710c6619c433388ab16222bfc58a8b0d18822c3a455c2311f4d1e6646a86f50f2f1e6445542cba5de0b2c62c877118a218cc5fd8bfd1e323f9458988cd0cca312c2e1874f181222243cb88d30ef93026319860718121822466cb1318b2315411b8fd90dea0ac417f88a501fe040c3cd9001119a12443c08c390aee16da7f2c6330ce619a462a8c4b1883170c3a7877d119a234c3cd8797114a222437983e50c0d2ff64a48fe500ee09147ec92851f2a0dc41b58bee859718cc620851925ee253c165874b189a19a458a8bfd1e324c067f28076a5ff032c07d92fd86e20d9a5fec06d17f93f963ba87310e46013c2f742cb9882146431992f717fa1dc4629894f0eea1d9445e88c50f361e6444288390596315c3398665162a31342e186070c12302478c92fd090e0f643878fe501f6013c03a52fd8eea1cc43918409071e17ba604c3e5044240043848fd8859718cc62085190eca23043cb88a9117a1e6c97b8bfd129e1bd437982c1091a302497e8c4d0cd22c541658bf125fe3c641f282211fe2186c7dd52ff890e1dc497f92af1fe20f647f2837107524a1297fc77508a211541d492f0a5fb121c449888517fa1dc4629894f0eea170c303868907ca0f642058f191fca115402792fb81e201ca97bc7490efa4bce92d8764a5df1dd439887230bd531063ba87310e4617ac97787711882314431992ef20122fec62c92f318aa19cc3328c4b0e9e170c97b88d30f2e222430383e907c20f6c78c90011fca4be6027926ca5ef1df462c52f3a5de30c462c86330e661ca497986f3114a1e6c44988cd0f021df42bb85850e2a308c34485110aba051c97ad2ed1ef94bce4a48bfb20121dd43b8848707c20fb41fd848d09223fc47f28f19180e30e49578bf7009e115433492f181e201d2977d0090e6a0d042a092ad17894bb63b992eb8112061a622c47f0b3130460ba8f7c97ef0dec93983d108fe16ca5f5cc11188631143a4877d119a1e6c45e8beb201215045fb52d38e6a1ca419a4beb988a1d2439887290a321d943198beb0c52082c585865b17ed30469698c29188215246084c418e521c8c3b54c3f8a8e1daa61ec773057e0d9a5f5cc45187a1d3c3b88c3f0d8a1df4466879b117a1d9431986450c7a2c2c62092e917d530462b18c10a5d31dd43b8836305ea1c3438984770dcd4b9e3a185450ed54b960f081e30e794b8e95f80d8a5c31d0c3bc4beb868e2faa96fc74b0c861d9296ec7490efd2036465880ca5b31d1496c52db8ea60ef427452d986160c9a96bc75925a11d9e39f8766a5ab1cfc25d85450266135a969cc350ac230a2968c73f0ed54b3e252870ea59b11d438480d902020dc2965c73f0cd61d543b44865919e21923b3c66b0ecd4b2607f82faa58f072c2dd485b919e216a407c8c3101d4b1617c82e501b11bee37d8778a58700c401985d6a583026c0e481a2a57f071c04d81a2a57b1cc43928778a5770adc13852b9856a09d295bc77b256b1bcc258c8cd119e2292254c4a9019a12c2959c01d00660eba958c50709fe0472957c08d08f20e0c21752ad8e8a0c92955c10d026d4aa695490b707c642b2954d29f21760f9c85552a785a64a963f092a3918e1ffa1afc77306bd4a8606681d0a53f0fe41f090b0a53b20c494dc89f0f85183e30786190e794a661868324a52f034406a8036a52b019c23c83cea52711ec217529180c20404039528f81f2073a946c70b0e260acc945c48301b14a2622e8496a50f03e40e8528581f24a0e0308072a50316bc93b486d918e21b23b7c73f0edd49fe394876918b149f623a84aea4f71dc43b98d30a4f320ac463884a8a2b0acc372450f8a2a1cb428752779e1a157478952758e8a17c2934c08d06fa49a2939c47324e3019c1bd83d0a4df11cc257526d80c203f403a45af8b5e11d42ca526b80c203f40395269888211c4213526788e60f3a932c1df04e1498e45f9261919621ea92fc6b50ef1497639d872d04160cd292dc8bd24b3233c4665257897a12fc01b5255858e1be2929c52309161002928d2510a4a14a469f52519a7614ec6b6524f858e0a1a926c48d0922387a200c3bd0801) (ReplayFast.packedGroup 6 0x1f163b987c3811206123c7c7350e52018c0328334859b1f0c44f87e68177231c3ce40b7817602dc7d3821904563eec7ec836f05973e5419781eb82a63d9205dc77306ce02dc15d82b11f76087c7ec40b7816e09cc7e580830ee61dc4394872303d624e46168bd904b6096405d836717ce032c06b82bb05623eec7ec81fd0fca1e343d9836b1f2a0b2c60d81d5068e30fc61842cb927624e426e8599201a31043e280c481770da41398fcb0ee607ac5ec8771185a096449d893d127202dc04180bb0196035c1588fd90faa1e3c8008f950b5e403462087c5260102ee0f5893d01764c0c7be82731f961dcc5ec8771185a096412d893b127202dc0418bed065e40347dd8c4103fa1f8c3f287890f1a1f2441f87b3018a036c40a80d906de3e5406f80e501da4ad479a8f19200205ec0258471002602ac7fd8431082902ee0f580bb05962fac39a8729066a082c61582cd06e20bd41208c2f0c6a403a166cf6506c60da41398fcb0ee607ac5ec8771185a096449d893d127202dc04187330e520dbc7ec87d5200216bc080900d01b211cc7f8851709ce306a0f5c1eb06c60b320f5c2731f9607ac3b987290e460d9c5f880cb01ae0ac47ec894d06d63e544a78c2503aa0d1c61f8c58929f25449818f7d129e1dc426e8599201a15747fd842f006605224a6c77306970d9c15d92d2859b09cc7e5877303d62f7c3b88c5304b2096c4a8894d129e02ec05b82cb17d6020c39a8729059a0bcc1b78f9501b2116c1a58fbb066a07f498187e51efa1e343d980c501da40045f6847114be40321a5c72304160904626900f0c6e49fa166c36904e63f2c3b98bdf0ee2314c12c894d010602dc7ec87d5200225444a787330e520dc42d78101201a0364620847326023fc440a8f650a2e139c61242738ee61dc40fac08b059907ae139836903d602dc041834b201a2fb406580cf01ae0a7c15d82b11f763f6402e81f497db020c1b4806301760cbc7dd805d03ba0a9c0fe87e10fca1e143c687ff0f662fb47ec8815059d2fb605b82f306de3e545f680d908b611d406280ed20012fb67ca808701123cd40d18f7d031a23821a5c08304e60da40f58063016e31041a5832f1f7601740ee82a703fa1f943c687b3018a036c40a836f1f2a037c0768f352002021c98180d91efa11c452fc55d1ff5205606d80631fb21f1607080e70f7f3cd478c87bd809601ca1a5cc410ee2033c06b829f05760ac49818fbb1fb23df402e93010aba1f54070834b1ff51046221842a84e707ac05b82cb17d61dcc3b88367065e033c06b829f05620adc7dd93031fb23f2c02e81dd03fa3df404187e10fc61f943c287890f1a1ffc3f787b304be1704139900d188215740628ffb01de03841a5c42b2002110c79a42739f76017439887290aee16642838ff10c6209cc1b584111f2a03142d780ef200109ce02e8bed0faa0b443a785f9256d07ae05b87731eca4c1480681eb06ce035c15b85991f9613743e2810502124bd20f5d305201a3d9402d80b706d207ac06580cf01ae0a7c15882b71fb23f2c04181f58f1e1f547ca85af200107ae982900d1eca02ec05b82cb17d61dcc3b887350e520cd4032820b040e09cc7e593111efa04240fa81eb06e60d2c7fd8413811a4a4a1a5c7710826251452f41eb8212020c0f541f580b6051426e815302b6164c9858f9483d70da402d87bd0f7e1e143c488150f0e2f741a581f51f4e07ac00b4bdd8e6a4ab20fac34b03ea3e9a52fcf7d0ee61dc42098379081a2f747f88c0502ea11fc9718a5e86970d2c5e8815b0c6e4bda988c7730112061c087814d1e9d4c167b2805b016e1dcc2c293110aba3df40448187260a04140878fcb1e9e05143de87851f4e1f640ed80478642011c0fb47c580b61dcc1b3829f057605147dd87c503ba4c5e0fe93158f221fa2988c57b0b0a15dc3b987710e661ca47fd808d255e145c60e85591efa06140c38033085e035c2388367029f072c2db40bb829e1dcc39a872901760d9c608c2bb0669104662084110f021a24483c8d1112b232c44a40bb920e053c7b28771161e1dcc57d890b260a3f2c12c80bb02a63e52483c90b0ee62bec5838a37030a30420a7c771161e1dcc57d890b260a3f2c12c825b120a241c4848b07016e4c0c7be8175029e28dc7ca81a3034201449888371056203d406c80ab05fe0cbc22d849d1f7640040fe80ed26271fa406287910f6d4c4648593031efa053c7ca877315fa0d9c158836b1fb14c0e3b99302829f242c9828fcb065e053c7dd53058ee61dc4166c2b704ed053e583877315f605d451b89051212242c3b88b0f162a02dc0ee825903fa1f943c687b301762bf41b380d705623f640a7900d188215ec2ae80c516123fec16680ef08562c442509000829f1ca439185950b5a1dac1a38b12817724144848b07162a02dc1b4836f03963f6458487d50af640042d7900c816f1dcc05d80bf261e3e5405b8f7d035e3d94989814f26220d9c3ff832f06de1e147dd8fd90fc207f4986930503ae3f2c48592baa62702dc7be81af1eca0cbc7dd82191f4d02de9878f95016e02c43b98089030a061c0cb81890332007408a8f4f1e6a3d9402080930f521e244009311042a052c03b8f18a6234c3c7ca80bf01621dcc0a7836706d20dbc1678fd8a61f1dcc0d481ab1efa3d94983c08926054c163b98215029e)) (q (ReplayFast.packedGroup 6 0x24c002804104be1a1c7a34c578eea1c3c62486ef0dda3d7c7ff81af04863ddc7d187c503124d1a624c7711892315c6274c2186e24b3478f4009816e3cfc0388215113e253c13982bb00ca1dcc7d3836706d20cbc105932f00124ccc78f805b0552020c3b887330e52250c98b8f310b5e040479980d908e211cc7978f2d0a2e1a1c2738c2080130da4140800908b6118c237894301b204040e685951ff9250e3b88951128a1b144a14c578d8a315a997cf5902ae3c1c98f92fd809a4a127d3c2bb0ee64bf2004c083050203840044f45a55e3fb279fc071113e253c13980b71f7a3ca479f8f4501c201fc10a82bb0ee64cbc1b38369065e4d240044f3f913e253c139832f1e8a3d5c99087c5032e3e9a038c89f129e09cc0328f3f1e8a0cbc0388f56a6930a147cc407182ae3c1407c8070a65f118c2378fc50b5e3f1a7a1c10502124bb47b64071829a01c40268f429e8b3e1419781531ead3cfe15d877325fa3d1405b889f129e09cc15d80650ee60d9c1978f3f1e3e4cbc999c27f1e494cbe02d83690552020c96693171e620404997877112162c3c06c868708e23cba997c22b1e494c5e0778463265d0b5616a80c4a59b06bc79087c5032e053478e4f3f86d20aa404180650eea1dc414080e11e7e4cc44858b0f160e2c5498b86bd0b122c447b1870d259a1c3a998c22b1ea94c5e3b88b0f162a241436493009e7f038414083690552020c032805b262e05b40d79349046e08ac79f810101f24cc42318f0e9e7f0a041b480830ee23cfc06c801b011a251434380711e193cfe0d7805b08b6053479f933308e64cc279fc071009a3cfa98bc0e100ca4c3c9a493171ed14d261b487750ee2242c5878b150d7a1b2458880090e1a1c3c9669328a61f0da497687c5032e00740c481c700e24c3c9a3c0e100864ad49a2c093059e4d0e3d49311919220027a2d311065e3d129a0c2831f353d167a28f58a63b1f140cb931ca67f01340384f45829a055c7a28f07009a03e403d533d811a11c406c53119f0e0cbc988533b81d60dac98053398f824cde45d87b2a66b08dc11c8f16a667016c22d87710e661ca47858f05266211c423a92811e1a145c789868709ce39c2998c2a51e923c3c997c0c50dde0b563db82d5265b1e44403532b846e3bea994d3271ef206cc7a85327835e06c47b15319800e0f02004c2a50ee20b3c98087ff0012016c02f87851eae3d6c3f692af04be1a1c7ae4fbb8102020c7b64f4981de039c787489f8576021c1658065016e1dd43b987350e460a5c44f836706d20cbc1928f9d06e2036461f930b26363eec98c932706421cd4399811d1e8a3cdc79c82a5035e3d22993c77115f22f5c5e9820b264b1b145e84f498102116c02d930101de039c0a680870e661cc477b8f49009611c423980ab252e112c1c653239ede06bc7ac53219eda06bc7ab4fbb8eea0a5c1b8931b263e3eec98c531f9eb24c760a68f44a637021c0ce8fe49f77021c13f8f571f76029c0288fa6a6331dd414b80871eaa4c64053819d261d4c66028930f829a3cfa985d30f00964c2a98bc22b1edd4c460a98f58974f139c0a2489f803e4c3c5d347cd913e1f32987c215057601947ce807126174ad47cd82371e014ad611582311e0d2e9e103801f0eea0aec04382cb052e019405b87730e6a1c8c197820f064a297c5d38b3b1eae3e74053836706e23eee0ce8fa7829a3d0a7cec77301e64bf25d3ca5f006a007c04387750ee21cc43918baf17762ca435f8bb70e1e03dc055849d089601d41e88b610bde3e740f98ba69f3b3e7478083df1f3d2cee3b9825716761b1459b4a5f8ee22c3c58a86c516190b2e3b987711f4d02de3ba87730ee202dc52f808703d60aec16582971f4f077c13d42cb83d624e416541eb9f4e3eec10c8fa71f76076402e80b704fa1dd43b981eb016202fc9878f9512723f6414b82b706ce49fe1b48bf083d73e9c7dd81d900ba297c04381eb016e49fc7ec82b1051e3f2c04182a7256a07f43f288bb0f1e1ecc06c845b01894c1606292ff8f664bd63c687e526114ad605b8a5f24fe3f6449c8f9501ca03b478c900100964ad2971c2e700e94ad6158877306ce0b9c936527f9f4e3eec0ec8a5f010e02dc3ba87730ee20b0414b82b704f6007c01892ed1efa020493f900901d603bc0738f9520024a4478c52938a1a052293fc773056e1dc452f808704f6009c0f5845b01b140261518f6580ba205640a80c49e6b1f940fe40bb81761f8261fc1990f8930161b582ce97e30b3c95281fc97db231c3f04beb80c201c252fc0b70eea297c5ecc08b0535297e05b877514be0a6a3e4c8c90f91297e05b894f05621dcc3b8827b003e00c40ef8fbb06ce4bb47d380b7129e24e439a872305ce0c9410c8f351f2a3df40d1818d14720c8409b8f4e929f1dd414e41eb816e1dd43b980cb06ce0bb414e80b70ee6032c1b382ed01e60dc205bc2731f9607ac49c8fd9016e09fc7d3494d918e20aa49dc45f00be06c406287af0f661e143c6884b105e124c2bc83be92731dcc473c2b10f7f0dbc1b341eb84e63f2c0f5832f1f760a9c0ee805d1f2a4c3c3c7808302be05a40b28f4f20123c64026810d029213dc8068c410fce1efc03880c5042a205698b87b68fcf1dcc97f47d58ee61dc40438089034623ec12b88e68f7f3e543c780df01ca1efa0f5c1eb1f29) (q (ReplayFast.packedGroup 6 0x1e343f280711ed6156c7d846c184fe020c9a482a5042a1dc43778d2d058e0b2412b8d971dd23aa45ed86c1183e03140bb85891ef230ae2d78370983f4d243d98bf98f1a1f940388f9697b7020c9a48fb31fd23ddc038846d262e1f92574c7730ee24b34772425b8eea05bc129829704b5297635e8eae92873ec4786807101ce4a9a12dc1b702de020c00487290e6218c444f8041042a02dc3ba87730ee230ac5ed8c47189a307c12d86870d921c3c07b84111f623dd40bb81752012297407580e71f7e4a047c541b782de020c00493490e521cc4318889f016e010415282150eea1dcc3b8894f15d2068c5fc8c49050203846158bdb188e4d8460f8a5d04b6035c387817512863dac7b38c37036e4022624c0831e4e3c84791807101d606a498949438ee61dc44a18c2b17b6311c60f8a5d0d0e12840ba842b1ee92fe63b8845b08c611bc236935f1e5a3fa47f6808d08560a042ca84a1183d2ba602080b717f22ba4231846f08da3fa42d78fec97f3227c03187330e52036c07780e701c23cc477a85af1f7e01cc943801d0b624a4a574c94f02de020c00493490e521cc4318889f016e010415282150ee62ba406580cd06ce4d840e682810b2a4d5a574c94f02de002439487310c62227c0208215016e1dd45fc870f2696307c1408f2d1e423cc437783e515d23efc77a4c1f8ee2311c62686bd18912fe60419349113e0a9439987290e4616bc9ab8281185631345fc936126b61dac2868c4b183e16142949002a6af020c7938f211e664d5c0385361854a1dcc3b88c2b17b6311c62686bd268d4d6e2d8836303a930860d4818d018a02543d788c70f4d05be9ad80630ee61dc40b7808b056e09dc13d894f003e4bea0b7c00926921ca43988631113e02dc02082a5042a1dd47dd8fa91eda3f042368c2101fa3efc0b782971f3207640ff87e10f0a1ffc5768f2901c20a141694aed810e012c053416f854a08543ba8771052e3e640ec81ff0fca1e343d98d2d02de2b9c35e8aec82df05bc0ba80c5059230aa696c7730ee234b435e8d2695d31dcc7558d2902ea2ba27dfc06300e6012c02681a4984302dc7e0846d113e3eec00493490e521cc4318806300820a9410a87750ee61c3c7e280ef0dde3aac6948de5268e0f640658c211f7d10462388410a6bf11a42368fe6a62f1e340bb93548f234d7c03887e926321e447868833262d4d7e3b987711ed63ec434383791a4e3aa41e0817726bb20d43c9c0c50f261ee298cc7e10fd21e143c8879d10664c629adc009048d4d661018fc726af1f940d8878d26ab1ecc06253539e920a943b98fbb1eda3f047e28f0508da1bbc7558d2902ee4d4606287af0f661e143c6879d105e4c6698c806ea69f22ec4175347913e1dcc1b3836905ae1ffc3c287af0fc203141019346a69b1fa44388832a697020c9a487290e6218c415287750e1e4cbc9a580710fc21f943c2878d0ffe1ecc9a686ef1fd23ddc7fe846d036203129a6c7730ee23b94694825705a54d2e04182a50ee61dc47d98f6b1f6e118c37781b11dca34a406282570f6e4cb4169534980ba017c7d7532f81060a943b98771265e118c3778ee51d5634a412b82d30ffe1e143d787e1018a01c49a3c1771ed54cbe7d98fe900e211b43f4879110660f041e2837909ba3fcc98ec47b0b3101c60ee81fe80830024038804101b63f4c03187bd048d4c5e1bc83c08823021c3b88410a59b095c6944fd380124b4a7d3c37909ce0f1a020c071010e00247d580b7263a4cbc7de934701a6035c02092cd262d01060ee8f3f0556017410a8771113e3dbc02081ff0be6180c7e692af1f4e3f3c06286870f621e2441f8c571faa157420d837307a1010644f8f6f1e7e0aac02e87e50fd21e343c887b3106603147e981b11f0e3f542d780411fa14d1e0048fab016e01c49978fbd03ba021c98e8f3f0556017410a87730ee21cd439887290f1e3e7419a81fd01b2227c3f28f6f0f1a1ecc06281b11faa11fc23d86311f9a3f3c30186871a4e05dc754532f810e1dcc3b882b704f6007c0138f9d00e6091a98ec7730ee202040418f6f1f7a4bb415b803104f54c5e79f82ab00ba085406287b30f1a1f94981c05d0ee61dc40fe930903ae3ef415b827aa59b021c7e99323251f30fc7c34fd3835206ac7b793031eb13e9e44f8f6f03623f5462bc5070b313086027807280e3002405b80711fa23eac4a782731f7a0774155821500ba07f43f2878d0f661f8c3c4883f1e5601fc79f87350e52308406280df1f0e315c19a4f3f8ee211a42368f1f9f9e4abc7e64c57913e3dbc031894f04e63ef4795807f0b5e04047ea846f018a03747838c571e3e0d8c06c801b25213c7e44f928f25fa069262bc46f08e211cc7e78fcd0d0e0de42ae841a98434b4c44f8f6f036206a47ea85af1f0d01c67d5894f04e63ef40ee82ab042a01740fe87e50f1a1ecc795807f01c6118c06292d3113e3dbc0d881a91faa01c47c3489f81124c0a038c07f08c61fa43c888330fc61e2441f804108f611fc7e78fcd0d0e10dc1bc84168083118c02e85950b3216b426e85071fa63f341f086030789002605b87730576227c4a780711e7e00241b3832f04160dc40208f59263a4c8a020c37106d202c41548083042a0194610828112860b3c3ff88010f0a1e243f687a918ae16bc080932901b21f140cb84710312) (ReplayFast.packedGroup 6 0xcd41b3836906e2096c24086e70c2a092212dc89f1f761f7410a934904b6036c05a80e101de214497480d108fa11dc2418f491f663cc47bb8ffd1fe63fa4984804b01560de42ae87e9086221c44228414a5d31cc439487710dce1b8c336862c90a33ca47e28087100f11dc06c47dd85420a8c7d4425ba692227c10a82cf100622ec3ee87e5100e096c98480f9042a3e5c0ed807325fa00e47a0832103ed096e9a4821504b63ea2403c215059e200c45d87e50f424d247dd82c10ee2093c4038203261207f42f98f051f82001436f806f0dfa0f947e24807859e201c438885126921dc47b58faf1e064ba437486e308b6120c98081b11f6d4ba69748fb302021bf423b894701b14ba622f83e50d8212640d8859b1f6e3d0e241859485a30b0402082bf042a1dc461e836904160cbc36f86e70dd24ba437e84810906090c7a482d105b2200c45d878b0f822e9c150934a974f016c7e38fc11e8606cc5d3534b80b60afc3b886e70906120423e8083262e4ca40d992ed1fda3c4c7d28ff7020a076c01e8379002d0b467a48f5705420b447af8f5b10063d5477c83e500be22ec01e87a100dd4ce602680768f2b11ac233879495db03c45765337821e4bb2999d333266e3c740c58f20a66f064c0c68f38a6673cec7b3818f1e454c5e3b886df0dce1ba422d82d4a5f70afc151805d0ee20774804845b0dce1b8c2f986e9254e01c2966cf8b03563d721a7c34f1ea206a47a952939f0a06a40d58f6d113e3d5a940c8c70fd927764ee93331e513f4e3b88fc3255e3f027dfc05d054a4c12774c08b056e1dcc3b8827b03ae402268ec1dd0c0608125efc05d2612080c3018fc097b722ec3f249dd850a0a047cc487b91761e82437c77108d211b43cacfb1255e3eba3c6c05b018a4ce40a24785919e205a363c1010b6207522fec37d08b1110e3b8808d255e10ac79684431fd113260ee805d09910d3e0d581af1ecd0b263f7931105a501067e980090ee61dc45ed804082df3ec43018fe6808305bc44f80b700820a9410a80090eea1dc47dd878d069e17ec1648fb1011a4abc9a48faf08da1b1c2fe86bb0d8a1e14387841108e249a4793842b1f5a0a04022843105a64d0c04b478991921ea23c2c7731d7234cc12b81770d834bbc16945fd8012010436380b70d8217f2363c0ef01c23ecc2088f268bfb02dc0048041054a085436382d30ffe1e142fe46c784fe3e5a360c7710dde1afc7d98411129e3c9c1408c52859302dc004889f02de0d3c2fd878d1f76010410a82c9016e180c0ee805d00820a9410a8fe70d82132405b8603008208543b986c70d761b143ca8411129e3cb46198bdf01c21e223cac041042a1dd43b9870f1fd23ae469980ef0f1305dc80446c1816e180c020827f1f3d17ee3b88f6b1eea180c9578f72869f1e3444f8fbb0082002405b8687069e3dac2fd860184fe3da22fdc1dd00ba18021a7c0b70f1a05bc0208009069e227c7dd86870f123edc0db8faf0bf617d4343855b0eea1dc443d827f0d811e2623485f300c60a943ba87710e661c8c0d8855d1d6a1afc758870d0e1e19cc7508dcf0f123ebc239927307aa3eb427d83971dd11e263b88dcf13ba0de41de841b107e1e243d8886f018a163406d80eb01ce166c7c18f031f7e4a1a2fec7ed04be076c7cb434f816e1e34343889f1f7605bc02085fd0bee0d3c3ca827f0ab621ee3ba87711d6a1afc758870d0cee19cc7598ea10bbe4b7441bd25910f11ef67f481b71ff91e6e9408efc8f2b077402e86870c030a9410a84c888071fbc3c487e326110d3e0b780b70c0617dc2fe86010f1a077402e868708d2227c7dd8041054a08543ba87730ee206c42ae8eb51a3a1afc1a78eb10e1a1c3c33984871d42373c3de80e70806132612f87ef0f121f8c0fe44038ee21ccc391827f0bbe21e443d879b0f2a22c441b871f0806101c264838f0a323ba626a8e3e8f7b0174982478d913e3eec0b780b700820a9410a80090ee23ea47b6805d0c063f0495781b70f7a3f0c7e38469036203143d9878d0fca096e12d81fc986f1afc35d8eb484b707647cc416f913e02dc02082a5042a00243b8816f255e06dc12d8c371f523f1c7b68fc308de3b9604287bd00ba06dc9ac4c578362312662480c48f7b018c06d80e701c23c143de8f28989b3efc5764c498f661e343f28202986f1dcc3b88bdb81160adc13b8247129e018c02592fa84b705bc0db889f016e010415282150012096c1648687183e3dac5ed8fb6983f020c02e81dd00e2097c3f18bf991921fba5edc0b700120854020816f04b60b2434382530eea1dc42ae86c1852e30b2164c083036e1dc4957889f00c63dd47d88ff703620774237900901b6039c0708f0d0f7a3cba12dc083036e1dc4957889f054a085413f825b05921b047ba8fb11fee06c402e807108de4c4a507d3370fc91b063b886871f4a283c02e86c113b9283e10a84691f4a020c5fc8a0e95d3072c1b84a0f8f6603140d88f6884b706dc44f82a5042a096c23486870d9622743c687e5141e3edc511c05d00e1283e10a87750ee2288c386866d141e2ba47544a238ee2288c7588ae980e21b062ae8f6a84b709fc3b892af1f4106de23f8c5682df227c05b8041054a085400487750e621ca4318816f036e096c13f86c115d21c3c2088bdb0d0e3e825edd35f26921dc475486cb113a)))) (q (q (ReplayFast.packedGroup 6 0x3fda79dd31303fd3ce610192a505ad22ce46588b30e3d1eb604987ad0fd13cde26e859b0b253cd631186e68f2b1dc43ca4edd8b461262620c46f18813b5e7c986ff1f291fce43887f29a4b0acc3734c5380c613dc0a44829917620a2627c81b1069311e04387710ee60a3c13b4b7d8f620312588c2b30e15215604588c08fcf21543f343558e621ca43b88354961f0ac41b34983810609720c2d2ed021e069a0a5c9830296061449c82371f35297e01892ec930708c40a54905855a09ea460c7710ee6230240cc8cb10310616433815d913e02243b99337030a069c04789051e6e05747a948678296260c7b7932b10ce3ce40a582152671260e4338f39029608544c18061009a03ec03a49839df6052c1188f688f5b21c43d6498192723dba495c53519191e4e3c988529183077c15a827a90cf047c43388c106423da2460c14b042a1dc44b8816102be3bec7b380f900f1219e3918735064d215642a8f5302ce3be242ac15902aa3bf23f3cf611f1e0544788476b8e021b8a1a5c56119b5096e465886682971dcc0a5876b02820d2a0a5c14b0ed61dc412d892b02ae05343f3414b82961dc412d8b91125a1dcc0c281cb0ac22e72422c8c311811dae3b8825b0ed62f7459447ed8f6e03123b5c14b0ee21dcc12d892d0ed63d440c3801d021e1fb240bc939129d1fb679b8161250a3be23b5c89f0ee2096c5c887230e520d045dc876b0fda158c5be47ed8ee2096c5c88bbb0a9215145ce85932635052e3b8877304b624b43f68f67113e4cdc97681851ea63cec00e81a70ee224ac978814b1df91fb60a9877104b624ac0af81650992227c3f3cf391df6013442244c99ea24cdc79b440390c621dc46b435391962152192c30906a50b46336871285971fb495182ce84b71dcc588836708060c943f38f6f05963dac151805d04b6253c043804116221dc43b983690f1e3e7406c847d08ee3dd47bb808501de13241678f6d100609ec45d81d71e690b2e12d894f010e2c4416582d08fcf2c4439a87290ee21dcc044889f266e4bb4018833504f60b4498f4403864a1cd439487710ee62c4420187e7113e0d9c19a82e705ea082c62786df15f6311a3f3c32508062c4439187290ee2180417382f504e6313c7b687e70482082c3b48f7b188e18f462847e78ee23dac1538c1f0be61afc36f81ea8c032c443b9836688072c443b8877318a60b9c1b343558c5218b424086e2864b1cd439487710ee60d5493d860116220c9444f8367066a0bd41058d2f1a4e1b7c57d432584fa09cc30087730ee20d544c189811eda0c947b582a703ba100c13043258e461cd439887750ee21dcc1208f69064a17ac63081f31a491e6e37486de8c0309f4139860104fa09cc44f933714be4c7a1aac27d0e461cd4394877306aa205c46787f5101609cc58887e7113e4cdc52f8335064e0d9c587879b26823ef2587c0890ee606141058b1106ce09f41398a5f266e227c39187310eea1dc449c824105ea069c2f586df011e02dc9a38b0f1eaa07cc76b86bf1db93d561848f5526af053419153478ee233e476f81f305191f9e3c7934712723d9c0b2815f1df63ce43f3804d00e54d1e13e82730c033db43008f6ea4db1d442bf877e86ab1c8c39a877106a60d54184926d064a33e2936c25324da2c3c77d93311e420a0c7b45331809603c4941531b8af63de2936c2530ee62c44587836724da0dbc93bc1651ecd49b613e8f6f05023c841b8890902c23ce2587cb110ee6022499b889f030a297c1b38b0f011e069c49c931e96230afc1588040961f227c99b87230e6a1ca43b8879b05ea0b841938335041633d436f8ced15f71afc05b479b8f363caa52fc7730582010415f836706e230fc4ee490981e64c6a482c15102963cec61f8f1c8f3730fc1b846c98ee20afc23b86fd0dc5161e13982c10e6a1cc439487750ee21dcc12d8587016e0024152926d162a2bec5838b0f1212241452f86bd0d9218c458892af0e1e49dc3cd930b261f227c19a479b82ee1b0407380eb0f354c2e7b686871ee949de3c787230e661f9c03a801d009a012c02792ed09b206945818571146d49b61608587001249b2422c0750fcf03e43f34587908a161c936c21f04563e5a7f7d2771df5307610f8fb68b0f09cc3948735057e1dcc4228335113e3eec3ee82c106ce0dc41b4825b0f1e1dc458a8afb160e242c4828c1d0dce1b8c06c85f30dd2036c0e381cd268e28dc2ca858702ea3de260ec45b08fa11dc2418c1d260203bc7fe8ff30aba3dda60ec1770b123de2422c773057e0d9c12d878f04e61ca43b88733065e211436f86e704261ba422d848108ee120c018851725da3eec9948c1d162a2c1c5828b0d0b0a3fb41de8afe983b1dcc19782c106ce0da4998930b00b608ac7cc8f251f460a8407182d4908b0b041b887290e66188c30b934b0a2e4c3c9988845183a309427382391fdd3076160934b108a4cd439987290a2e1c8c3b486b924da11dc60e8c310b0a308a60ec84504723fbc7ff92f709ce14642d085b3183949b607c87750ee21b8c06c8713003649b29a5c7750ee216bc24187130dc54c3e4848b070ee62bec58a82c106e21ca43998517160a16147b18fc705424d2c7bc8c3f261e3cca9a5c175146e072c2b08b0890a304243c648458472402a12dc27305a20b0402082bf0f1e1cd439487710ee6) (q (ReplayFast.packedGroup 6 0x233615986e30dce1bfc31647d980b20f941df8f37092505ce0408059018a1ecc45d882f06f205cc7d5831d01ae16642ca84dd077e0fa41f287879f6a16ac7d9431d81161ec446487870f5e231c3ec879d010201643b8877304ee09ec13e801f0062075c7cb803d045a005c0fb806f020e0c741f483df1e823ed44668fac82e70de40458059018a1ecc45d882f0ee21dcc3019377078e13742cc80d708ea09ec7e881d726d5025e045808100b2031412e87710ee60ab4623827704f609f401381d702e63c9404b8fe69e4b11fc2cc859501b213d408180ff0b75025e3d888c90f0e1ebc46387a7010201647cf8f2d007a025a0b9c08100b203143d888c90f0e1ebc46387a71e4a00f47d08fb11e4e0de40b94fa180b2180c10d8f3a9e4b1ec446487870f5e231c3d3808100b23e847928379007605ce0b980929fe301641bc8603078e4ddc26e8fc508ea166260ecc1d1fce3f0422e93631fd130761dc846508be3f0c9b18ff28ab31dd43b882b90dc61b9c30a8f2f0e25097639887290ee21dcc12e8559201a4dec9578fed1fe24d6c9a381a902ee3e4449c8fd50012010460e8fb70c62180c59b5347a01a4e3c7db800912720cbc9a3538f855211b4040805903ba4dc4301938f1e754d6e06e80e926b534ce3ba87710ee6121c377870f1a661b146974ff184ba1564806877126f64abc7f6846d1f8e10342ac8fc726f6039c7f882ad1fa94e3e1108fd4a71b18c4693c6031a4d311e1568c46a6e3020402c89391f2206a49b8440d810201643b887730116230415b82731f6e09ec1b3827d0556075c1b48fa5043607f43f487e110e2231c3db87ff018a0b3c0d48fd512723e4204bc097012610340b9c173002d4e2e3b893898d7637ba9c3d37d12723e329c2c939270705947c1537d811a1dc49be538181ea11629bec471020649ee93d842ea66f1dc435e86bf1a5a05d45734bdf8fca0aac1128bde9fe302343b8877301b6039c06e80e91fe209ec01380d908e23f446238f30812f00ec04b4fdf81ca039c99b8f8a92770164112930884bb020402c8771127615649bd808d255e11f42159365085e3fb42188fc706e60df47ef803f07be4df47fe84111e6603749bf829f05660af47ea8fb705020774110825d00de21ec3f8537f811a11f43b8842f00523d1e7a386e2a6fb0afc22f80e90ee21b8c37386e90be6125493c9378a6f715642ad8ff6a54b088416b92a526114dde22e805906f24dda9bcc05926ef0f941e05375a6121f8498c8fa3918e17cc3ff8fa30dbd3cae07380dd1e554d869b080c4a6e7212c24a536b84423cea7f2c7711fc94d9e3c792c4a66f24e47e74fe5811a10bc0148f469e5f1dc43b9808b04f6009c7974f478ee202349b6842a9e5f1dd43b88773011609dc9b380d8953f062406680d1031606347a38fe51e5d24ee54f893b2657055c7b14fa38dd20b5a49dc2bf127611dc3b886e31f460234215842f094a49ee01480d89f4724ec23b87710dce17cc37186fd0e02157454f817701023f3c7fc80e725a6215479a8fc31fce0a84235927a92770afc3ba8771266e023423e842b085e0df422c8373005210c49b292af153e0364079809d01ea026c995936b12763e8c9a88fd0a6d73e7c7e6935184fe161a99bca9f02ae4d4254fc17502ee01643b8877300c62a7c15f8367065e0da47db822526d611dc37186e70dd21c042f993371fa94dae11282bf0ee60d9c02c87750ee23ff4074936f26d63fda9b7cffd010211749b78fc7054e4c129b7cffd08ba102c040816d0eea1dc43b9808b04ee3ba47ea8c4712720b9c7998455034610dc51e4a9f80b21dc43b9855d057e0d9c1978369153e11dc9b486c90dc61b9c9578ff90dd21c042f98fb104523f3c99bc0e705463ce254fc77300c60afc1b3855d02ee02043ba8771153e4cdc9b5c08d08fa10ac21780d90dc60df417c8f9d08b14cde7f9846126e52a7e54f855d02ea05dc9b5933708c24d947f94a9f87722a7c9b4c4770e621ca43b882bf0d921b9c197862c953f05dc0ba855d077211ac9b782bf0eea1dc404081770aba11ac9b9808d08fa10ac217837d08b2018c9b4493b82ea0f9449d8259153d4dce02c8ff301d20cbc7d882a726e307741128814a6df018c3b8936b08ee4d8c7e1808d08560afc371936d894a03629b5c0630eea1dc4804808d08fa10ac217837d057e11649b4c0d901ea3e72804c08102da1dd43b887731f863fcc04582b7118209dc1b380e904f63ec40eb822520123f3c62382ef12720b9c0d18455149616dc521848f14794d9e07b829ca6cb1dcc0458771057209ec01a847d085d4d8e23b87310e521dc404588c105721b8c37386fd0c5924ee04080e907ca24ea9b0c7b310f601ba9afc7710dc63cd47e687011fd14d6e79984111ff93fc67e38f291f8a15742088fc288873fc47c48ffb08c6063422153598f7203129a8cf630aba3d727e5cfd308d23f2a9a3cf6302a23e429a0cf8b02a23d72604c77118114cde7e9855d1f8d4cae7c281511ead4c7e0b292a29f2709040b28f92a637139c7ae531382964c2e9858f7ca5e31a1c20d52a382ae3d4a79ac7711e6949ee11d83eb00b24d423c6c4e70f193fee9af8ff108ca3fea7c7c7af0189201640280c49ed303143d788c70ffe0dac16b4f619f763db40ee8f3a900b201416b4f559fae18547e64f459e8a) (ReplayFast.packedGroup 6 0x1ca41dc87310c621dd47d9870f0c063442212c17302e20ee412e80970b2a1dc43d3879108ca10941ef8f9f011a10bc15f837d0dc63f947ee4425812e05c40b9825d0b32137415f83b90f4e016439887290ee21dcc37186e70dd217cc31686fd1f663f44212836704420f0c1b486c28f4f1cc43948771053e1b8c373862d0dfa3ecc1518fd08f2305cc0b883b904ba025c2cc84dd00b21cc439487710ee60afc1b386e30dce0da437485f30c5a1bf42128fb31fa20f1c11086c3906a0b5c40d8808884b0dcc1bc8d331fe505ce0b8825d012e16542cd859909ba01641f2817300120af43d3417387ca117c0b8825d012e16542cd859909ba020402c8173016e343c3618177018a1e4421246c38e520ee439886311a2634b20b9c3e500b20afc3d341718772097404b85950b32020402c87290e6605c47da86c3127205cc05b8ffb177e0aa469780c51a4e2ebc7f94d278d0e349a697c16d065e0d3a693c379055e019426e80590f621ecc46488bb107e20bc20b83bf078e10c41f583df0be63e4c109801f005a00d49b181030b763f74683c543075d2efe42a85950b321ca43998fc5175f16ac197851282e70abc3b886e30e0205ca361c171055e097404b85951f6a21542cd859909ba020402c845f07ca1e9c05b86c31f8624e41548f8b065e06a44288f5c8d87016404b825d0b3213742ca859b02e20abc1f287a7016e117c04087710ee60de41df882b105e231c45d884b0f6612642498437081e1b0c06281771a0d1b0e42a877105521b0c7948a2b150703d49b147a788be1dc437186e70dd217cc5df41718772025c12e808100b2233405b846d175e34bc0b7882f11761ecc06281a902e224e47c5878785624e1a0b8c3b9012e233405b846d01022ebc697805904ba05bc41788bb0f6603140b88177035220ac46387a702da1dc43b9840b1a4e4d6c047803b012a103c7fa8a830b5e068a0b7c46d0772166426e859500b21e1c1b983791a6605bc7cf83c49a671dc4698c08d085d34be14f82a905563ea47d9808b02062ede3c780d88f0f11b42cc84dd0b2a01641df83c707d2180c3c34baf8772025c46680b708da09742ca859b0b321374040805907ca2ebc2128bb70c0634bc1548939018a06a47c14bb780b2025c12e859909ba16542cd83b9119a02dc1f28baf084a11b439487310c6202045db8d2c9a5f0ee43b8877302de180c046842f1f5200d44824d2d88da34b45dfc3c524f21262212c46d07721dc43d787b3118e22ec425882f09260efc1e2843106e610940b74baf87ca0ee404b88cd016e11b439487310c6209742ca859b0b321374040805906f20efc415882f118e22ec42587b30932124c2078baf176f05dc06282ab27092ebe37487710ee634c435f8d10812f097439887290eea1dc423a847f090602dc04b936b175e3f34387800900821bbc7d7863104422ed65d88bb70d8a2efa5d7c25d08fe025c3d4c93902ca3e2204bc25d090602dc23f84750e621ca43ba8771012e1ea47e8870f001201047d986310c0608845d78bb10d7a2ed23d4c25d08ea025c49c817382ca3e3204bc25d090605cc004825d090611d43ba81730e1e02dc04b82a907ca11ec23f845b010205b402c87310e521dc43b986310f521a1c3c880c502ee34a66888d310d7e34ba3d4c0591f9e3ec40b78221265d1e463d988bb105e1ebc463884b07ca01641bc9377077e180c26e8fab0b261bbc7a0417384ba11ec0b98791065e055c7ae47918f22097424180b7012e0f943d4479182e6097423d879112720cbc9a0479188b6020412e8483016e025c154805902ee03143d988bb105e1ebc463884b07ca0de49bb83bf09ba164c2cd84990d7e4e2a0b9c25d090602dc04b82a907ca11ec23f845b010205b402c80690e621ca431881731a523ec40b782250f2134a612e8483016e1ea63b887730d0e341a0b9c25d090602dc04b82a908b6020402c8177018a1ecc45d87e51a3a4e1204bc25d0906025c004825d090611d43ba80970e1e0f9405b847b08fe116c06b80d102da1cc439487710ee618c43d4827704fa05cc0bb8d111a27180c6998faa9a231dcc6968d2882e7343c040805902e63f3c7d882210dde1b02687c2a505563eaa3d4c05900d23ef47d482210c064d4a04bc09710aa0cbc0ab8f56812f097424180b708f611fc23a845b01ae034404080590e621ca431887a91a22343c04b8c471f5224e41558ff125264d7204bc097127206a47914d0f8eea023c21b84551a1d34463b887731f8605bc13b8d2d06ce0bbc6944d0f8ee21dcc3d5cd111a261b1468747a984ba116c040817702ea1eac3d48097188e24e43ecc1651f09025e12e8483016e11ec22d8f29012e3c9a3d5c25d090602dc23d845b1f863ec404bc2ab012d1ea601d8379086e02543d587a911762324417884d0fb14dae23a847f1fd14d8e03282af01b13e5679885af1e45349e1dc87310e521dc43b988cd0c624d8c2d78f8b1f2a3e0c3438d26a6c73fcc80086871fe93e1e7c385af1fa14d6e9a385af1f0a311c79153479e62311c7e248cd8e621ca43b888cc9feb0ee439887290ee21dcc9c68fb29fcf1dd43b8848708c6302479bc2bd1e6e1b8a7dac08d0ee210bc1be802908561dd4157937d270203627d6c2bd1e693e863de8f5e9f3f0fa41f28ff50b563fca7a0c59b09313cde37386170e25))) (q (ReplayFast.packedGroup 6 0x3f1c7e18f5706f22e9c27387c7189e0efa3cdc3e50772121c17880970e621ca43ba879b0e1e18c449d80b71a1e1bbc6154d0f8ee23ae475886c51d5530ae02c8fab1f363444301821b26312e4e3778237172524ee68781ea8f37035c1f282f100b21dc43b984830f3602fc0d88fb71faa0d9c11083690f424dd47e347a181ae03443b8877304f609dc0eb827d17e11e6e24182f1010201643cd8fb71faa088415180c525fe344a3cdc2f10f36094c3d087dd10570a9c7d547a18f36035c3b9836706d211f4178808100b203143d988bb0fca3444212893b1f6110960408059018a1ecc45d882f0f62232441f87af118e212c1f280970ee20de49bb841b077e17cc26e86df262e1ba412b84990b3610923cdc77301ae0d9c1b4847d01a20f94178808100b21dc4615827b04ee00c413e8d131a420a8c7d88f97007a08b4037879d0f42231c45d882b10064ddc16c85f30f35348606a82f100b23eac7e78f9b06f200f410d806f0f3a231c41583bf09ba139c0a48f589a271dc406b80d10ee60f941b38369185609dc13e847d00b203143d988bb105e1f946889317260217cc11093771f6134460688fab1f36086c9814c2b80b21dc47de8fa90546088406281711f461eba5d7c47709023fa2428c48308ee3ff2178c2f112720cbc98f47e78902055c7ad47d986f24bc2009c3bf00260de40a28f5c8f7b3ad474c857f1ce110963b98d211a3615fc68c42f18e6a1ca419a87d908b60bc421288cd036e2142212c2b1016e310423684690f7a4df47fd81b71fed0bc622d848708be109417847d985621e3c04b87710fb22ebc3f38fb302064df43b580d91f6202dc04589df0d0e3ea23f3cbaf0fb20ac43c787290e6a0cd449c80970e621f9c05b8c2b03522cdc7c685990a0e040c7c4863101b2180c4ed4c2b812e1f643f38c2b016d1f9e3b982b106ce1dc43f34baf8fb21dcc15883671272025c3b88487084a16dc5d78f831f6e168c74f8e9913ae4d9c3718e9b0d7a02da5d7c939166e1dcc1588367012e1dc45d780b70fcf1b8c9b382f5044a247a3ecc9390fce1f640d48b3708ea3e323f3c0d105621e3c49c87e70fb206a459b8f251f111f663ec80b712724e0c615c08100b20aac06287b311761f940b28bb4975f0aac0408059018a1ecc45d87e5176a121c49c85b7175e4dc4206c40d1f8d2ed649c8059044a07f40ec8f80975f020402c82ab018a1ebc463884b012e1dc42d18e9f1d321b1435e8c4900da3b723f3c7d9016e24e402c83e50fce02fc0d48f830c06089498c82028fcf1f6405b89392706020402c82ab0c06089462447d981a20ac43b983671272025c040816d00b21dc4241847709022cdc3ec8fb31f1a3fa411287e718920a9c9a38fc5011e063413b81a305ce29023ecc93909062cdc23b85b7090203443b982b106ce025c3b887d91fda3ebc7c485a3044a346c74c8b8b05ce09dc61382571f812cde0d881a91f211f6649c9383090624e43ec81651f212a7e15393088fb311dc49c84830b6e11f4068877305620d9c04b8081166e0a9c5d787d91f1640242d18a9f044a0b9c5c547d986f21f649bb4baf8ee21dcc2f985f90dbe1bfc17782771f911f6649c8097010220b4464883f082a10dc3ec8c4702ca3c8a59bc3e500b203143d787b3118e22ec425882f0fca2cdc9bc801504092cde35c893905621dc42f985f90dbe3b5c3748edc8ed71dc4159876a8887116c2ca809702da3fec7f4841124d216bc2d581a31fb6110c7f583f51535214622d8771119a0acc37192af0e023ff42338ff2906b040c3c847e78ee217cc2fc86df0dfe3ffa3d3c8c9107d1e4604582ad01b110ae046842a85e31dc4230845d1e89097607a80d882e3016406287af118e1e7403780051e7505be17880d8812f097404b80db01ca039c06e80e91f0e3e541588939010e3e3423a8bb6812f09743b88773012e1e440b782bb00120d9c373861726960dc20b7c79102e205bc12e80970b2a16640348939065e1e9c2d587e68f4f3fa427a85ba8f2305c40b7825d012e16542bb87a710a22cdc2d785ab0f2220d259bc0810ee23ecc7e88fe91f42088495781af1fe611a47df8ee91f8921460b7825d012e16542cc87350e5224e421285ab066a141c41acf8902ce3faa3d3c17102de097404b85950b3202dc3d387a91f663f4415181728f5302dc15f877318560d9a3d3c771119a0acc49c84f50dc61c042dd417182de025c0b887a70012025c12e85990b2a05bc0b887a7016e118c42a848709ba020449c832f1a5e16ec27a8fc11eb60aa442847a7890e1dd43b882bd1f5a1b8c37386170f521c4a0b8c48702de097404b8171016e109402086c30f2306dc96946c3890e1dd438787310e521dc47d78fcd0c6208843778bb4884b16542cc87350e5224e42dd84f7066905c6243816f012e09743ba877102e2109414f86e30dce1c4c31986151eaa0a8c7d7442584ba025c0b8848702de05ce02c87750ee21dcc15f83670dc61b9c1b486e90e2617cc31986151eaa3ebc1108f3882e3121c2ca8599119a13d449c85ba82df025c0b8816f00120ee412e85950b321ca43ba87710e660af437186e70c2e1c4c2d593690a2505be0b981710772025c12e808100b21cc43948773084a02dc318846d02de343c41788bb0f6603140d481771f0e010436185af1f06180c1108b368d87) (q (ReplayFast.packedGroup 6 0x2fc3b88773057e11f41b386e306d21ba43db41878ab2061a264c0dd0026052c94986872599110e44f80dd088605440d98f9088873d4c0d68f62830f109406e80b1017e004c02c87710ee63dac7b78221030e022c13982b704f609f41b381d724fd061e11080131eea037405880bf0ee21dcc05a8f6d057e0d9c1b487b7261a1ba43f486e30dbe21c423b84810be620cc7bb93771ee5057624188cc81bb110c06e818702ba0bc6178800882bb057422180dd0ed6061a06ec0e501d21b743c380dc830f156422184250ee24abc00980590e621ca47b58f731ede08841518187016e0104318846d0c063d844938ee88887110c0ab832f00260584264415d927205723b5c32f0026055c7a844438e6a1ca4221930f0dbb039c072801313023d9a221c7350e52110c98780131ed60a8c7b7893924ed110e2218559913e4b4a221c42500263dbc7ba8f6b0886119c234845d1ef21ea47bb44438442004c7ba808500b2031477487b325ea3db2212c0130e6a1ca449c8335113e49da206c4830b5e109218ec6ef09290bc6032877108fa0af47a38424830f1dc4957801300b211f49b28d3300660df49768f711ede3dcc7b58fbb1eda00fc1ef80e7044201bc3ce88c70f5e1f84062807108be17cc2fc8f770dba1bf47bd41738b5a144a06ec0e501ce4a3c79540b38ee602ca05ac013262502ce04487c5030e009408780d901ea03fc0d34097929a1e72035c4770ed5004e3b880970026036c07380e901663cac7e8808708223f7c05a80b700821e6c7e684730f623ef4343806b172102d615f8477176d02ce00980e901ba039405a80b301b6025c04082b112721e1c7c68f8b1e46021c623878f01b23e1423984771f1202dc3ec884111761f945da8f83065e4a8a035c06b1b9d04263018ea88027025c178810908b6030c00980b7001201042ac844308da21bc3d88fcb04421032009c10908b6004c178809700d21dc43b986b9057e0d9c37386e306d21ba40b9831d0d924dfc3ca806504160dc408085af01b21e3499a891e8f2b030c3d4878d0f6e1e547db47b780b24a923c6cfcf08ce3f5218ec2f1002604240b9877108b60afc37186e70182025c04087750ee63f4421287131f6619b411092fb1666095c5c84173857e1ae422d8173063a1e349bf8fc308ce1ea47e3444382123104009877120023ff4236846908864abc7f945599e7e3f6218ec45b26ca156460e41739fa23ef415c8f2e82130bc404b8173021202dc004804112760c7411b840d80b201a439887290ee21dcc5998b9717221b1412b86870d7a2e3c4a192af0c610c761788109001224ec02080b702e6004c04b808102da016439887290ee21e3418e87b11f5208845cb8b910d8a2e3c31883b91fa63b949908c48863b004c0b9878d05e20424004893b016e020402c8475063a03140d8840c863b1dcc06b836706d2004c0b9878d08e60bc40848009127602dc3d988bb0f6e1e8418e8fae8f43016411087a08f6f2f7c7d4478d9f8a0adc3e0410982e6004c178809700d21dc43b982bf06ce1f1c15087b7021211dc36486e70f1a01941058371266a247c08080d88f1b1dc415f82f100261dcc0b987c705421edc08484770dc61ba4364836706d21ae404080590f523ee47db823b03622012084c0811f660cbc2128f5f175e214408481af0f191ede0b987c705421dcc15f836706d2004c04080590ee2088498487e90fc221c446387b70ffe031416b81b10dd2214437147c7857e05cc00982f100b21f0423b86c926fe1ec47e487dd1e6a0cbc5df8fc107d61f1a3eec17305e2004c15f87c108ee1ec43648fc904761dc437385f326fe3f0c35c808102da016439887291f521ea431687dd18923b9499447c18ee60d9c1b480590ee23f1404588c104e609ec7d9827d03ae08841518bf08d8730dc687431d81ae11c418e83791f6105ce00982f1012e1dc47e881731fb200240208fab0f363f3436184730f623ef4343822517211ec615b8f2e8f3700247d580411fb21cc439483b90c0618c45c7821b1f3505ce00982f11fa2020402c87710d7211dc36482bf1fae3cbc3738fbd0be605cc9af8fab0f5208a41538c571fa905ce1dc936902ae3d62009c2f1090e004c22d80c308be118c22e8c091fce05ca361c7711e3d004e24382f1012e1dd43cd870f001207ac0208b9300260bc43cd800903d60104361893b090e1dd4387808102da01647d587b1018a06c499181b71fa91ec602c87710ee61ec43d988c9117620fc3f287c11f7a022c15b827b1f36075c10d81fc8f831dc49578fcf012e020434384191d6212346e7479b8026121c178879b084a0cbc3f3479b85e21e6c3e081730fba0a8c2ac8fae8f83020402c848309023ebc7f68221054606c477480c525fe3f023cdcfcd090215647d6817310563ef2009c48705e2025c39887290eea1dc41dc80130e1e00240f586310f36343c7d5860314ba3aa23cdc6ef1a1d004e00983e50772121c1788097084a0afc9748b59046e08947d544258eea1dc479b401385e21e6c009800884b312642b5849480271e6c2418013065e4c9a009c47d09061e6c42a80d707ca0ee4178809700b21ca43b887730e660d9c1b4832f0a2e1f1c00982a1174e39c412c8d1880270f94178808100b203143d988bb105e1f040098ba72656109498d4ba79faa139c7ac47c78772) (ReplayFast.packedGroup 6 0x214a437c871114121ae438888e8fbf21c43ef48279192209a3edc8c90fb51c7e45c871e90a322dc38f47bb916a1c7a3c5c8b10e3d15d6435857482171eec08540178f16005a3c1c783002d211e02e8a9e907f03c40258bea905f1d5c973482b81164ae2402c08b25751fee03392668fdf03f49374427811a109a057c087015d02ae04380aa8bd71d042f54429811a10a2216c08d08591a6e3b8869a84270194109427b811609ea138c08b04e109d6045827484ef022c13b47e98116499213cc08b04f1135e3a184d68d3f1dc434f43d180ce0f4203cc06100f102a604380a8814f021c05340ad810e02b20a4c063029117a63a085e88be31d042f845ed8e8217b22f7c7410bdd136e3a184da89ab1d0c26a44d98e86136234ec7710d391a863b886a08d331dc434c43278e8a0c9a3b4c73f0ed11db639f876c830702240c14181811206021e9c06707a50f5603383d4879f019c1e74071881601c23cdc08b0f351d9e3aa87668fcf1d1494c47e587064a523f0c04f25091f760098f188fb3004c78947d580263c423e3c0131e1d1f060098f0c8f73004c78547b780263c223dac0131e0d1ece0098f048f63004c78147af80263c023d6c0131df91ea60098ef88f2b004c77b476b80263bd2391c0131df513260098f1682bb06740ae4443857e201a165c2cb04bd1046358877887af174c01b41eb8d4e1de20dbc8ad0ff5057607980870152497c0534109821206340c590d88213442c0c7914881bb4c443f740c580ce0f5a038c7350e524c3c03840b583d6219a03ac57f183501c615887730f1e0d9c06e80fb00e2022c139879b05ce01d2038c0dd0ee60ac43948735066a0d9c3c789390e6203140d180b510ce01c40db815d0c6202dc0f582f5021107ae3b8841103d61dc40ba8af3266e2bba0f5c7710ee634a2084c867034603ec3b8933f2666156c567407190ce1dcc158836702120ac439887290ee2085417a824500e218a405b81eb0aba104675a8d0f0d7e3aa20f5cfb71f8e3ccc7d2900b054e0a0c2fb8c1e821324e40d180fb0f1e1c8c39a8771267e0c9c9998a75067a2922062c7290e6a0cd43c78411056203ec025877325c60d9a05ac7290e6a0cd43c7893905621cc43ba81a3018a06dc0ae8631016e02d43438fa91f0a3ca47e0818d0c0623e45668355081e115455640c59272068c06e80fb0ee60ac41b3878f0eea03147b38f791eda02d4790806b08aa3ddc2db85a3086e343455482572666300c173933e818b24e40d180dd01f61dcc15883670f1e1dc406280d102123e447c2855d0d0e23cc0f593330dc60bd499f4109834603ec3b981090aba23cc4bf818d26663ca499f825705ce24f2084c0d10ee23f1c22187af1e65031649c8b3701ba03ec3c782b1010a036422d81091f063e447c28f2300ba0a9c2ae868703d601ac240876b1f1a3e24062843706f21ee420a81879036211a084c0dd0ee60ac439483670f1e1cc4084818705ea09140388629016e343c35e84c8830f1e3c06e80fb1272068c3ba8773030e4cfc9998a7f04ae0a6c52b41879f523ca40c68a4104323e62084c2b101f6036422d8939166e1dcc1b380850aba103c7db8fc708863ccc02e82a700d6063406f8c2126de00e40c340dd8ee60ac41b3878f1272004c77d8efd1e0603740458c4704e63c040d18ef50f5a0b9c17782ed0432063406c8a4f1482292c7f786bd09063c6206ec0131e06017477d89391dfa06a43b982b106ce1e3c0428f05054e1ea43d6808701ea1e5406c80b708b603741aa8f2501663c2c0628a0f1a39037605b80131e0624e415887310e521dc47f780dd081a3c2c318810881bb004c7898efd0ee23c3c2db80dc8f5b24e40098efd1df60ac43ba877103463bd43d6818d1fde23ec1aa8f0f08aa10dc55747a980263c1477d8efd03521dc43d48687010e034478c81a31dea1ebe371818d05de1f5447047ad80263bf4433877103463bd40c68ace8f53004c7818f05054e1a1c3ca8f188f430a8c070930905021eb2221c4431f8d1e6e3b88773120901c63b880708f2b021402e80130ee21dcc159806b1e1e02cc22e80c50f6622ec3f28795040a075c0ee827b1e091e5615980130ee217cc36f86e70dfe120478b85f91e151e365e58c3106762f9a3c3c45d08d240023b5c76b1f1a038c791476b81da037c79846dd809e49aa2fdc2b90dcd156614280e12601132635d8eae88871a1c806442f8c7e4ada212c7b5018910460788c4c80eb007c03a440d820611cc06c435582060bc623a80d8830f085403a414b848a01d206ec5a31d3102d698588668167004c77e80ed1e1d01ee027824500f501ce06c801b00e501c61aa86de8027037400982bb065e01c405a8939069e110c23d80b2816b01c4178801280e3004c3b982bb06ce215403880b506e230fc4a7814b13ba161a0a5c013016a00240388089057601943e2877306ce0dc40e380d909060cbc06e8f5903663f5205ac07100260aec1978855127202cc2648443090602da038c013065e215406e834f265202d449c840c802715640c3808d084a037405880bf00261dc43b98f6b1ede01c47b682b706ce09ec1b480350f4210ba038c42500263dbc7b582210ee2061c9578f730816037406080b1017e052c02c87310e521b7405b80410c6217ec59d8b0d00e2253c98c841107ca3dda36ec0dd0162))))) (q (q (q (ReplayFast.packedGroup 6 0x249e12d8a1b0e7e287c042807f01063cec3b686710cea285449382c505121fd44478f851e693cee4d0880f0e5a1ca426a896f9e7e2702424c25b12de286a407c8491eb627041d28a01101e250435a838f04b6286c39f877912df1dc43948a110eda170479d863311ef177446ec87d112d203e42488f71eba01541c7811f11ba01f41d2839f1402203c4b7812d006e0c3c956480f80fe020c0f9828b0ff2203c43e83230e361782424cf55136d10fe3558712876f123479d8849087d0eb61d68021076d3e5e07b80aa9f17014c223837d075d3e2639585ea9e8b19c43b748f791ee3d7279fc56f136e3d1435686a71e7e1ac450a8a11112e28042e0887d0c963de61cb85dc9e6b1a347d149cf8eae4b4247bc4d70e5a096c9688a1a84b723dc79a89c104b6146426b84bb134214a44e74f359f12096e7cb8a0104b622fc50f87491ef1096e7cb8a01112a3e2c12d88951e6a1dc47a2c9d90ac63d1212dcf9714022854324889504b6498447b8a1f0e921d8403f8fa713e215a44e08fa909b2135c1c785190ad617743b289b70b7a231479f8797134219e424886f30d721a64223844122313e9e7cb8a01142a192412d926111ee287c04080851eb627047d484d909ae0e3c2a185dd139e1c647d389d89f53287c0408085096612ec4ec89cf1f4f16142af4f9791ee3e5c45f8f55136e3e9c44a8f851e8d3e9e7d389d9074a3e927c2ca1f010a020c35586a51f0a28527d3c73309b23d727d2c56313813e8e5088fa18ee21de27cfc3a509b13e7612485c7057a1b9a7cdc75f0a2d3e6617a870c9f2f287c3a489a10a821d943198655142a1aac7cac5eb0e823e4e39887789f2312ec26b4f8f911e1fd247bc8f713b13de67bc87649f1b0e942f74f8b9e76284247bc5670ac623da7c4c535134123de47b89c09f0f1d143bc4f8594221a3635e868c9f07171c34c4f798c9e2682424c88f109123de7bc88f69f03172c01b4f7982660d044b74f7785ea0dc27b8c2b706cd3dbe413884c9ecf1d042084f65871e17727b1c13109b13d862e585c9006d05be16f816e9ebf3d642db4f5d93823d6e2b189d89eb3072406c4f5782660c9a7aac56513b13d4e17783709ea319c43b44f478e821de27a2d2e113813d06177870e9e7f1a9c3588a1114023cee04280831e653ce609992d89e6f211444b4f35810a020c35586a314022844799c5c10d1d3cc60f9896e9e5f04cc26b4f2b8d521de2794c05d10664d3c98a9355001a07fa793c08508d221da792c08701e60362791d2bf01b2021c0d14f2180a602a22fec42b0bfa34c278fc3c1012f025c0374f1982020bc278bc5cd0d31012e02580a89e2704540c04f118d6a115a787c6eb0bea1b2a786c2fb06021bfc1264f0b856230fc17f407b81f601ea784c3f90ec6198a5efc6a517bd0b2613f81db05913c1e17f80d709593c163ce806e8c431c843bc43d78baa0f5a30ec61d0c421cf21c3c50702910e161c383850e793c0e62783be9e0311cc1e84efd8976135249ec29312793bee24083d0977f2efc1004ef986164ab277bc7050ef13bd63d2885309313ba6353869e9dcb1ba436547018e0242ca76ec01b17d53b5e2e385e89a5f006c9414d2d854e07740418f649a530acc37f82fe9a4f08545f54d2180c60362383c7070ef1347614987789a330d9c689c31306bd3446357829a9a1f0ac41aa4c57827204fc08892ac989b173434f4c4981f64a0a623c6d101b1310626e8148987f1ab43bc4c3780c6110a615c5f307a130860ff80150781307e2418a48983b0dec1e74c0986660cac39e4bf7854617dc37686ca97e30afc9454bdf8b8e1a7a5dfd34d07892ede2e6862c976b1a8c34f4baf88fe0f3a5d3c6e90cf92e4e28383ce972311cc2554b8f8e061de25acc37b09ea0f3a59dc37b075d2cde01a83b095e721dc9ac879d189e01bc00383be95df1cfc3bc4a9f854617dc37692a703fd29762738144949721dc9b94a49857e1b92507c4dd0b2127761bd80c4930321ec037494386ea0f0249ec44d015524ee15f890589020362164c2a10592097a431c2bf01b12146431885091f30dec1d848e181ee112c05542cb810609fc0ed82ca919f0e041bf873c919b040425548cb97b6211a0aec05102b923269a683c085970a8416548c780fe4d123d0c07f0f41156603f85589187017479d48c180ba312245dc04d250522e602f9318916f118476e48b588ce3e9a458c06717ed22b631992a88297019c0a5440d80ce1032451c45f26f122861538c1e9137004c7f7489981963e72449c3fb253d01be02c806e82f302040bc41fd80ba07f212fc08304bd05ee040817a82fb02040be43c380be0f0a1e0c05f0781024e03f8092882f021420b43bf80be0efa1e3c05f078d0f1602f83c484030174100420580ba08120ffc05d03fd080e02e8202828b016c0a24415810a105220cc0850831025603f809484c3020c130441b810a106a444c8c31111217e461885e90fb230c43e47f791961fda00bc8bb002d21de4638f8e8f07231c3c1483d918e226a412c8c71079042e412810a904720944114813904a204a3fec8250ff921d643b887490c721dc431485990ee216241dc877107522464568898911722b44454839915a20e243fc8ad10fd1e2e467878a911f233c4494885919e221240dc81b114521ce40d889090e3206c43948539036) (ReplayFast.packedGroup 6 0x230a511c2a7144540b606a80c9089240b425648018fb620029bdc6af0ef14de610b931ea35f0a041429070a167134c85991aea6a34d443d950b389a64dd2038c0710f81408e859843920454dd6014801907661ac41d751cba3960f948e6522fa45e0fec1fe9236a45f48bc1ff9230a6e70f7485053718b8a17aa8d7c02500323e1c09e51098d061a042e285ee8c5f034c06487050d061acc17f462b8c5e1cac31550fb8356431a38ec71d235e063c884471d8326062c87d47178e3a1c5c2744f9f89763e7a9b4c7490ef5415635a80a508b140b601480190d5a1aac1d85017a02e40b4808818d2055405e9b49017031e41529b4c193031640529b3c1f30bc53c7e00a80051e3d4ca625a92daa343468439f806700c60184012801926824d743c79369027a4ca43bc936726d605849b883d9029a412a9b8c06300c20534824536b80ce4dac9b7c3e507e2458a9b5c06700c240ce81a83d920654d1e0318061268d4da696b91a101aa15142cb9369132e15844c95369a6be018c03083e507b2414c852814d09a640f29b3c0290032179c1d9535f80ce018c03090af02ae46729aec75926694d6e3ab935380ce018c25d8512a68b07448a550bf80ce018c03090bf20a61384857504582b641128d0d34523414d1e166934702be4d2e0a99028a68f018c1668061223f41140a6902c859b05940b08157223d081610282cd02894d1606a8594a34301843ec873f23421de49a1c0d5019212bc35684aaa343018c03091a102ae42e29a0c7590ed14cfe41188d8a66f1ac47c3533580ca018c1858334a303018c0309181209e054c833518182ca055c8c0532f8b8a18b2995c065265608dc11891d4a65701940309081045641ba994c98f0ad2265a428c75310a24b6a48cc56912314c9e0ec932390664c541005321848a01e298fc2a311854c6e45c81fea63313ec0a4531786ea0f6c1df531383b24c4615581fea61f124c4c0c981109d4c360278076873711742198415073620a64148840a6174a5c1e85309819a0752981c6d90b9a189a97fc2b503be0a4441586a305fd4bee1be8426820f041c0c7817aa5eb15740be52f180b606cc3f652e981e6066405352e7854e0812971c34306722cb2969c3ab0bdd4aee0e692baa59b068c0d3810f25d54afe23e8691071610a27afc4a31ebd4aee25185b6a573102c34448ef91de04840928aba91df29c40918cac91c74ae4471812511dd4ae6091812112b94aa6031814900560362953c065042600b406c52a5917e4a8e93085dca53f1dcc3bc52998e961d9294ac4bb0ebe1cf2949c397251f17042ee528b872a193c2ee527f8ee202dc36fc2bf0dbd49de3a48764a4df068c0d080510155499e3af850ca4cb1af447bc5c111ee1a22188c311025a0c9a92dc12b034d46ae2e08879111e1a228a4c6bb0b861a228a1c6b5014a0a62898c1ef05860a32626c08d0116313288cc5d90cf9443616086f4a2171acc3bc510590fa22a287bca1d0c8224d2877c08701161acc14d50eb810e022c1738294a01b27ec2b089e8a01312343795001a00243bc21990eaa00310dc21c91949fff1d543b44ffd85fe0dc24e7c547139d3fee92c877c9fe302340458bdf010e00bc00d86a71fe13fde34f86a10d461b927fac6b90ef93fce39c92ac9fbf1ab47ef4ff18766115a7f7c5730ace26c27f6c87f10213f3e043808b05de3f3a7f5c6870de93f6e04380891fb53fa62a18f909fcf44fc0c690cc9fcb3f940f681f312493f9648781ef12d53f7e0468087094211527eec5c10bbd3f2e0458fcb1fba06340c791429fbb3f2c043808b21a2062c8824fdb8396068a7ecc64d0bbd3f5635c85c11fa7095c34548f191e2048c090895e91e3239409288f09fa3183439e4bd9810e2f627e7c6af05313f3632589a89f97021c045808921ee46ac0c991309f8f12bc22a4fc5810e02240d14fc3831e44327e0c2b503be084a7dfc6ab0ef13ef602980aa9f772de45b3839516ad07960f281e70e793ee639e81e706bd1e0e02e81d90f053ede23483790c060f1a7dac08508ce21da0fbc21b03b207da7d9c74f0ef9111622287789f6303fc06c4faf89020f527d6c70908e612b27d5c64f0c9237927d4c63d0c8618dc6ef4f2f8a8612ec79745e18b8217827d3cf5101b202241af4fa5886e10cc86a4fa38dea3e163cb88c482b343740ac90c69ebb1a8435384269eb7040407990da812f117c1f2809707893d5634382c89ea3022c15b80d88237046c9754f3f8b9e3cee3ae873c9307033406586e281bb0a8416780dd13053cd615081db04fe097a798c46d0bea0f0250fd34305a5286e06b80cd0426285600f8bea94231bbc16b4a0189ea27c623f83d4901f11e440749d986ba2012182c29301ea02aa17ec30501960bf24e0d25b0efd26de05281a693430dc468785ba92df16fc2ef4941910a21e2493c6510ec904fe3ac8f50827704fc00e813a876f1af43be425b84b60eda434c7370bd1096e4ec825b0ac227c212dc25b143627642a48fa490931a8c3bc480f87060f421dbc3b710d225021dbc80f04b6286c39f83b714021acc3bc8f5b0e6613544e043b79342096c50d873f010a01fc42487790d6a1abc35489b7142a28441ca83b690d326844078927140221244b7807f0106135439d8fa910d206dc9568f310515212640789a10e66212426a83971381)) (q (ReplayFast.packedGroup 6 0x1c3aa62c4a10b6d530e9628370a9631d64a5854c1894216caa5fc4a10e15526ea4d8c7ca97b193c9495325a64a2f5aa5dc573192952e619d83611ac552de19d8a90a96b19c438554b38cca4f02a58c6770ed152be2e186c50d1152b67fa870aa9571cfc94f54a987160df42f754a7875e17baa52d4a5294e2a8c2b58ab8a94f15b42b98df8a94b15bc2b485711551528e56085731c05528631b9298a93f0cfc5a3547f867651faa4ec2eb052d526e3628c74a9331774a4bd26324ed52563a68d76a9270e2c2eb53eda7da32c2a48c55524cd2d3619d8b4ca91f0944025829ca91b0cdc5b8548b867e2cfaa44c5c50cca17aaa02c4712809521e3b983131e7d52165938b2f1652520e3628fb2a90311f4373547f866e2e82a3ec2ef052d51ee23884aea8f31d5431854778cb6190c5d254758eb618c2a39c70f05d619faa38c743253d51be046925709aa135c1be812b006d48ee7598eef1d1a3bc46f6923b1dcd51b68a48f37286d51ae324864f191d502e698847108b14fa60468037026e4fa26d0d40b1b4151a619c8da0a8cf15fc7364f63874e3d8aa32c89710fa4a3aa31c2ad04f551860e592cca8bf00cc010813ca4771afc91d545d868a2c72a2dc33b067e2d4aa2cd29919e5515e19d8d84a8ab05b40d154538672369aa28c64b1a7951260149448a89f50b466f544d911e2292a25c20b0c55512606a8d309e8f1dcc7a3544782de1c3aa22c75b0a19510e19d8d5aa8830864304543f90b22202a1ec7290ef150ee0f385eaa84350846545439867635faa1bc63d253150d632a8764a8671afc31e92f6830704540c154318c921bd2a17c47d0dc550b62b08cd2a85719d42f85429914e1bcaa13c4910de55096173829ca477161491d54238e9e1afc3bd54218ac232aa7ecc5c11fb1507e28c92d6a83b507472f523b877a48eaa0ec6bf1cad506e35e86c51bc93b1e35e86c51d8d506635e86c51cb1505e35e86c519dd505601b831b115b130c39e4893915a224a73dc5851cf5504e0868334a823130c0a38f9aa81f1b1497b540d81de292aa05c33706762ee2a04c33b1ac54db625085fc84cb099404682ef280e34c4014837d28124db422c540985de501c046809d01b1501e24e940588fa1c3a7afc2b71ebe3d42a01c2ed0539397635d8e5ca8030ef430353ff8d7a19249794deba4ee1d943a68cc69bc7378c6f553fd8a324b429fdc6bd25ed4fe619d8d70a7ef224446a877ca7eb0ea42f753eda7da358a9f9c2c105394fc619d8d86a7df17e497953ed867639829f5cf3725312d3619f8b4c8a63192c94941c183be0ad413d4127824e07048a5451b8a5e14c428d8dc8a7c3452c8b985a322ed4ece15c86e2a71314bc2988c90a61f03a498748c781c2231a3d0c05d0f414e163a79384a7031dd40ae439b86ee0e6a508c0ef1421025e0748096980b03ac6024f0f88da3c3a54fc223153d4dce07e88baa6cb121c9c4426d8d5209b297ac3eb26e548969c09224a5c706c497a5295868e4b8a7d6c743252907de01e81f69f5718dc7d54f7d82063eb27bac2b11f6122de07688b6916b017c45a4f7388ba4eca7b6c63512dd24f607b893c829703ec0a5489981ea22627b5c0810ee202147ba92af1ee6020c7b688551ed64d947be87310e524f827c1c6a51f054e8e30893a2a6b715149ad47e9856a1fa29f4c37d09b14f9e1d884d4a7cb180c98d53e389060ae406c53e18c0618c412d4b5988fe2d629efc1f305154f7633387689fb307c47ec53db85820dc29ecc7510ef54f5e3378ffea7ab229c37a53d38c7607bc4b753d18e7218b29e7c5c70d4a17aa7aecf5d0d354f3639d8334a79703dc056531b9e3e4c6a973c1d9043207f28d9c1dd25cd43fe2b185710ade2a9a7e1d0ff1f8646ca9e4c2cd20a2053481d53c78ea61d343a88eec82c7058c81453bd8c964ef29e2c75f0eba0f4a9e1c64b0c7e195476d538987ca488a6f4cde3271237a26f1c6bf0d7a378a9e0c75d0b8a189a917d22f0c7a195c5af522f96ca19046f348ada45e22b29bfc3470682319a449d22f2176224c860522fa6fe48ba9dfd3bd1bc2195c5ae53bd8cb219545d54b5587320e5c5aa53bb8c6a192c3248de69f5337847d48ddc988b13fc62240f18bc6441437a404b81e2012a9dcc73d119e4ede2e88036a5e71d24979877aa76b0dec3fd53b386ee10cc20a53b18c2a3bea9d7cf590b1e0522415c1df10554eb607c8078a75701241f785db07394ea623d859494b71a9c2e984210d3128de51b93a914a207c452d53a983da07bc5384a37946e29140f98a38a74f0bec3578302a74b03fc9bdc2fb26f60c0a136c26d052d4e8e39587250e621cdc12092e5055e084a9d0c7db0fc544a602980a6900340ec0ab9128808f08ac0238801059d4e7e2908527273b14b4727539b809e4a0a9ccc0fb26414e3e03c8077019a00841e753118c064c429bcc063271e0f7c1f29194a44f07649bc50ff8326062c87f5223a4460fc41fb9230a447488c1fe9226a72f17a49cac73709b14e4e2aa93918aa612ec26c5067a0c6419c1ec9064a71f018c0309049271b0f64827537387c64dca9c5cf850de54e1e35886788e0703540648703095a1ac434144978f26125a9c2c6bf0c0d4e0e35f8fb2a44b4e0c91283ff244d4e0e1fa83f7246d4e061ef83eb07d248b29bfc3e907ca0fac920537d83ba) (q (ReplayFast.packedGroup 6 0x300a40fc6bd0ea21df238ac6bd0d121c543be47f9858e1fe440f828d011e069c0da836caaa75544a9f55098e825422aa8c5690ac238faa9fd4f91c9554ce3b9803706324ee2a97c3bd27095466a3395191d3154b61be842caa33159470d55098d624a7aa76c051014d0d2e1a58ccea8cf15ac2b08e0ea89315b4a8453e98ae6327a1c4c7732a65099613283892a5a54628e6c57b28cd34662b585611c1510ae0f981f116110e2613287430ee651248e694ed0b6e54b4215842d01ae00d4019802107120df4a9f8d1927d147368e6952f1c3d553e19c8d829c3f553c2b285611c3d553e74e856b1c25552e38d8322aa831d742e8873caa473a942b08ec0aa3716142bd8e7ea96752bc74e856715bd52be2b0856d15a551be1a38d52a7d7326c2b28cc8a39b0d84a97842d06fa0e2401a842b08e2035c13287430ee6546caa0952f085a0df41c48021006a10ac23880cd289209943a1840b295e550ca37851903aa47349f594872a99473663e8ca519c2070c649839509164732a57c265255e5504a97842b08fa10b41c4837d08163854aa284d52966552ca578f372a4555361a38c74aa631cdc3969530aa9733642b08cccaa9333542b08ce0aa8f0d7c15b8274aa8b332c2b08cd6aa87550c53785671991550e2b0856d14d955061b09540aa7f053c9f44e15aa7e15842b58e14aa8354bc216837d071200d4215847101ae09943a187732a82546e2db951b1a3313640cb87790d5e09d468c5541aa5e0cec6a9553f9c42159474f4d53aa7a354c2b28d78aa7b15842b58d50aa7734f4a9cc64f0a76177ca9bd2630ec92c1e0f98b06aa6b2a342b08a8eaa670c4c7d65531841e18c2a97c2652a5b1d0ca95c6ad253d39e62c28e78aa5319cc2f855278b9617aaa92c6ab0b8a19942f455238a324b7c9bf55218eb61cf2a8fc34718e5546e0668471039e16daa5cc38f023e1362a55d4ab156615ac56f54ab8ae615b470f540981d6489a9f6d3ed0ad615b455553ed9c2e15cc56b4f5f8eba4ee246ec8dd193615cc53748dd8ad615b45334897993a15cc538438ba81232c2132c38b0d5a52ac44b8f5f07161ab471f826527da23742b08e4aa7db225c7af93ec84cb225c7af8e61112e3d7c658838b04ca50221c5c8971ebe10b41c583892a363d7c44b94b91961546ea3e8e609ebf546c35694ab1ebd547633b82f5049138f671e85651bf9241e36294af120e3ecaa5ac6ab2969546e7af9519885a0e241c5947caa2f1594702547d8e7e1dcc18987590e790996356826528f93d7e1b08f5eaa2712e46054f418d5e3d0255cd5130ac2159c55c55139c7215b455b55119ab615846ae4f5f912e3d7ca8883411acd544619c8f5e9c07159470154219c8615847274f5f912e3d7c7a38cac9ebf225c65a8cb7284253b4654840b2a221ab42db85b30a324fac65795130bfa3d7c05295158ace29a2a89c6ad112e31ac23e870b0cda51729f5d4af0c6e4faaa88c8972a1f32a4a86c5651929508644b9420a9d7158c75954398d5a2bba7a3c6ab1e8d4ba60f981f115f9455e2b894ea912f225ca1c86ad085a008401986ab06fa4ba409e95050ade07cc2b18dab072e455aa82c5630ade382a974c8970d5e1ab42b792e8a2af04948ab54398d5a4db244bd4ab0ae2225ca8294ed0ac650e2a85c34718ed50e66678eb3159e053ca1c55098ac22b3aa82c89729f3158c2b48e98a9d7158c2b48ac8a5d3158c6004897a956225a46ed4ed029e53aa44bcf4729f253b42b8889711ba4ba2a76c47129d9237620595050b6e16cc7af851901ae033423e94050e1654242b1950b18623a9456988dd03961b1417d866d1d59542e3199277117e498419d950d0396542aa86d4eb1519542e69e94bd1af554262b18ebb2a122b52a82c5630ade43fc2db8e1303965412a7fc5630ade3852974d4f90ae24db425085b70ac653fc6694f5fa892023469885fd004203cc94f92e9014e1c9c7af835ea9ff29b40e594fd868e31baa4bc34718f94db62b194fc912f53e42b8840b2a164db4a4b84a10b6653fc35c847d0bfa02942b18acb15a61704344889710fa52f454d54ff8a323d04387870b05d618cc2b194ff24ee22fc930833b1af62d142e081f10bbd525e215847108fa3d042b1856f2a0a53ea9b6d50b29f215c42b1856f1996334c5368c99014a12849b684590b6611f41c785190e1618cca4b928eaa1753e42b894f10ac615bc75d8ad51c2a12842db95098396515aa83c6c50e9e1deaa82c33b1aa153e61b094f8aa07193c64254fd8ade3262a7cd4f929fa54062b485631d3953fe6c18337172953f62b48563067635e2a7dc56f1c2553e62b18569199153de2b1856f0ad23822a7ac5630ad23a7aa79c5631d7553c62b18cd4a9df0d1459754ed894210aaa75c4a129d616dc1b79406a9d734c4010936d2576029aa40cb11290153a62b98bfea9cf0e5464054e58ade2acaa71c86b1065538691390cea9bf1464a224a538ae2294a8f7c57f0ef53e3e8f7870523c923762e081f30d1223747c754dd9e6e1a22a6dc8c51116181aa6cc3b90c0d535e2e186c528013e062f885eb07523e02a6ac56d1955534e29d8c8096232c4438954d18ce61c4a692cd250e25533e18994cd8eba0cd2a65c56915bd53262b48a6e9f1f17042f085df071e18cc22c870b0e26023c35c82c10d123e3c14654c785ea) (ReplayFast.packedGroup 6 0x1249b483131eae0ce466b430d86c2012440f830d19b60ce46c5430d861a3d5c40f80492a7d32aeaaa8c26903f0d843f3881f009220bc7288d5d0ac632aa728cec71af1207e1b0881e9aa704cc6fc4be9a9ea394240fc0490fce207c6a9833927d5207e02487e70ee650e45f4881f24f60ce45e68cbb19ba161416386bd2b5a1bd43258c86a4f70ce4670417f806205fa5f4cbe91b2235e46b68c711b1a07cc3a885850d7a1dec46892611fba192c69f481f9992309c74d8e9f103e07cc16386bd00eb170446888d524c21fdc44a87970bc20a3434480750ded207e7358e9b103e3a7a655c33919553b1e19c8cc89d47309c2b18c0e9abb158c6ae4ea196d615945c54e6d8142069a72ac08d24f530a676395091da501261b08048960f15a472a48d783e22c1a457c5691cc5169641d88808a3b1afc8fe439b8ef620dc7ee40498ac214741cd80492a7a15ac64c8e1129620cdc5b4451d861a01247ab8df8873701241cd953d067255da1cdc0492a7a0e6c96a8df88737012470a8561073615ac600439b8ad6519caaf85a51c0d01269b4851d009257ac9b48561073516a619c8cac809314749b4804925aa579a28ec773287201242d485611b02582c96a851c8b5315842d488d7115e0ce45e548af91ae16a402495750ad257643ab873f115e12ec2a2955d1f2204ac9ad8131071e0e7ca99876d0c6639b4ada48af867232a22d4c8d70b52012496a85612c0215a471f81c30d7a22bc6148db6915f581c45748d78b5201242b08d7f0d7a235caae8d3d071e192c6148e6da20a4a3a614c64b284d235e2b48d5a8b5357f402485610b5221d619c8cd48b534b54adb40498ee650e49b480490b52158475145a980924da4b0295eb0ac247346148ea11cda16960e186bd0ea21decb0388d887370ce466540f18c9603c203ac08f071e102caf240498ee650e4afc94512c1257b403a85690ac2306c61681c30a4e1d442e086bd0b4a1dec46888d724c2225443a86890b521244378928f0bbe01241cd56098ac22f9aa28d5f90ee650e4a2885612c121474ac6960b86723342b04c561058e557cb048e710d7a070c3c0933f06d95826aaf82c70ac21d44b0495d90b4b1af43bd88d511b21e5c41186f70b4a0db2b04c30d2c123d5caa85609858e1af4ad6877b0dee23642d296079046581aaafc2c70ac215fc2ce8e710d7a1bdc45788232abd57ee2bd857f1ce5557e0e19606a8a31dcca1c955f2bf615a42b08d5b1afe582446892612b1a31bc0f994511fb958266b58d7f0ea21af43bd55f9abf20c342b485611eae3912b03c2c706d958162b08ea6ac071584b00c569181901d62bd8074abff158461955fd8ac23612afdc5611b01557e2bd955eabf355242b083391b0957dea0d93f7a7ee1a2e2e0868aabeb052419a55f3867235eaaf8c1f3051657bc7ee4fb98ee63ee4aa355ef8ffa220a28ec5690a39579e2b495e6abdb158461755eb8ac235eaaf4c561179557862b495e0abcf158471d55e5890e114aaf1c0f9034d57862b08ca8abbf3a846168eb10bc6577643e87f8920b019c48255db83e618e44b755d98672333aaebc88110761022aeac8cf076113163b9954706be00c401a84c503c9574e35b8778aba31444289847f0b29573e0d081a300a204f2ae6c53d0a4e36d229bc5370a423712ae5c53d1b7d572616286f4ab8f130439e55c588160e3c228412f825e0c9aae1ccab0ac63322ae0ce41058e3032adfd5a12b7b014c0d255bb90d61982adcc5612b6f15a472255b5858e495437a84911bd156ce16386f4ab630cdc5ba4885910a2292ad7ce510ade388270ec56f1c39542635d8ec8a6d34da4a848df8ab5b229492c87808e2b229c452889524b21c52ad5c5690ad63252ad4ccab0ade326a214c47b08513e16aad8f85286d569e462888b0c1156962e285ecab471aaca4454f78d5617c26fcd4f71bf156860d081a501e602aaacfc01f006a0eba71cc04f049537e66fc856b0ac237da6fccdf90aca38e279dc7410b8a3ceaacecda90ad636e2a69c5cb0bdd1436957850ca71314cc29b8dd88a5f4e246488cdf0a5e32d29c4d59d2712534aacecc870a6a32aaacdd37f19220ce46a4539f8ad2158c6bc539d86760cfc5a04fc7810e023406380d11f8d14762b08e408a37147428d853f273e38d228ed39d2b3614729ced39d1c5d566e28f85351b8956662528454ab2f022401695468a3b376428e8e7eab2b1504643559399a6149465c559182561362ac7c5c30d761a2a9b4d3692b1b0c347ab558bab1233542bc8cc6a6d354249b49580ab1315fc2bd8cb8ab0f12349c5558582a613aaac1c53f0a5a32eaac0d57727d555fe07a82feaafb55f432a8657163155f6595865b191d55ee32a8c8aaaf333d432a8c8ca9df53bc63e5459a4ee5162abbc56b0ac23262ab2c56b0ac255947085575818e07547e25573863200dc0bfc17f2a8d0c6e29685411b890c6618c831b006d55c60448087034955be2e581e8aadb360c2b28d56a817502c22b556b871a00da7dfc7411f7d55a61be84289fff18cc7ff5567891e122c6e85565892236aaab1c2c71ad555863ae820b0b8a19a4314555f8afe35aa9b4d50926d14f662c293d8a6d30ce41b08d528d1b1af445f88bd112a4964346855726d1557625d854509a9556e35f863d0de5556631686292aaf12041e755558aca)))) (q (q (ReplayFast.packedGroup 6 0x19243a486bd24ee357437a827f0d190b0e18982c2889b1de422685b6938f15bc6584993a6da543a46cc01b027a55c240ec563199d0b4635d940085870b0c168881d1c050b46161881d06c20b422f0d26128510b4643294eb10ca01243b988d909421ab47c382650ac6023c6c18c311d76334c0f98dd3072e178443c888324b21ff4a419131051a3ab45ca82c105a12366432942710ca4ab4078c8d90ac6219475d8cd31d6e07cc16386bd1ba60e5c07848d98ac6360a432ce691ace39847218c170ee636fc4118e650d5a3e1c42bc3391969208e32582c70d7a162c37a48218ac62f9a40ec9cf00910d4e2c586f285870d4c701836105851fd6a738c9485870b0c3fa85630aca37fa3face0f0ade38fa161c77315de1adc95682c30fea158c6ac8ca729620cdc5b947f58fea158c2c28751097215943bf8bff192a36a40f9950285871dcc57786b7103a52c41d68d7b0ade4db46008d5116d236ac46b82c30ca63e3a40ecd5b195252c4ad844b7896e1fd62b19516896f53fc722435386a60d8425b84c5a9d6398225bd59700921dcc25b84c50d5a3e1c13287730d5a3e1c250809b103a1fd42b18e348feb20743a88563011e305c4e187f5196920760478c3113ce39d466987510feb07cc3fa81990b6e1664241928d0e1e18cc1608fdd0ff357bc14647f583e60d7c129828b2be21fd431992592959131625b84c50ac61c566c18c311cea3adc16387510d7a4ab466981f328a1131671a8c171ace39943a88e430b0a53d40f992ad196912dea798e6884cb1ab4250845504ca11ec2fe435386c20d4a1b6d3db0de90d4e3b9943906a6158c1b68d631cc6304c72f8e310b0a12e425b84c503e64ab465844c58c9638c43a88c13058e1dfc46888d311aa498442f87970bc613a41ec86f8896f158c6dd436d8ac61dcca1c836d096e305471987510b0a12e46de84c52a0607cc9568cb2898b38cc3a8877e896f17042b186bd098a192c2c586f50de61c5425b8c0b0ea216143bd88d111a64984459885f251e0f6438b47158abe0b1c6ac458b8d7a56b42ab87148abf192c35e87510b0a12e43bd95ad11a2540c37a889525a913162b18d391b6a2fcc3a8858529ea07cc9568c8086db01243b994390e7e565c6b48c191c6e271c73382c709723704325836d0eb20d9426284eb02da16dc2bb93691fba21e4441926110ca1ff4453855f1fd6493a1c8d5dd1fb90db63b980492872399c3258d6918320b1c4e3873f2b2e06d40e4875906ca131418084eb03320db440e882124c222543cb8fdd24aa4a3c1c7845308164abc799828307b244521a9c77328720d4c7388c2d1afe38fc75884b51b9e0e5c3258391023e132c42b887f26ce4ab46674391985a577c0f98327199d0d4e3fc80490ee650e439f95970722162c6178e7313c237443a884b5072e1d641b284c509d6208c2db85770efe2344a81835311b2047c2654823832e23642f0888110b2132c092882291b307cc411c32719a1162eacb86bd0b1614c4325887924c2496445386f50efa1d44ab18c1a8b17012469e89931b862fd43a884b5058e162c1b2877d09d6234c46c85b710be208c2bb958506d9162e6e18751036a0db499f877c87231dcca1c84310b3606242ba8e2d1ab6390441295c10d7a36dc32586f5114e56b438a92610b164a3c1c884148ff31dcca1c8e771d6a30cc7228d851d7212d46ea83970a62220443e88590996047c3fc81f3064e3352a7dc599093616ea9b4c1f3255a32da7abc0cd0b31380e7ab85631c053d5ea7d8e429af70e641cb8daa896f12dca8944eb8946126c06c4049862613ac9b48d7b00923b047ab94678682335a7abcf5709d635ec9b4830d1c8d35ee1b083132a7e13ac9b4856128ce35ec7ab833b2a89553e2b48d5eaa7f13ac02493692a4513ae18984eaaa7b324c9458ca492a70d1c4a9553b8c963242493c6f10d8113ae1b08927068213aa493c4eb124e012419c8d8eaa731d6c39e93b78b9e4edaa81c8d111a6498442f8fdd2a7a1782a7ac6bd058e01d43bd44eb86c253d44938c71068e13aaa7ed2590b0a1dfaa7acf57255a249cae14cdb873e1362275c9270092336c66f4403880613aa66dcf5719b5249e2b08926a8af0cec5f2544386922cba763c1ef1d8d249e1b08926a4bb32649458c8492c7540c93b88bf24c252f46424927aa7e53d4024892712c653f492e878d0e921dcc7d685bd03e654e419d8d3ca4bb53d4a9f945729f9258ea9f94f524ba5782493d4f500921e3449381f312c654fc3a4833b1afe1704a9d525d8ad2510a4b1c92728ae54fa493d53f29ea565c02487732a9e55743a189632b26333cac48cb92aee249c7b1925d117a4964a838ccd24db3cfcaa09572a4bb540c6f549278e92249c469926c924f12cc422885f124e52842758b21199a050492e555da9ea5782aaac569178d553ea7a8cd4aa7f15841b0804929ea5422a9ec3dd09d15426aa78cd2a9eb3d5ca33c56906c2336c2b083471ab5519619d8cd4a7e30cec65b4cdb99b64fc2a28c0750ef9509e2b18c30a7e30124a1053eba7e2335a96ac27f0d1549ee5e3833b17c53feea32868a9d8f19446ae4e51876611426c5c33b178d35763b292631fb9336e0249500903f0c0407a80ff034501261b08048861b158c74a404980924da41868d871d2a158c40f8e46914b3fec452481f861a) (q (ReplayFast.packedGroup 6 0x3c60cb80f10a3a0e2c3af80f1098a53ac9fe8196898b1d7c0cb851925a23982078c19701e2131429c834717c5131629c87e7182613145f98d64898b325c3248c6b1ad207cc3a48fdd10f249641db40f187161d7c0cb851901e21314a13875f27f913169688c1681e313140cb87e707161d7c9fe80f0898b065c1c5875f0a324b44432438b832e1f9c6168c19098a0e2c28f93f9103930b60cb87e7185a314493d851f28ae2f22628cc510ac6147c65c833b1ad531466098c5117e6325e2c593f098a317046358d691aca35640f987490c921af42c285df106e1dea609cc131ab530b60cb8313185a507c38a8563182d30b660c87e7062630b42b187148b170b1c35e858b286130b638a8e69196a359c7328e3503e61d442c294f49833507c0cb45fd88aa17f420e841297cf150464649638a82324a46cc5631ba1207e4689261251d147629c85411b750d9601588d885870b0c2b185410a5a36d2161c2c30a6a147c6e142c39c5a14a46db426584ca158c71a852b1b7d099672185211ce9065e1b081968337465482483e52321065e1898c5104ca1d0c161952b03362f9c4b18c2d0a3a325c6f588bf117a498492c8365032e136c1c7928f12910d96024954706ca009c60c85b30aee4b7440f4c978c9e325a616c743009254ac3b98c2c992f1d0ca958dc092c701242a18dc11292193c6f588bd117e49842e0953d24ba4a2c4b18c969b8332142b28c7e9af749dc3b2833b29290b0e1618c518682066a3a3c19706ca1d1a161cc5103362f9c132950b28d617041618f9109b637ac1c792a485871704a35817f2b2e1d0c3b98131058612ec3af84d526a60e3c9dc85dd24c65162628c19b06823142652c64f0c92351a628c2650092150c0cd8be72a160b0e1a38c6f058631b42c28c7c985b3fa425d813109aa1d7caea419b84ca1d0c0cd952b17ce37046d04949993e1594667481f99aa1594652451d809216d42dd8391893e16620cdc39117ce09943a180490ee63704189959702fe066c7f484bb0ebe3eb409884d51f724d4c46795330bae065c36f81e506ca1d1c216881f18a233dc7778ef11dce07cc28e481f985a207c6bd474789d616ea0cdc19b04ca1adca38468d8672366a0cdcdc117ce066c0e4d46919ed066e189817f072207240cd81a7266205249e4419b839201241328be71b820c4c22695970722514c3a3819b0d1a25241b284eb0b724c7422a4747862605fcacb80492a8e0d7c96081a306ca009c129882b1ea205242758335299e16e43a3847f2bee4cc4718468da9f61a320e4c04904ca2f9c6e08313089a05fcacb839103920524a298e3309ae136c39684bd074e0cd44a492832b360d94ab984eb041e0f4c7184e338092072418995970262065caa3835f06ca009c01a8253105613ac19a94cf0e8e57dc94193c51c6319e44494dc1a5ae0e465f382650e8601242a483912a5636866bd83392ad9362e3a78e889af7334c2b28ca29aa34a5463d439186260e42622cc4b03e633c2603d5970ee649b240fcc0703e61594618444d98f633ec5ea8c9119a6208c67f439182fe565c13280490a92150c5f387430ee61de435b83911ec60d94226835f129213ac40f84d9073e11142278f5f034e1b7c1e985ad090a3d624a4ca33145a279c51389891292208c4d3481f8a86134c0cb819b0b6e4c74229444d86ca3d8c02485490e861dcc129882b06ba09d49608fb9103e55049418747048e1132410c44f03491136226855f9b4233da226cd7f27ee1af43628eea87231dcc02482650e861de435b817f0a92150c5f3872d097a133c0a4855f034e113405085770b32311494b84832a620cd4103839118a233dc7788e8d03e61d44410439187224a5464a455f809209942a185490e5a1cdc6a8836502fe052426686c70b5a066422992af285e0cd46bd923b009209942a4872d0e6e133422992af066a35ec205854317ce1c542af8d7fa8a633fa6bdc20b0d06189a6a8c17f06be20acafa4c9598f607cc5f7468d8d1a065c2da4c2da3be47dc34391fc980f301c0f98ca298370dec1e94c19893e129c7d34c15aa7633ea344c5c10d11302e23e8e5497cf563413248218efe2344930882118a22ee49e98ee6904320847ee8df1162318e477549638ea253f24aec64f0ca219245b1439189660e444108eeb1be23a3c3a995032a0d20869dd86bd1fba20dc3c0455f920e312c7448eeb0abe379a1c8cc591de6369c9dd83908e2b1c5475d468d89b611242d9426586c20992161cc7927fe31f2132c313058609945f383470ac635fa132c2650ac62084161868d04ca2574a32833b12c52086132882105861a34132895d0ac631bc6c281f30e92302c6ae495d868e1d14a9585630b8236146a8839918165262132c68d05864ab460a8d8b0586304c132833b2a1909961618c1306760124132809b014254ac392872109421ab41618cb712ba1d247638b1d1832528493b8caf0c661c2c58886d51f4d306635688bd24b2520c657820b0cda53f43168ca7255e0f2c7284c15a55a35a46358be30e9207cc6ae864f1a71304e19d8ca89817193c69e4bf58ac633425f9c33b19651a36161868d0ac60d1c6c28d7f1b021af432492f68d1b1a345f3c3471ac51a362e0868d181a305460c864927fe1af493b855729b91a361a3868c93c31af47d192768d1b356c6b28d690b16) (ReplayFast.packedGroup 6 0x942288c1470a2637942884ec78eba082c75ac14706693a763218e8f868255326a4cc511a91275635583a92a51044e4ea81129ce3171471849d58e821aac33989d49c7f262c71bc33912f138c63ae820b2ab138b62e483a30bd136d60e58f769b4f158c2b789b0933714fc2a0899a9b17081c0f44d338e92362a611c1cb034d2266ace85690ade36b219bc75d0c590b7e0e3837082270b7c44c8113066e1f9c3558f7105352fce25f92ea92c750ec13d48e180aa04f228ed51b18463a721c5c75f2b8d06669e381988227044c79c8337913204be28e92951c61044ead182df1132044c3558741253e1de439a812f00ee23843b54113913238fc44c82df0716044c35584a108aa11641d08e8f1a663efa089c89917e60cdc0898e371c590cde19b8da712c615bc6da4e378ade52346514e2d8ade355a6dad48b18d10e2e44c838b1c5a22646da838a8253069c0d181291ce123864708e36850f095c1434eb1963214ec591440580da10125eec7b517ba1daa747cb2f280939de2b78c689a1b0e8c25e84d89a17342c68d85651a19342e2b0856b1a1539ce367869a915b1d6c4564e71811200da603cc072b5d39a697581a28f0f02343c34e658ad22d0272ac7b51caa1eba730c2ad04ed2cbe06b8b2e9cbf0ab413848e191c20ac417d4b2f819a0bea44cc2df0d561d043bc88990e821aac3bc8b2f038e01e43b589391c6f1ed45eec2730b0e0a043d94b2f8e8206160c2877891330bbc4a74801900205840a69050830b06140d1478786fa00da297c34128850d3ea54842c85cb0bbc14e42df85be1aac3a08bdd0ef10b7e3558741253e0b7c3a086ab05ca1de43b887310bd618cc41f87af29121ccc297836f033a4ad43ca84d706421464597834f165914be16f87410d561de439885ef00a63e347a9889901550d3e93b88bd24b20d041a4948485cb1aaca4482df107e1ba43a087790ee21cc43d785ef0bd6014c7c587c111320214297859b03963d4c1b88e37015607d417286ff00e21f1c05984310f661f743c38213065e0aa452f87a9069e016c24b452f9f161ca4399883f0aaa1f5428d852f06421e540ce837100e20cbcae84e558ee207d49a84e518d0e097a71fd59b0a3a14d46d34d8ba78e362a71bc4a11f2d38d64e1856913f138ce15d82129c630d041a48b169c5b15a40894df5857e1b9a6f2c47f07a10b7e16f86ab0e821de439885ee9ba30f748564dc19e023bec38849638676258c1a28b290d8a2c9a16fcf470d56522416f4dbf8eba314439e4dbb9b76359a4b1c96325ed36ee2b48d8e863714fc18d4db58ad2369e9ce945d18d52fa6adc8be89aff0cd46a8c1190e7923860658366888f318c12b8cf685bf20fc16f805311c203d4055844705f60abc0388fbe9a931d7c4564ca59fe617aa64ac69f0da609c2470c2df0d561d0464a88e10e1d27063a489c124ed314618a8c50992f034c1b34c95987a1de2470c05311c1315627e84f30e7930ce06580cd0dcd309661d8c330af23092628c317006d30b623a84aa93d70af4109430f8a7214fc6dc42df814a2fcca968bf300a627ac41f80870d561d0416f83a30ef21e3c3ee830f0a3a0d0494a839a861f04cc1874c178faa1de216fcbf300a6029441f86ab0e820ebc01a82df18260a5a16fc2df182d308e2bf8e7498334e24ae58e4e982f084c188c0710ef10c3e1888327061e00da609c2b704f50e6ea4d8c7687170e6c1c54c078ad215ac7024bf38d560d7a4f5c6ab0e823dc414b86ff13ab3e4c2f544c593fa27ac2bc89d4866f1314a2d8bc1066e369a5f3c75f09860c5c39e4b83a4ae00dc09584d696a32d2c3218b3c92c70d1419d8b270c862c62089c1131acd21960528454904721944118d7e90cb369c1a08c7c90470ceca4b4747a506091a200c48d08011c5619c8b2e8a6714ccae6458b8afe15ec5c1451f80aa0ebc09e830b119d14766a89295067a2d42089cb7f066e32d2088c11102261cf2262d4ef19fd11369178b631bca19146f8439ba8fe527c6c7438b99be2c8c1a28c7086bf1d047d043539eb2036404c92cc84df31bc2c28c6c83331d2c74541978922559c6d5417f8e8203c63548fa080eb0d840cb851900920c4cacb817f00ea1ab4250952b0b7616cc39085fd03320d7caa3882b04de009c9d7833480eb065c28c80f1071601d41a9958d17ce0cec6b885291a890d4e0cb851900ea03c41c592d71d1a14ac6f64075832e1464078838b00ea56341cd8353089a14a419d8bc8889b0cec5e2435397ca14a45f040758b82065c28c80f107160c4c03a92d718462fec38a8c5918aa1d4432585850d7a0d4c3bd83ed254623421c5c7430626565c1c5804887370e6c226833b198614a4647444d8676258c2c58cb90a5232121cdcca507361d2422681f31fba21e492c83b71a8e14a46b9444d98da14a4633439b9a9614a46bb40758092065c28c80f10e860c4cacb807507173fa425d875f1f724d4c3a34075832e01d460c8df10a563a3a03ac39b0716065c18982c718321c5422681f3098a208c35e8dc900ea4f62262cdf50a563a4a1cdc1970a320e6c96b8da28737065c07884c50716012428c874306261af41cd8fe909761d7c96b813126a632546a48c070c961b7c33c92008737065c26286bd07160c4c60c8715192a35246ba864b0ea216141cd44c58a324b5c6d3438bab1a))) (q (ReplayFast.packedGroup 6 0x7143eb88530926308e2188437206e2a6623d92fa88774d4c0ca808f184610ec0b2903b1fd240f49da8a99206a139c81492d5205649a49ce8a9a88774d4c7f4843b02da4d8221dcfe9276a4d4c21d8165206910ee1b480df032a166c3a193531fd244740d481c50fa61e9c0b2843b207716ac9c4903a887740f4934846b206e0de42ae843b082940ee81d815520514e762ae9036a7133fa42d584d7097e052289ec617042544769da8795205644d41f5913d223a018c0a4832f06560ccc1b1802b003a00cc6bf84eb0bca0ec29c0c1e51009112622483708e0f1f1439144498ef21124383810309594db62389568a6b700749ad5139a26a44e41f2902aa6d31e543bc536182ca4d2c96a902aa06309c4818535f82be4d2a88ed11d02a240aa9a5c1b5059a4d2a977c2a525de284206ec1db04fe0372165d0d3219a0b2c868535b80660ec29a9c1b5273603ec1b8530181060a8413f9300a6a30a8416b534d81fa01e299fc6a915dd4cd607d92dd855e0c0a96ac11502914b0623c838301894ad62fb93130fd621cc32f51df8bf2477c1e052a59e520f04951c00f002a230a93dc1c3037e2a2a882c6ab25452b7e2e2927a95b34cc41234a8f8d5e0a5a24ac45d092925863199340911b1dc43538aee90ff1af42f08fdc880f12341ca86f3220a17721a8ca43151e101c1a8888d15be258443f8adc92c30bd433b8f77250e094243fcad90d7e21fc16082e714b2258455486b10d4e2b5c56d863525ba4f524b0cad910fe0b0435f896115b61a9456b85bf0c6a1bd44539261258217724b0cad910fe0b0435f8fb311a2235444a8797229210d437b487f86e24e0c46a887f15ae19d43b482510e561f842f6488d86a22b6420392a515ba223435286b115b62aa49c1890711aa1e5c21a955a911b0d4456c840715ae4a943b092b512c21aa452c81f311194a9635786ab0d46296456b8adb0c6e1b1496e88d125490d465218a8f06a20bd4336871b841609221a8ca43151e101c1a886a50b8a19a496a43519486101c54e93d712c21a9c55486a914b22b7c56e8ad70c921d241ca848d266a1be499f8765293222fc38d926110324d9c2f18a6f04fe1f9c1a88a80a67f4f5c2a08adea66b192445488450a821d924b0cadf15ba2b5c324874915b61af44b086b514b24b74993c8d1076d4b7693088951fba1a2c0f9825714de1f9c540496195ba2b6c35e8adf15ae19243a48aa9076e234446a9261112a1e5c4b052d584161d7419b862909020d8c37152c1872a2a7295ac63712de21e492c92a5106e2b72952c6a329062b6a7cec5cd0c513e2692b84d4880f2a3c5218407111b3be45374407880e0d0456f4757a80a1b4434c460b91162352203c40715ae19d47c48768880f4f5c56c874f0b7e4a9456e82f50cee1c4c30587690ede0944243888d0eae14640348a9d10762b147ce83bd080d4ab692c9382a54b4f5c56c887f11aa4e0a43fc6bf0c6a16fc43f888b0f2e17749c286f307b22a72305d3d715b20bd433b951d0e1a1da40fd86b90eae182c54e83bd15894a8e17a86730e1949ee33485eaa4bb1ae47a04f9d8c72193c56c93d715bd3db617a95a30ce61c4c38685eb08ee3e7241bd383106e3db292ac6752681468e07784612601466e448927a86db1af43a483b711aa1e5c1b6450d8826143218ec0ef0639464602c93609217022c04382951215449621993aaa17f117c270931685e303f403082f0856b022c15a80d8a16711941bc83be83cf09dc13881e70d3129760d98a5c985b03f42d58c2c9e0b1a549d949fd80ca018417a824693f3039c03749618de6495494744c5898a25848d0855292c313148d08961098a03542cb84e500c642fc2938157234525864b0834113a127de1a0895293db11b40ec88c88a4b14941a089ec92db1a14370452589ca1d7c4b080d50b2e25ec2bf935f09ca1d7c4b0897b0afe03542cb89ed0a4a0194030896d13ee422a4b6c9ef0eba25b24fbc9c107d6255a4f7c60327dd27261ef922a898b1394262857f0af627224f6c75f09ca27b43ac8a330afe27424f6c0d50b2e13948d08a3313a2269c4f683bd0eba28624f6c57f26bd272e3af9334932f15dc4e0496780ca018c490c7390e560cd23c5c3090f151e0e01e87831e09139627289f906823be44b344e5a34215dc92e892100ce019403190b30eb252c49a0833513ee18cc33786750e760c1c4f789ed132e3e6c2df89cb0ea60ef427287bb11164e144fe50b3a4ba24843c780d50192019c0318061268219dc4cb84af2546466482583f102c20fec8c891252166466a951d25d124219dc06a80c9095e265c33789ef0cea00a400c9379077a0ecc9ad89caa4bb0d244fc935d24b94a5644a927b8d16094c14b526d8d5e0bbc386526381520a7292ec33d12cd49562198688a49f1acc9ca85ee8eef1ddc9c04a11854a28427f5c7571fd539ce3518e72a2af02947884ab9a2ae2ae291dc6b527e94896359942a9f1b1ac47c651fd8d66549a8fbc10d0291477e11993269e1b0acc78651958c063edc898d34d0405232630188c92621445617682dd01b13fce359929e9fd7151c3b64fb98b564b427d3c055075d3e8e08088069f430acc7d84d259a4a1c2a7cbc29d05360b7413d4f9386820d2458e4f8f8132500a7c5c087011a115a6e8d225214637448604f5f901e3c042284f47a506) (q (ReplayFast.packedGroup 6 0x2f7c51480d1019e022c1b0898704ae24444d4d0910bea1b9c84b491181be0bec1f3894b17be28a41b0898704ae268c50e80d1019e021c045863312221b8451786bb2422444c14291e292231aac2f886dd0e250bee4d180df17be0344067808b0c660bec488934106c20bd41738a29143a261c3708a2f1296095c35d9097242608fc2fc9202922318cc9a08ef91c7d1f4e3199341143a28bc31f89a885f718cc9a080df13461f4c48880c7019e43bc17d49d3831e440a488c9a3143a037c5ef8a29005a033c10980c70036022c1b08fcf130e252c12b8beb12211f4e31993410fa5271632c89a89347037c31993c12b462f7c06880cf0dc5244684885f920fd1f4e87b8a2e8e3b1c743e948439346210c80c827f2039210e140828320e51c0606884ef0b2d0f9e043808b0529037e1f380de8ab71cbc9e843e7818e34ba1dad0cd0bb643521cccd1306cd041e0638edc81bf037c9fc89611439038e06880cf011a022c7fb40df8eba041c071814101be18cc1cc87370a2e1da4046808913d2274c27390b50ab6417a1ccc6330c5a082c3b489111415038e0718107820e037c068802f003618cc2ca859920361d6c1f383990b560ecc97a89a88733282c1da839887cf12ec2a18512820f0344017801b0c66041c28084f70b2a406c50583b527ce0e621dacfdf27f90e664e28a0b01be00bc00d83b513760e644d483e72145041e068859881c7023404580890c66038c82c9093212a157480940e3811a021c0448633020e404c0719021202a157481240e381be0234044884320ba42d423581b10be60344067808d00fa18cc3ae832f0c5626948438227054e230407080e30e024262421c6332026210c207875d065e0cdc2e687691451404e3ae876913d1210e06f85f3202617cc06f8089108620cc98a902890870de423285f30056210a814c32f2366415c2ae908aa0270de4232802b082a21049a7884398820f1a083c5f301be0234043802f00360224821901320a641342ae846b03620de483884151082210c9a787cd078e0f0408384df07ba40a4828904909a60eca838c08d209a021c809802f003610c421c83b12091416e9a783c0a03703442ca8feb0b31244649a86531351242e496890b04ae24424c2c947144a095c4c249a3a03641c4142908e81bf268c7ff808920b6037c68993ff13d1344e044808b1a254ffe067898706ce05d47ed8900a7fb3f3451749a393464fe64b08a0b0c7226a206fc0d10b2a022482d808d01be27a24d1ca1d14064fe449489a30c9652c450b506582a641929fcc0cf005a0854109822721093e063588f80a7eb1ac42f45395874a4e547c653f1aa6e4a3a89ac64f226929fea658ac094fb29fc2b3856314f929fe53f85711a292a065408d1b0ada29fa540c5670ac22a0274fcad50ada3a7a9f7c45908aa0e3c2059264a7cb54d42b685671af12f7e045808d17bd4f6e35992d2a7b30a6c9eac0f501513a662e58f8c95b7512456d85671d313fce3a08ff2880f192c20353d39f824e8c34d53c98c621f9434c53c58ad232d29dcca670ade29a2727c56d1c9d4ece66a856714f54ebe1058678a73b1cfc3a18550a713076410d8200986b2c8c66b81ef179910ae2158c3503da2e629b0c1ef178d4d4e0e585b486a30d44570444b88963c829a8cac1024a29e29a5c2e30412093a97dcfa10e154bbe07792ee86af0c2412b8356a4d31aa42e6869aa45f0ba414e409981320a72902c2c1233547d631883290e7947c60f78fdca35b13d43f24111822200da8bac743066a35fc7d68148966f007c59b516f8d664dc28a0c6b30bd544ee1d284d49a93352401b4fa189063e82168c63f05a144e602c805b00be412a414c82923ea118c8f8482988be11b48fd477f81ce08ec3789350838b168c0e244038ea2100c3bf439d86ee105c414839ca26b52f429a9536a25f3fa42a1911d80aa1352883c48304a939ce2e68e72a1f31ac42f850f58c6a1afc3a792b6a1531284228503b8d9e3c5a744c08b05723e8a72dc193031643d2290ce890a42396a81bc5f9254940d623693e4a0630ae413d502b88e60f52611c673279d2ede5db82390466089c8ea4bb7976e08641159204976f47ac10f91da97630e542ee4ba5974a063c0c59106974b43e40c991ac8fa71f4c86b46578cae433a4d2c6e3176e1b92464d0dd227606348a547d7a26606348a247d3a28e063489a4657a25e06348a043dba1aa433c86b846d03b20dd41ed88c88893112432b87d3175218f45d247d38c6e19245d846578c8a194432b8ed8889311245b28bab0c962ef2224c4491be21e263298ee088931964917443b9416252c0f9897882f31a1c4d24043a6a6010c26981790329095615f86e2832b054c0b2816920a105e60da804326a6134c2dd817909a616ec2da84750e8611220bcd269065e01c41b8404382be010a06fd0af0aba42a204ac54925ad010e0b2804280ff45d41f2916e80874d4c0ca8fe9036a10ec2dd87d70b6e166c02180952051010e81c8b59206a117c02f80df00fe0da496a8c5322720d840188105035207143e987d10f921e2443b817904aa010c0494255853e09f412a9030812b037c9a98195036a10ec1b4859b035607143e9878918460254021c043205d308e81c8c230b6d1f5e0da85b70b760da42cd816520724d2c5ac903508be037c96a902b0352) (ReplayFast.packedGroup 6 0x14643198d2f08be0ee48718d130bea434c3b18d27078a137427090c700ee05243b7823f0232135c31585209a4f1bac2fa80f9106621ac6938f089fdf34bc7f790e30bea3cc4375883310d63c247ffc23321993fbe07c8d2f08be2efc1e083bf0bf2137427084df219e431c86f82bd09064aa25dfc02301f201844199315177e3ffc7f790d29fff01847ba4bbfa69e213c07c8d2f08be120c86f84df0b423fdc8698beb219a085411f90cf0bf207645df4ff781de1bc424c4fe79a26438c3788d2f01de3f9c241847d21be436426f849524f242ca7f3cd1321c6008c07c80611fce20cc98a8fef81b20a7c15c82bd21a2433c0ee85f9044607fa7f3c37501f234bc22f90bf262e0f0486384dd0bf24aa415e90ce9fa31f8486a83751a2643842c093ac9a5f0f941ec9011189b1f8486a4581989a34bc808442987ca11b44519377078a292c86c85810852437a7e6c5f521aa0ed41ee8f310cbf538c32f4fcb810223027e1c08326f93e7610b90cc9f1703bc15582211e8f0f9481a4edd88824db2450c21704fe22824ecc44121a9230e34392af21b11b06151805d11861fb436081d703ba21bc13e90d10d962764402868506b2551a71bc47900ce3d4486881dd153e344613f90cc9533021422e8170913b055c863483d836a060e0d581a9218e43240d381828853117c214889d107a4d3c42583c1063a0dd42188a9921a910a615286ef01de117c365868508520f049a7884f0932166c9d44445865e431a214cf1d1e360dcc1ba8429088a4352525c00f054a1bbc077845f00be4d6452588531a21344e11c85f507c61bbc077845f1c6e0f049a78d129c6f1bbc07783e308be38dc689c84f1a2538de00a86ef054a03bc71b82d304fa17d41f1845f17b607fc86790cd04fe434441586851e1e20f44258d129c6f17d41f182a50dde03bc22f88030ffe20249a7883d10a63cc41e28f0f0d9a0c7424c837306f215fc342843121b210a486f4e0b90661e8c798800700dd369e8698d2f81de08541f286ef08be433401e806f0f4a214c689c31d1a2315ac24c4c4d854a1bbc10a80ef0486433c866860313da4c4c1ec8bdb21aa200c3f08c1985ae0dac8654ae58432433255ed0cd042e211a53dc0230dd61bb486d90d314e70ac42064a358c060dd423683c682e705cc28b46138c263f42517cc19061f15041874a298ace382a50eca1d06820ce46ab4a1d98d20d1c65144f995ca159c75344f189f213c439e450589fe141497249fb93f641a40ab918293f705ac822428393f60a0c13f90e893f74394140918893d3142c39e49e393c629540928a5093c704840918bc693bf05940ab917e93af3e948b3443993ae45c421c90da93af10f421990d8930303a44c08494938b19fc38549bd88be169c1f08498937700841e8484d88661254343884d0f4e105a24ac433092926ce3908727066926960278bea932b3f0414d46cf8d9e3e724c2c98523b608f48374985846208cc8464961957a0494539495b824a048c53d49598ad215b451f48f5962e4ba45a442cd859a4d7c88f48eb87ca0f6485347d38ae215cc6fe41298676243a034c4bb2a41008e011812900d2278c32a89948047008c09489ba80474b640948961010e02242b38023034623f2011c567136625840348023010e00bc015801b005a19543e98959026623aa479c6b1137923b60438089033e23f44c28fca825325844d9812882132594472895b12e6103c08448c99f862322094c023010e00bc00d802d138a23d409488f30aca158447648f592ca26942b08fdf12d123b64768fdf11e927162b685671fde3f7c4eb492d925a2f7c4924109811a021c0448109138a46c40c990fc938b02340438089021244da4dec3a51f1525864b08ef9137701a44d989750caa25624d9c34100d126c63599424935f26bc4d98561136126be2b2856b13ad258677c806912c2231a4d2c9650aca256a4c5c087011634424c3c761025d037607780dc92c3261c4b080690c66262c4d2865b0c9e24924d2c069133a194448b498b818e006c7a349879df2258403482f5130e19441a0896a930f0d0448749618c6625841b786ab17be0344067870d2b461b9a4b0cef900d2231e1a3834112a906466d389bd0aca26ba034c069032227a23e9c139025204f20c8c069032215844fd406980d200bc015801b005a3ffc985439985060a048aa419180d20344017863303223fac1e7419183223f7c4dd856513d106460c8894b01be3f6c480808b145e021c1cc829905ce271449a43998d6a15cc4dd42fb8d5231320c8c0df1fb624041b08987145e06445148bdf118d06465178a3501a2033c043808b01121a1412b86bd0dc646d40c8911281bf033c1cc40699df20bec06f806901a2033c319896113be262c3e9875d041626a431582f513491f4e06f82fb12c2277c4c580690c661f4c17a825093bf258471b49a98416092a463cfcd141500ee01d88c6934718cc1f5922285f7258417d497f9fce44b2488d101234e063c89f42fb81be08f449a40df8c664d0406f42c792fe095c4ef40df9222262c06f82fb07ce252c4d18a1d17be28a406880cf010e022c4d486e1145e1aec1639211222e0a0c8f649a981be0bec1f3894b17be28a44d18a1d0c661aac689898704ae1c4c4d486dd0be126a606880cf011626a2488c0df05f60f9c4a589a3143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43341da84e126260fbc3f590db10e616c432e8761272515f686a807321c2433c2fb93ad042a03e437486eb0dda436c86990cd076a4c4c3f58c4f10e615f486e85810b62437c3f7846f21ae0f741ba85908afb0fcc3b1866089c343341da92b480e7138403990d689c303e42be90cf04863fbc0108bea80e71384871850f219e4eb412290cd21a601cc23b821721b5143e07c905d17d6417415d80f900c2085412190cd21c2008c6d880d921ae143c23b90db0bb63132287c50f2522436a82ec2bb00c2006c02790cd21aa417410a823f0486434c8708db121ae0dd42ed90db1f46438c3768fcca0bb007c15d821320ba438430d861721ae1384871505d8576007c109804f21aa43343198db1076a08ccad290d707ba2d726d8c06101f2008c15d80d908e6436c24090e30dd611e486c863320ba1c443f090d508a63e941f78db0a0bb018407c80230576036424084730c660dbc11f93a70e164cd22bec57d00e541660a08f1d1e360ac41b793a5047e533c1b35057901e4362828c3d106f643525dfc481118703e40308f5080e703e403088c321ae138487182bf00e5230e03080f91ea2434486693ad048a434c15381d9042a07f43f18bf91e6a1a1482688c321c515f62be90cf0486186c50d457d88f211cc23f845b00c203e482690e30afa2efc869457d855643340ec805d21b2021486f90db043e03bc37787e121aa3e940fe87e30fd62f6c3d3885326aa3dcc2be9288a09b0afc9d88481005e036249dc0230bf217dc86b893b21c508164ec84ac801b166486f400b8016003410250458106410e91390cca03b1bbca064f5da1c6035c236846921ae43641e592af0b9a3d72450c5f30562434c15f90e30eb6144c80e92af21b21a1c4505029a506404280ec5f30d0a228645090cca03706ac2224d51822e35420edc1db054e086c0ff40bb817601ba80cc0fb202203fc0a890caa02b0cbc44e50138d0a09ea7f7c61b14360f427f3c06101f60362616c153218d28561f283e921b616ac86e42cb8d0a0b2a41ac2a3054e434c41a90d08b230f0479885f30bf2438c867823f142a27aa2c0c7e121aa16b42c090d71e3a03e42c890db00c24a1403c801b042a43342ed90e109c22fc48714591985a49f4a1c93928b03280427a938f27ae154a0c1c05f08ba0214076818307b20f8452490d521ba437c03d90d31fa206d49aa8877269e16020dac1ab0352431c86484f725a9060e07681b500be1174042939921a63f442c8818326a9283e19790ce8b2311741bc934f078217cc076805f010a3f442c890df035a168c43b884b116e3f9c37486ef0196033437290e28b233f445ed85910356431c19790cf25ce43322c8d0cd1fa2017c042845d01da21dc3ff8379269e0f042f9836b04564bbc16b8fef21c5160622e80850ffe433480a90d706f2164486590130b02166c986807921aa03341ec8a0f216516466978590a02b28042f9861b29c1404e866845d010a212c3ff83790b024c3486a8fa507b2124a2c0cfd1042a090c2c090cf21c60dac91382d70be63fbe3748c1e949302141f190e107b2435403d90d31fa234bc86580ed08be017c0d68877149203349cd4fd1853e0a8415182a521a2433c87181df048644f2524cd2f219606b41bc808507b243541f190e100f6434c02780ed08be1ffc03b82150486160486690cf21c607641b582a3263e0b5c2f986e91491085e10b81d90546117c02f80ef019a120c23e90df21b202147e890cb035a168c43b884b1fce0f649cd90d49fcf117c249939b1f493f4622f8d2f1fa220cc98a81fc9fa30de42c88fa1878217e48704d279a5e434c077822d007a01bc3ce8bed1a4e433c7b7c2a303b207f2693cd2f21a603bc116803d00de1e9442987a3265a1e744a68d270be60b4c8718f09890611f486f90d92166369e273844485a7434c11680ef054a369c3778fc105a609fc8684d2788b603bc9bb90d908fa438c3778429885212622dccf1b1e3a007c01a81e303c2349c0ef80cd01f203f407d90d3052a077c868827f21ba436c86585a7006a3c7478d83cf07a2141430d85b921c208bc5844d2789e20f3c0668bea89c32efc27090d2977f09149d644e181f24e6c86a84e1219a28d4867824300f128d610b8a350c0620cc98a93128bdb4e6486944e181f2137427090c70bda4e6c1ba90d489c3139c27090df273211d48698fd121b517b607c8149003a49ac5f590db0b020914869459186f2119485983c10b22438c30190cf04864eb22c8c4dd0bda13845df90c689c3137427084e721ba437c2d68590977f03e415f92a88bdb137424190df09ce431c0a4801d2509176e1ba8d2f08be008c28785210bb6434c07786f10bda17e486782bd177e11f486c84951ede44925dfc0f9104f018406c465f81d201ba2f6c65f0781148628787e121aa0dd431980f91a5e117c86683b50466477c867823f17d64b6400f89eb0be656941e08b2510660d04add450f8fc243541ba90e30dd6143c86644df81f2018429090d506ea3f9c86990cd09be438c375850f84663f3226fc3b5219a43541ba83b90a3218cc0118d2f08be0acc7d090df09be0efc4168827224a4eac86c843108fa4afc69085ed0a1e371a290c02301f201840278fef06f243642908bbf08fa349c2fc90cf057a0362693c0f91a5e018422f83c509be2fc486f4521809e) (ReplayFast.packedGroup 6 0x432407490db08e2436423a90df0aba11cc87180732196067c07590d3037641c431541bb80e6432c86780e921b611cc86b860303762b32077c45b065e433c08a90c9002e03bc0d881a921be432c241847f08ea01cc87190d721b640443018d2f1b6103be22d80cd065e433c02e81152192020400b801d1e3a3c6c21287ed26aa4d643e6931510de4d3c0c380ef21c60a7c23c847121ae436c3018319002a0dd498890d5042a3e7486982750d0a3c3c36590e10dd201ec181842da032404213ac033006209d492f842c863303344519028853f04548648081002e116c19790cf00ba10943e69359030e03bc8719355269e0334082801d0062436414f827b069a4b8c86f847f08ea435c86d860326ee40a214fd0d921c6116c040801700ba4d640c39355269e1fb443786851f060a7c2ae90df08fe11d486b90db0c060de436583c1091a105a14fc45b0066007420d841906ee10c41d890d481df116c08280310902120c23e90d721be43642ae92e306f203ba114c2230452434c7f3901083c73c7478d829f21be11ac23390d721b2176c0f189e8853f3c7478d829f21ae117c86d831908ca436218cc6e5094a129c95f873d0a12165a14fc5070bb50806012802b01b603a406c847721b5051608b8115006611bc231846d21be436c86b92b10ff5047630f86250e7903be20d834d2025030e19780bfa18e16041004017802e0cbc86380ef202a005a05ec145253a42ca05cc3e51492404200bc29f004a00ac01890cf05560a8c15390e321a6434400b80b904ea05bc37140b9a19e0a9c86880b906ba00cc0158025003a0c6400b82ab21c600c478e8f1b0d2602f486f859909865054284811c817b433c15390d10556438c34a90d90d0a02e41ae90c9069a0a8c869802b002e00947ba90cb0a0a436c06180bf020a00cc2d1855d25c61f3c0c38871083616341bc84dd2aae435a05cd0cf0546434c015829f002e009406c82a721a200c440282ed1ee1005e86782a721a20a8c86982ab21c60a7c0188f1d1e36005c3df827b062e432c3498d7f066630b200bc2ab21c611f486c848121ae0de424190df004a141486d82a721a20a8c86980c3017a02e4082834d06ba43242ae92e30f961f3c9a781871ee6435486681d9002e00f4808807b14923e82282c2ab21c611dc41a44f189ba16842d190dd219613ec03990d720220f9485941e388fa1a4469841e1a11a3c7478d850521be07840f184f121ba077c01a801f07a2438c86882a9010603a4066847921b21a8434385892022090c5f545898b42118c02c83fb1bd237bc6e784990b121e4a846c03507a5160e2fb82ab045207fc3f588531036160a02dc05b00ba283c8635087a6c641fe07f84e093f308844fc414b89020acc7f3801b0046052c87049bd804643821edc0e9219e435c0ec93110fd6214c03990cb07b626f437786eb21a601ec870507182064c82403c2b3100d41a6039905d82d6404282cd313219939461f280e9055239440d981b1035a431c86490cb05624064044850f20b2085481a90cf0482438412c90cca0b33c7478d93a49ca30f94074846d00be0aa404188770f3a394280cc36f09c13fbe083847b21b24ddc62787a507ca3f360748e51a19a00f47f7425f85523942083c0e90be6041c80883e51f9a433c15782411f824a9c10982ff219a4344241847b03ae09f401e90e321b20aa4343825f0fe221ec7f7c23100dd3f362f986031f47307c871410780e6091486581070306436423d93631fce433c159860321c53c267a890d09c6f0a7c1528e3682370d6c08d4e379fce434a10ec21d2199297627d90c681d303a40768a5c9b63089498d40ef81de4042626c46b21ae11bc2338c1da1c643641c193b097ef079413d4bbf913a404254cc0eb01ce2976865807320211b3615286cc90e7435493990d69063186c10947ef807a433211cc23921a51f8686f91ad21b11d8e2378243047e438486982a50dda03ac1b592f1265a0b5a366c6ed05ad198660e90d48cbb019c01180d91ea20a7c15d82b121a2433c86981dd127607fc07387eb10362fdc3438e3721b1160e155822908b611fc23984790d9a437c86d90d907fa03a454c8583093116465f59010804f077c86884dd006a00b401382a921c616445f890df09ce435c31185db890203122c8c2a12032434a2c0c0ef218d148611890cc8a1f03fc690425988be00f41fe865f0f4a214c074850f21c61bac12c450f807a0ff432f879d129a3c220bdc17b0ae6105226fc24309bd13860b290ca89bf1114100c157202103e686a83751f9903be0398153219501ce287807321c2433c9d6821509c2137c86e87e101de435c5df928521a2008401c90cd076a077477d95570be613ec51190c70fc61f6c0fc827f20b2434a077c4df21ba160486f87e121aa13849d68215219e01cc870802301f201842fc83dd06ea11ac1e08833269e4c544278a2321a20ae410090c71a423e8c23e90db21b2148486980ef0de21252100d0cf275a085403990e10bf2137c86e87e121aa0f741ba858121be11ac1e08833262a20c494d82010022297226fc07321c2138426f90db004601842bec2bf1f45137e270807321c2008c07c806109be435c24080d9057e13863f0807321c2433c87193ad042a43542be859121ba0fcc2704591a1c615f486a807321c2433c2fb93ad042a)) (q (ReplayFast.packedGroup 6 0x169c312469380e6432c0c190d9001a1a4486a804f06fa117c02f8fd10d264d3c62083be8d2703a4006884f26aa124c4cc81690862052468390dc8d23117c7e8800d07b20dd40a490cd09ba0efc419931525ce283a212c45f07b2250a10bc0732196117c23e848321b2437c0c18a490b463fdc87040b9a1ae433c86681d90172438c7c5931120222f6c039880321960dac50840b985460b0423e90d90906437c05c808501d2116c10b9011007a349c8c88235835a432a0efd0e308fa436424190df01720de4042805f01d2116c0ef90d1054207849aa934f1b4e0efa0acd0d30de22a64240847921c643640ac81df219a43441178f5482b311e486c808508fe437c24090e315320034109821503c20564808807321961d8c222415987fa05620f0c1b30889056602c8085054a116c80e91911f4a00e41bd929680df031486f846101d2433401e8159090211e487190d903c243841fe82350dd601bc4c087a521aa214c1bd84990b4243741e9831d89f622720f0c24103c220c2062c47f018a0abc0acd07f210e10944de40c5940211fc869831d018a141c0ac431d940243741fd80e9006a0dcc1bd838321aa436422e831d042a3f044f590d121c61bbc426431d86f6435401f838321b2280486e83fb08fe03a403789810dde438c15e831c8c4b437462990de8c3f0a8c43d8bdb022918761bd8a991fee126487086ef2762438a08cd0d5007e0fec11081191302415a18ec7a510a61e74412845d24e243547d2803f13020ddc18e84170dd225b4871461987d20fd4439460f8b8e17ba2edc03d054a2a6481a806f219e1e740329281054a3cd481a90d1056a433a2c8c2bd0c2e4a9a165c59121c2121c1658f5b01fa432c0b290108597434c37e847705960afc30780d9011643442ed90cf0c2e1b92307c06100c6056480845db843e437442385db06d641a486545db843e0a8c54c8bdb10063444167450986f64ec2165c6fd08ee12bc25690d30b5616c486f90cb189a06b41b582cb219e176c2f9860f057e1b8428480d88c1f01840318bbe8597434c54c8065057a185c95382b50dc2085416545db953241140b290d12022022c15c88268b23438437e8477020641c4808850f895e05ac86e85b109c114265ef8ff10a9219e2212c241254d0cce0068c408403036c07490db00462a64869880721c6103406c90d708e208041bc90d886330ac41b792c8853f4bac86442758292431a100c3eb1e61078e081880683770034016801b005e023401190d921c2119486b86152615067e3018f9d02f73ca495183c682e30764866400d801a02fa0aac36f0599051623990da82331ba43778fa2822f01cc0aa90ca822b08844fc80ef800a07f200bc47f08f2437c2ae90d8801b003400b80e7857e438a00bc00d002e02c615890d2802f003400b80818576433a00bc00d0196007400b82150442164200bc0b1001a035c08a90c90102005c01980e721be11bc07790d718562a647e18105856e4342077ca990c06410a075c171232217cc01f905081cf00cc073846308da436c0cf90d681cf017454c80b1001a04548648081002e1fb498a82b7157a4342058c00d01ae032c08a90c90232045c00b8033004a00ac05880c1036206a486f90cb17e201cc7ba82bb21c6404486990cf0442039c86b90351f160fa486d90dd06c61b1a073cf1d1e36197428390e10c1e0312006c115219200cc073810521ae00340d88b9321bd0036015802501ce036400690cb1eb603bc871850f21a61bbc23180eb01b60cbc8678115219202040bd86c0801b03bc87181450019067e28387fa82f7041486b80e7006630aa006c115219206a4073810521ae00cc615832f219e017408a90c90102005c015802501ce036406d87ed10de041486b800d21b203bc87180eb0232045c0198f1d1e363f0c8688d310d0a1a5c365873d14f6142c87086190189041607790e301d600ac01280e701b2036c19790cf022a432404080170c0611b408290cb03522302082c0db00e63d6c6979035202100360a3817b21ae03bc871846901d600ac01280e701b2036c19790cf022a432400b8033018a17cc082800c82f703bc871832f219e180c0bd40ef81d600ac01280e701b2036c19790cf00ba045486480810232045c00b80331e3a3c6c0cf868503764364100833303c61cf434990d1028e077442387e317b62fe43d3935504c205dc07742019e363c7408b8119033e06ec86c85f30c3a05ec86b41bb8d220ccc39e419f81ce046408b80331e3a3c6c6fa85f30c3a435c0bd8d3121b105ee075802b004a039c06c80db065e433c08a90c9002e11947e581a9219601cc7ad8d2f26364042082c08103622302077c6850b9a106c2ed837921ad03ae01580e7065e433c7ce90d31fce03aa073c32f219e2b9407340eb844a4042073c32f219e039c07790d108b6017408a90c90102005c07590d708fe437c0d8930481d703ac86d832f219e039c07790d108b6017408a90c90102005c082819f21c6120c23e90df21b206c42ae8379084a4d643e6818702f5067e0ee845b022a432400b801d2622180c3f58fc3189e06c418c90df06f211ec86c40eb81ce03bc868845b019a0cbc86781152192005c0158473186e11d486b90e321be180c0d88fc281cf0cbc08a80e90402436c075901101ce039486990cb06de1b1c83490dc81d7) (q (ReplayFast.packedGroup 6 0x4e2401e80ba804f002c808823d004e438c01180c3219e016c15880d881034b94109407384b2436a02dc2ab0046002c80880d708b6016c02e90d7081a436c37581710b0501761f5931a80b7002c80891310401009e011800b2022078c15990db01b211f486c848121ae4ddc62787a507fa3f32005c0f90be6009c005805d21a5002e07c85f30102435c005816921c2016c05890da80b7009c07c85f30102435c02d90e302d24384011806108be0f8c07382bd01b211f410b90d9109e0de482d4027820a433c2228105219e05a487080fb21a603f486d808121ae0f8c22f80db01f217cc02f80732196018400681ab022e3fdc427884b269e0f0421283c5001e0de486a887721b2013c0138786822f016c87180fd21b601cc865859b0b463d0c86f41058102435c0b490e101fa436c1f1845f01f6434c06d80cd019603e42f9802300e6432c11482a30296045a07cc08121ae05a4870802300e6432c07c90cf0bf2041406580cd01b603ec07e822921a6436c08b82a308be0f8c0a5c5a721f64a92082c08121ae05a487080f9219e17e402d90e3004601cc8658061020a039c86981e30566109c86d80d921b2117c1f1848306f2437c1e09279116d039e867808100b6438c0b490e10046018411180e701b211dc05c90da81cf016c07341058102435c0b490e101f2433c2fc805b21c6008c030805d21a61bc422190da80bb020486b805b21c6002c0b490e1004601cc865806103c60acc21390db01b24364074845f07c6120c1bc90df0782168c9a7884f00ba124a07cc05b21c6002c03990cb1f8227ac80d90d1003e43345f580830102435c02f816921c2036c07d80fd21a6436c150827f045e117c493408180b6438c005808101f2433408290cf0b7227aa082c16921c2016c871814b21a643341178105109e2f6c7b7410581f205a4870805b21c6052c869808101fa436c3788a99090204141e840f982d2438402d90e30296434c2f98623219e0a8c11180f910062f6c0b881fe820b0dec1c190d521b20fbc24a40f980b6438c0a590d302d2438431190cf04460a8c04080fd21b61bc427e408180b6438c240816921c2008c030886280b743340b490e100b617d486b85f7219e17cc0058081019616e4109408182d24384005805b0be617d486b85f7219e2fac50d89ba80b7020486d816921c2016c86b800b01634be486a83dd00164be40b490e1219a0ed41198b5d2b4a2d7a040c05b21ae05a48708d1321a603ec375800b134a433411980f880b7002c0b490e100b60334239847921b6436404089a521aa114c7d295a5076a0fbc6d7408180b605a487080810016087450d90ce810301cc865847f21be11cc86d85a3001602042db8b9a810311e486c847321b60334005816921c226941da84531f4a56945b6405d934a3e9202dc16921c2016c11c805b02d2438401180fb26c60874867405b82d24384011805d219e016c86980fb26c5016e02e90cf0162437c0b490e10dda0b0435c800b004601cc86582bb05e2436c388901b00b6118c04040b182d2438437682c100461ae400580732196018423781ad0576036407e805b21b61c44040c92f06d64bba02ec16921c2008c71b805d21a61bb427e880317b6416202ec16921c2008c058400b82d24384011800b21a6017407490db14e6002c869816921c2008c04080b185623f9a040d0d7042a002c86990cd047e433c0b490e10046018402e80e921b6078c87185f726261fac627800d08e211d486c90df1f6e22d426e827480bb002c86990cd047e433c0ec80fb042a05a4870802300c202047f3845b00ba141415590db21c6052c213893b21ae43641f1837926460f0202ec16921c2008c00590d301023f9c22d823f219e085403990cb00c2017487181e30296120c86d90d721be0f8c2fc81ad254901760b490e10046002c86980811fce116c11f90cf00ba433410a8073219617dc9898bdb01624d540d690df08ea06d423f90db07b64372058d0e1219e17dc35c808504b6436423c862a810302c4005c16921c21604871802300c2002c86d80fd070e11cc06c90cd010205a48708a9903b22a7c13f81048b0305a4870802300c2002c86d80fd070e11cc06c82c1057a09221c3c00b21b603f40b490e1004601841c3844321c50e1e86b800b21b608540b490e10dda1b7407c400b80e6432c6168a0f02d24384378821500e6432c00682a30016431c2d3811721ae13f44048853263243741fc88b7070e437a27eca9900e6306208bc2a308be0f8c2fc8ff7109e4d3c5ed8c2080170a8c54c821502d2438403990cb0356002c86b845f07c640da005c073219606ac151805d02d243843788a99042a002c08b90dd1ed2117423087e08017021486c8073219606ac15187e5101e13742f9800a830703ec03c41698b0218cc1f084dd0306436c16590cd21c605a486e84fb27324d3436e90d721a6090c86a8a35219d05a603981692195060e03990cb107a060c2f6442788fa0acc7f343e1801a05220c1c0730306435c865800d029213ec0b490dc830701cc865818321b2003434890d500c2013c3c3845f00be03a478e8f1b06d6109c1f090dd261a0524866821509fa13cc98081e521a1109e03990cb0306436434890d506fa117c02f85a71fa203a4349800f149621dc871884b08fa124c21884268b4f01cc865800d0b46) (ReplayFast.packedGroup 6 0x784152837908ca021454c800b202201649aa934f00e622d42224073854a2a64042800b202201649ac81871e4e1ffc270806f854a16c4363836905ae1ba435d84a90862105a01ec465010a000c86d8065004e2a640059011007a0b2c87182a503c21fbc8c8403d804e2a6400590110046036423b90e30bea1bb4705932d10d61b341a386628007019401382c10016404401e90e1004608ec1fe80d900de056486b8d1321c6120c23e90df21b2078422284e7017a42cc0018c4f0f4a039a037c00b202243841fe80270de208ec24382c100de435c311871104162d8a037c5f308b6002c80883fd004e1bc411d8a991a26438c241847d0db2437c86c937710664d3c996884f1fee22dc2cd90cb03aa0da43bf82d921a209f4415403d804e002c808806f21ae00f42f9861721c601cc11b800b01f24042039c6ef08be002c80883e515321e743d2894d10a610a201ec06f21ae009c160800b2022433401e822d01ce1e8c99682d309be084c0ef92a680df009c54c800b2022003430d80c5219a437c01e822d08c201bc87186ef020a03f2037c61b090202c2013c00b2022434c01390e10176039486d8073219e0abc30d806e80e7002c8088225219a039486d90d30176019c039800b2022041c3ce8bed03b64c4c86890e309021e42083c00b202200f4006865f07f603f60ab80fd21b9039686980bb004e438400590110e1211cc28740c382d6437205dc02721c2002c8088f1d1e36435c05d80c305961c2487180e5219e05140aa82b105fe085408b810709c105561bc8375040a43620a2d25f09590396072800b065e0552072c02721c2030c38480e5219e090496e40e5804e438406187090176435c005901101ca436407490d507be435c01390e10176030c38480e521b203a486a83750596438c572811681d3110425640e5a1ae009c06182cb21c611b48708709017601cc005901106f203a407290cb020e0f04416811717f2085418182fd055a09f486881dd04bd045e4f690cc820f002c80883e9095e16c486e40e9810a009c06182cb21c60aac86b846d21c21c2405d807300164044572931b07d212bc86e8a150b62437c86581ad1181030e05d90d7004e4384005901121b603a41f2810721a2022c3c89363219e042c061811682170dbc9a3410784a6041c86c90d70016404486d83e50176009c870810b219e09049d1859126c61a840bc90e2821701cc005901126ee20cc98a82251445041e86d810b020d045e039800b20220ab4181821500b64332083c0bb011a4d8c86790d700e6041c87181171e0a434208bc45f001640441f280e9054e36c2085c0bb011a4d8c86790db21ae009c870800b2022030e37f80c321c5041e005901101870aac112800b202203a47a340bb80164044290807321ae002c80880c321b602ec23e90d926ee313c3d280f98fde039a05dc45b21ae002c80880730186436c07483e511723c7c01380bb1e3a3c6c8719311219e03e486c847b21be394486892ff0ef103e686b800b2022030c86d802721c23c7478d840b090a3bdc7f740c3804e01cc05d80d721c2002c80882cb0e1211c487182ff21b21fbc38480c3219e433498993a104fa3c7498981d90fc607e45fc85d90d06097c577829121a102ee06b80d501a243840059011042a090486690cf007a02ec87193130fd62fb4627879d01ce436c1aa847121be436445a8fb70666431a073c3e50cbd02ee00590110596436c07483e500b501ce01390e10016404403990cf01f20854866803d028a435c30186050bfe02ec87182cb0dfe3c3486d827d01d20f9422f810701ce197c86f879d0f3e25345f688250fb607dc18f816908fa4364042837921661e0c27184e70f761c7c448810b108e045a0b4c60321c60acc2f98f1d1e363cac3704145804e43842f9814521b61c242398f7d24e640ac257880f08ae273c9c341458016404401390e101f2433401e821500e6433c2f9814508b611fc23c848121be436487182ab029643541bd83d302d20fec18e90dc82d30214074800b2022003478e8f1b0cbe46443ce81b30362253486390c90a16140c27884fb25d60d6c26b930f0e7a10c42f283ac8297121c1f8843913020ddc32f86bb0f3a209420b41458be60ac405841178d16157420d40fda632431a07cc073219e17cc01390e1017603e4871860321ae203c07e90db0e123df49398f1105f903f605d8f1d1e3603f4156937a820b0fec2d08ef50cbd03f6074802721c202ec07c90e300e6433c30190d70be6203c86c8469010a0aac005901121a2077434380fd21aa0dec93883d31bca035c59790df274e09f434e825f0b121fcc86e92f114b903f6343848708d200fc1f8843906ee0e7442685d9174d03e637f82b30605039e10d81d9007a197c0fc87df0f4502ee005842c8163019c06c802f07a101ce2f9802721c209041578fc100e6436c38482ff05361acc33e40738be6009c87082411f82434403990e3055e4a9c05d90d7001640449d183e51ca2437c083847b176a4364343800b20224334120823116c101ce12086ff1a52265435486de804f002c8088023004e17cc7ff80b1219e019484390cd0176435c2fa90e303c601ca05dc2af0016404403781448163009c01185f70bf2438c86b82b31209009e013800b2022019c86b83eb133e009c033806500c618cc2ad94cc80b7)))) (q (q (ReplayFast.packedGroup 6 0x48c0928a76818b2afc0908cb28187023423d80d8818303048938161209d03060a68157207102fe2bc8e90817b39bc2bf8e9681773a6cafd8eb8817302e48c2815720d502e60b2815320a502c63a0910a80e733b431e8cf480df06544fd405d861207cc1ab825727be063c1914059897644ea01fc6b30bdd00f63549269052e1ae4886402785ce0dc200bc64f0bc5005653f85711c9d004601b925719b5003ea809420801b1ad4432400b8d662b7a003c80102b605ac0b140059f523eac9dd8df080071b7c372847d0d3d000605f80030016404483f83e10002435c27d90dd0016404400383fb000a436a003c3e10002435c28390df09f64374005901121a60cbc867800301b6187c427800521b611842d08493093218747fb8fa50dde3074870400587c2000486b84fb21ba002c80880030202059c8654001a1a60cbc86782a30016404411083e109ba00043ce894d17da001400380b903fe00541e1400787c21374000879d129a0014869832f219e0a8c005901104422fb486d845f077e00540fe400580021e74869832f219e0a8c1f084dd001640441f283e921b6437405c84f7000a437a000d0d3065e433c1f084dd0002437c27b80b121b90006151800b20220884001846b000206b48658f5b1a5e039c08a80071e061faa000c00301b6002c808805902f602e486d83e515e60004073400588d6253400180db0016404402c83c5078e0f940078f5b046a21da001c00d00ba435c008800308fe437c0d990c70292004402e90d7000611fc86f81b3218e0f3400b400380de00f486d807300ba435c03380270006433c151800b2022088401f879d17da211c0fe820321a200142f9808b2582277406c90d921aa0ae40a590e2807f01bc01e90db00ba435c0059011004e000c8678221007e1982037c05d21ae002c808806f09f6030a037c003219e017486b80671ea243440378011218e06bc0d990c921be022427f84f511420362037c011007a436c02e90d7001640440138003219e005c86381b321be13d486e92710231005e01e90db00e6017486b8003219e009c54c800b202213ec28390dd21be0fec2d0880f0c3e436442784930c3a3e92008c06f21a201cc02e90d700ce009c00190cf0546002c8088a9900b200449aa808521b211e47a8401180de434402e90d700ce3d445ed800b202201640138a9900e6000c86782a300ba435c23c90d9010a2df43e4822108fe437c7da87ff007a436c24090e30dde0b5c1b4806f21a23dc41a6835d03fa4324008801702f901be03980270006433c005901104422a64696403f807e0fc432f403d807a017486b806708e60b2c0118862807b017486b847300ce002c80880270006433c1108f5121a200f44658840807b017486b847300de17cc1e88373007a436487180671ea2434434380bb21c201cc78e8f1b082e10c45c784ac80df00f486c90e300ba435c239806700de3d4486886870006433c0ee8073004e0a8c00590110442003451187e30fd62fe43d3881b04c21b2c1a686e9095a10c420c8177053d01be02e90d708e601cc03380270006433c151800b2022088454c806f1f863c22037c0270006433c1518a99007a4364042800b202201640399359030e438c79387ff00ba435c239822101d617cc1e8902b0c320dcc86e84fb218e054403790ca8177438c02e90d708e601cc0138003219e002c80882210cb902c6005905c807b017486b838308e601cc033800b2022009c00190cf04422a647a890d10ff6203c2f9803d1446411486a8bed007e1e744fc83f521ba13ec8d690c70366437a039c05d21ae01cc86d80b10176438c234905680e701cc86f805d21ae019c231845d21c643640468bf08177017486b80670162438c23490d9267a116c7a88f5d0fc902c603990df00ba435c03381bb17e101ce02e90d700ce1184237846721b6438c86c82bf26790176006805d018202c202ec0bb00e6436c0059011004e2a6400190cf0546088405c805d0596438c98d83df21aa080c3f5881b017a465486c84711dba03a43428ee4817b003426e814304e902ee00680b1817e310405840b98c0602e2058c0bf00c602ec232846b21b202c486f40bb80e6436c0138003219e0a8c005901104422a640bd819f017317e416590e2816301cc86d84750016404499e80b107be28544ec84aa816301cc86d80270006433c151800b2022088454c903521c60b2c15c85f921a2288c3f58bed189e1e741e1800713f101ce1dc80270006433c151800b2022088454c8f8b01720f9422f90e3263617cc2fc90e100e6434404582b901b2018c86380b111b601649aa919117b603ba039c003219e002c808802704420a8c22f8a9907ca4c6c2fc90e10be63e2c87183b90172077415f80730162431c6908089011a432486c83791bea187c34287f1108209840bb841a81633c7478d81b321be1bec60f40738006433c0ee808308be002c80880270546088454c80591029000e15d8002807b03a47398edc80070194013800b2022000c86d933d21b201cc86b8237007901ce00190db00ca11cc06c802f0046438430d8f00807b000c86d8065004e00f486f8475056a036486880230596438c343807300460b2c8718475004e002c80884af142a176c8664073a1a22a6437482c9219900f600190db004e002c808803d07d60fa416590dd21c6) (q (ReplayFast.packedGroup 6 0x501a169cdc31baa15fc6e642cb8fca4ed422a40e181e63c82049c0e1143e024a164c72d27990aee39587390e62056a15cc13102564eda15ac6b92ac10ab616082ab890e1be214fc5a524a50a4635792e0850705d4024427f85e60b7a13ac6af05c909865d883952bad097e35f88aa847b17149978627057a08f208bc20f03d1004e009834a80e7023ca2a4013802633b40398cf70eaa045c7dc82610b7601cc12f8cf6802733e4130807319ee045c2bb801319ea508c469885f04ea121c2dd85190a92151c6588cc12652323213ac01319ea045c2bb8cf90e9e1afc13a8b290c824ada13ac26100e633dc08b8577002633d413a8cc11fd6151c33a866f0b7633e46728ced090e43d213accf900e633dc9eb84dd191a01cc67b81170aee004c67a86df19da27c435f863f077a085c91e867519c909860398cf70eb2045c2d6807325a233da0ffc54909ad01ce0ff834718ee25cc4b88117134214641a48b29022e004c67a826100e6192467291072ac1098667c8997022d08fe35a92e0847b120c371423b8b8a3e3208bc23b002633d467c823d047e14641308cf724ee23143cb86f9058209d463b8ae9022d08f60098261047909d6130834719ed098611f825f8a922074658425b8efa12c437b42598b0a1f6211fc23f18ee4d4c08b423f868e4b5c67b423daaf233da11dc487103a32c42d985b70a9233dc0ffc25b022d05d635a929e822f29d42b38cce802f4e2ca1a40139292005c0098cf6802f045c25086ad002e31dc0a7817515dd005ea5883431651004ea858017191a004c32d823d05ea2ca2009c01314ea33e408b81ff0ae6530464f401399f21d8464681170226072c67285b50c9e146400941ff8a32004c53a85730476327a009d277118a20e400b8761191a045c08981cb029e3394a628487193e0e542b784091962004c9704017991a1aac35686af19ca327c5e98cf9047e096400b81ff198108fe08b823f14ea16d412dc1cb2a1508fe35693e8847b25c44b986330e261c3464684a7093e190c06c86d719d908ee53a823b0ae232c211dc175045b1d0c61f417594ea1dcc3e2886718c205d466741ff8b0a333a0b9c4bd01ca336a08bc1170942327c4e381730722045a0b9c74302e6045c2d584a7047e12ec8979283182d05ce646825b0a8233da08bcc8d022e146412d8cf70a5214d466081731961045e11f81ff0e1618cc12d8cf7047622fc930822d0ce619b46728c8d19da16fc9458c9f0bba0e3c1cb90a9196211ec3a1943d022d08b6594825b069233da0ffc25b19ee08fc2bb897112e61ae424181ff0a3233e497986330e2608b494641ff8d72096c67b823f0aee25c44b985bb03fe18cc11e8cc102e633e4658892b25e508f62dd897312e208fc0ff86330d72096c67b8577047a4bcc67c417392e625c411f85bb03fe096c2c784bb1fd244bc12f870f1bea1d6c30a86d702e63d64955425f9f624b1412f423d84b608f467b422da58a0bdc116411784b633dc11f857712e225cc08b870b03fe1ae42dd8519191a33e469292f30c9e33941d29524822f08fc4b88973022e166212fc2e30459045e25d8fe90a8644bc2fe84d50b7606741cf89092556045c9d8851284b7273c9658cc104b6152465884b5191a16ac28c823f0aee33b43a983bd25b6217443092611116097ca5a870b19ca18cc2df8f7884bf33b464685ab047e1ae4130825f19c909862df86390c0d096e646825b1e8a339212fc671296a120c692425b8ece33b4660823f12e225cc1de89f104b6327c25085bb03fe19dc594852b00da4eb4856425b8ece33b41de86390b7e0e545d8888110761dbc33b8b290a56101200bc51919f233043a883950c9e005c6f592f3293207bc45e86b90e3216fc594885b19da13a433683b9289509662a189c6847f1ab44a4423d8a52323211dd27719f108e635982e7052d08d63339340846757fc61d422f8bbe3fb40fb422d8abe2d34594834518ed08a61148eeb0d8a3bba114c6bd0d7e3b9a113ceed1de61aec77842238b861b1430442218d5e568c9e785fb293908763399140842f16fca11860b2709081635e85e1251d080634f869905721b920ffd2fb0e2507f629985371b7214ac71741b389a606ca0cfc19f0506439a0fcc05509a64acc09e41f786120c8a0f1c335057602020f0c6a7253d077e352860e829707cc930880d2a96177a0a1c143029507761b092ea83b71e643c041d98262134cab541bb81ca175c961801f026d06d68508437213d065e8009192831f063c0cb8b6c83670154a2f83b2833f023c1419187050a46320cbcfbb031e0e4c5ae4195850a0a048ee418f96aa3eea0c3c96102460484657417d81e602b20bcc6bd0d1505de11f821282e3068c02881a082d7095cac741698a520ef4a6d92de82cf03cc054c0510151058e19e8cd482b70e141e9415582aa065cab38e1082ab37340aa8e9a82b3147476a4155892212347108c9b1806385c70c815183e620da0a1c2271309001600293c30286193c3218ed882874f0c0a18ee082972614112821920f90516390872924bd050e2ec93c31621005e00b864f2a6d046601a827104f20ae452d41178942511a08ac7f90bbd041e25d84bd1c6104163b8884881fb1abc177871281f31b4c62340ef874e1362075c6b5053903a62b88a9a81cf15bc70640e58066008409b40c5818a) (ReplayFast.packedGroup 6 0x19e085806301a61e3c06487430ef2072c1278025003224f40ee81a280c7093c06a80d302860bd423080c902660dbc030c06300c201bc9a384d300cd04ce12780d302160324032836f268e04cc12dc34112ad032612780d300c60184064855506de01ba064c10b01a6072c0318061004a00649a3806f027a272c2a840658216034c031806100ca03242d781331c6a15440e5806e819301944e8824f01a6050c17a8a2d134e042c160878f01aa03240318061004a006426281cb0b5616bc3bc806f146604f4269875100ce121c256825b0d4e1af451340678a8e019c03091810b420f641f8906480cb093c069814305ea28b44d382c101aa019c0328063004a00641c982c912ce1d7c2c185af06de28cc2898577027a169c269854303b6151c23083ef23010e4e4d3810b01a61e3c27289c31c6a072c7c393750a8e0e4c1cb89b90baa2822272c9a70216093c069814305ea0354797813308c21392085c0d3049e00640128ef9026e042a2f1c341002516be127810b01a5050e77c81428a4b15c44744143828616ba127c24f01a614942f18ae90bda15522f1c24f0a4a178c06485b103a1178e1b880d28a4b14940a185e30b5f16bc49945e38bc6093c06980d501922ba44fe84ae8bc714940318061004a006409b80068a4b14942f145ed8f1e4d0c97045e3849e1e3c2f193431f0d178e0a1824f1266178c3a2878f0e061de22f1c0d30e8a1e3c0338061122a0dc43bc85b1205a15046e845d58f1e4cda2c0c5bf2931093e0a180d3049e178c2ea8ae90b01175603080650ba9178e12780d3004a00645748ef9026d1686033806300c24de40cd85a1233114960328061048d093e0a1806500c2093c29285d5a5b2091c2d7c3411219149612785af134e1396272878f00c601840608491091628b411689b8849f050c0328061049e091c499424f89ca16bc0a1806700ca018c03085ed0976175429d85e30a4a145c2bb8341121a093c31989c112f5178e06980c90bc51756272806500c22454127853f0c6617522f6c5af01a6032426285e3826617860e883708b5f050c03280610b5e1784272824712311786069802500322ba409c45db8aee160a2eac583132e26aa2d7c5af00c601842aa80068b5f018c0309347000e16b42c185508abb019c030936b22da459c1ef90388287157410a878f00ca01840a1862f0b5d16e6118822523b116be3bc85ab80ca018c4d9455d8aba089499545a780ce019435c86bf28ea28622d2c3df239d16861f8904a8b2350fc2ee40eb814a03aa2c4c6b315dd160e033806500c60b247cd40d381a61f9c64b458191fe159c4f340d381a616044a989768b030ce477c80d313ee2622069c0d300ca018c16489670abf51f41b3455d80c24cac10c855b843e41ca2a3c06300c214de4ef90490a67054c83145278d761bca291c5bf0c6a1772290c0552b79017643c88830f0a1ff4409805c870f0e1c2908edb0ca6379a290c6470c7637821c3cb65175618e45d9437386e642ec4e49230856f0adc1c34373a6ca0dcc858451f8d620e949cb442b885630d20c5c18b12fd064e37586f1243d062e4888193031643ca24ad58b092a3322287c7430a364012285c7fd050d141e283895d277e377c32d8ba88a0f141c6f887891779141e9de93bf0c9a2d92282ced10ac23ada27fc8fb11fa1af448144fda4ae13621c5c38b1a91065e800819721da10f48cf40ff81fe0dbc18044f18d52183a1a8c56b0ae60d42274c4df09c70d1c1a08c7889c3129c38744df9b460ce467d44b18682339a255cc291d95126604593e2892b33842c28cba892739e476144718af615e46e5446fa86e3cdcac7411180c20134088446d83de07c45eb446b8ae615bc54b4469a94615c4a72439987320002233c34117ad119692186ed2431118608184ae8453137418d85271bb1089e114822688bf1284389845501ea1112225c31b1b9214f473f444588aa44a422844438c7216fc5d8443784d617546c5442da2761cdc7c644298a4612e42bc8850884f09ac212c5d503d1106e62880370baa3eb220cc34118dd105e17594f706ee03dc14e440d92b62b0c0908cb687d30d1c1f444098db63c5a202c0cf18a21d7c60843eba6a2048c0908cb487d30ce463143e38672337a1f0d46b18290f7692c8fb287830f0453c834714c50f061a0833915250efe1e083be87b70f6c5a7833d18f10f6e1a1833916550f1e2508712878b0d1c6c943c38c220cd21e0c34306722c921dfcc73067a2d221dac391073b0d04a8f43919b2a0ce467443878e5e1c9c39a873b17ed0e162b98ac88707147475d42238e9e088a141c1e10505085e31a821686ef1aaca6843758ea247ba1b9c3e311d501a63a1806886d71aac7b6435d8d461d5a03ac5d900e90aee39282ba82ef0abc0bb435b929e2f721abc08715050d563b8933e869b0bbc54741998ec206620b3c19d02cd0d2e3528ed686671a8c81d4323897644ba163c7710e521cc436f862d057f120412a42998ee2040415f8c0b0d921e3c22180231ff202247bd85af201615743b989391fae021c3ba8e890532161c1638fc884bb4bb408787c50f1e02247ba81a70562097207bc0f708950c7e959851e863b0c5c6bf42f18d463252172c6ab294d0b8e3b98e548587231c71f41998e920662132c2c304c90b7e18a954085b3193ca3b42d78d5a))) (q (ReplayFast.packedGroup 6 0x183408684d68c1b0cc4355860c8f131aac2f545258d5618cc7168741004618dc96985f90a49193e3198331094a1aac3c887410ec219265178c16894b117c3b085550aa60cc43558633094a051c30646378e721e22306c0230c6617c42f583ab0c1d1496a1e860c894b1d042f885eb099a1cc439c872b03c510fe19886330d56329419886ab0c66149422f864f0ec2044c31b878f087e0c6c09d85930c92061c321937e887f2754319802305ea10fc252928326961272292c45f0a4a0d1c1a48b508f234c342f84525866218dc22f864f0ec2044c01183310c6643e49868c1b0d561e3c1b1849d112614923c7c3a510d244ea3c4c72b0c19193e3b086370662044c19880591571191601186330be20e842fa46378ec20cc435586330aaa0e942f487310d564b82314c741182d15f67a980230c6603f6936857d01f9183619a95271c651276252849d01b1117ead18330878b1c0c356864508bd0cc631b83310c521e243b083c50c86183231bc64f0c6e0cc431483471a851e266c986431a811e1e38186ad0942520422f46518ad215ac6fe46458d724ae21f0d2c317cd09b6175826c86630d841f086290c660cc432882f51b6a0f1c77c86448f0743fc3c0ce3b0ace2aea3bfd0ff1c7919163228341112d1bc61a08cf28d170074055433187c218a4011863306620d8c32882f50d164b647bb857d0e261a8c35686e71aa64a82345c6290c8a1bc4321862c8c931d9c8bb45af86822c9a198c3e10c6619447cc82f50d5a0dc4388810106624b646a981d086630f8432883630c660bd4388868b00463e641b885af02021ab431487610492074419783310efe1e042a9864925fa09423c0c4bb0a2d1dfe32286f10c862262322c6370c9e0d04645449389263a52317c56f1c8d0b6616c862f05b219145ae41e783ce1a72345c02308e61a2c06c476f86c60362314c6290ca33be43284767868212523b1c5690ade2daa3abc8d716411946033864f0ca21d561a08b1880cf1d841a480668e8b01c41ad4727809a1362390c7430b06186209ac73b065a145a096c13502591c7e39b82b909ad1c662b185691a351c362b98565156d1c0e35694be8c57447426b43b18646150c1d88efc8c530f84314870d041618cc38146298c660bd438d45cf8c5218ac2e78bae8e1b1d84acd864f07391c0e3f38b0f04911bee2b894c887c31bec3b08ef906820f8237ed2d50341106e3b8841a8df71bec77c84b08df7195477c862c825b04b401b4403868229c20a0c58509720cd40a084028def15c42b18aca8de30d0467146ed868232f2375c56b0ad237ea36ec56117191b5ea5b8a708da70c74afa46cd8bf20e2a331c5f90e79188e26086228a8f07341798370845308a43318a9a88d7151c23546cb8ac2374a2aecc870ada2992292c5250ae21572292c525152d0f1e35683c68d93150c77e46c785a615ec2c28dc48ab30a942ac46c184ae05e234fc2e715b25092313c649014a10ca168c6bd05a113160e58fdb0c4e4d4a074c0e909891a5e36c86db01b11a5636c930308f23c5a349c69318ce0cf459e469386720d0c58c469185f24b3a345c1010bed1a1e2b68a868c8b19146ee468585e60b8406c467790f2223c34546719bc214fc6eb466f8e7645d2331c565152918361a38de085d30b6c17480d8857b032c15e9283049510f630b860d22e910ce26b84bf0cc1065e09986a0804b065c0ab8025204610cc21e90208cc34bac0d2465d8cba2c62324c4d709b612fc25e92eb0c91197e1818294855b0ab482a465d83e62bfa324c5210761191e1268c490491190614b829b01ea0c0a027c24d0492013c62441078e6e041a31dd3af04a118be328863716bd18b61a08c8889fb03d4056446b88d636a200cc01909f9126600c8498871700641c5441b8032106a202c01908090ae600c82b88afb00642be4627803226820ecc01903b1030e00c80c28c4b00649db4623803254e207cc01901f1187e00c904c8c3b006499e40118032004230cc0191b7d183e00c8f608c0b00647c44603803244522ffc0190f0d17ee00c8b8289d7006427545f9803231421a9c01906a517de00c94c28beb00647c045ed80323d422f3c0191ee905be00c816e8bb7006479245d580323d622d8c0191e4516be00c8f188b5700645f845a78032343a2d0c0192589036600c80d8806f006401b45838032495a273d16322d2139c89141e18672321a03ac17503c201d22aec56d1b71151e2b8856f152914962b885691539142e12b828889cb07cc11744c5952e159c6db44138042104a225c3391901103e69e833919090f5e39f925e81d3158c074425b84b63f721c9c6b5014a0a6a168c797240a1bd212dc50b1105093e20788f6845315cc2b38daa836b1d0c08241438e7a04ce00c83d6821708a422540d58d621162069c39f09a903261b793a480df50d432a958680cf2eac1a08b2480c335440a440298b9a1aa435087e928f100960da901e803301849ae806f00c2273c030875900de018401280190ed24b442a4813d00ce4d1c00c806f00c200942a4813d0e7e034c3c78029039616c4471855d0766179c3bc406780de01842a48067132101be030935d2342176c26240678032009409e84dd098a034c4c7934703961492032c3df2411018e2e182d080c3042c0648f3900ce034c085806303960324032806104b5) (q (ReplayFast.packedGroup 6 0x18763549424832f12b423b861d01a2065a34dcfaf0d4111c610c908a8007000c34d43fda45a48a41fe90a280ab01541d940fd9f9e03f2032c06508e104e60198021027122d606581d0915f2dfc2b88a4c91572fec12b8d0890d308dc118822523a91b1e83b907907b241d2238c86921110b4e36382d308e2376a451d1ab1fb921a684183d921090f96112806580ca0fc41f2920680cb019490547c99bd221a21b9c7c906e522860ab889d033514ce299819a913b0fc41ef91989133153496b489786b61de243dc1031e0d21de1f2924490e741b402190268a7b1af4455452b8a7a14ac73f48718d624b820c9c19324964874377924090df035c06692a11ff902fe35e86bb1d1502ee05f80ba90d71ce41c64261891a0982434d41b1be5219e2b8856315a521962458e2a817739f47698585017502feafd80bf0175218e88391f490c3378c6f7485da75a0dc2429c54101d1213e7208567157d213630785f91f5902f647983a501792106703856715491f3e3e78e0d0ac23862306c60d15590e162b5856507091c3638687e78fce2a8a41dcac30ace3912412d4e914a9202642085731011205640a8a6d0ac629a240ac5710ace32a23c0ca410ac628fa37bca890ace356a344d261112a4a3cae286888aeb1bdc3c044158aea209420a474d9486159c5c546259e7e189430c424b8d5e092a38fc71f071105a63a6816884970bac105866d04960a72251c909014e128c2dd47f1902a15bc2b48e1a88df14d423745278ae220ea0b7c491118a1e5c2934099931605bc04c80d8861b1fc4af3830c90973a542b38ad6909315bc6014847978e15a45e6407b907e01ec14e484194ce1594536483d94ee159c668483b8ac62a320b4c5c302d120d62b48c6a9067012468b4831958a159c735482d8b8a01a22f8d1090be120ae14d94630539209e03c93312672578a40ec1310256183a40dd2e911ea07bc5e142ad855a03aa40acdff0ad6392a3f1c4910a4d1e6e1a08bc28e5f124470b4435a29210d429341238246049453241c3837a070a348c7e3154d105e3398416870f1ab4acc42d98d5a1a4209ac72f0269071616c838681db03b40e245f586b217d207fc2b101fd18f6359952886b3172431e42b786b20ada321c4bd19b5086e3ba829d0f360a6a0ecc4cf03b105a6321816880b7086c02d480d84824f4a139c273270107160d681c480c71d4c03141c3838629ba404c5671931201e33495a490031ad404e922e85b70a7414d82db04f51ffe39a92e088cb119455747fba6620a72268c73d119e13447d347f9915e3b3a3f9ce9f0ac2159c57047ef8ac215b456547198caa1fbca7c82570e311fbe3f782571a2a158468b47f1abce391a3f7d5511c951fb66ac8571151511962b385731c1d064e0c984648fd7067414a47638ec62ddc2b58b668f7f1efc2b98a288fcf159c6fb47e38ac22aa23ddd3b90ae252ea3d2c7a50f751f8623b86e28927473424947df803e498a32bc6571cb6274c8d447dbaa0a37ec2b28e3a8dd7553c6c340bd8e6e56443074093817a15ec73d4045808a024a317c6eb0c5e385a219c4db1f7a10ca3e9d5ab2b511e263c48ac30ade2ad23c4c5710ae63812366c7890ae21b323d1c7a312b22dda3e7c5650ad63a5a3e6c3a529ed105e35784168f971f2c558856515a11f2e2b985671c210af62e282bc84974cc412547c993464bd484e83ef21551efe565856515551eee7008573157d1e9e2b8856315a11e962b8856f15611e8e2b8856914851e7e2b88a448f3b0a743ccd33104a11bee2b88a708cab580c7514645871a17e231ec3a127e90abe7e082ae8b6b1714997837b2ab1149637d94d514d10d2e39c81e28663130c28842c78d62191215fc3a30a490af61d293f4825b0d0415f85b5025a0cc43198ef906960af473883a3058d0d2e3cc863d2af50b1e319834b0e82008c3ae85c5041655840838e31265e0b1c4c182df00420f2406c8019056622ec4d442bf866218cc9e78341057e195409682bf0f3a1e7c321812d11b11e7e09685631d551e7672c86431b790afe2da812d066218cc3ae820b2ac20afc99746558caa18f477c8c8a8f3333bc3218c8e8f270b9c57446518ca238642b78e488f1f1e3c726856b1c011e3e2b48e1c857b1d7c319820b2ac24cbc1e68adf0d4a1b8c15995a51c720af22dacef90f1d169e2da85a70b751e3e09683412af908f6ad293cf0b7608f42db478996ce15cc51f46cd8ade28f228fd3f50a3e1cac39c87310e6e1d048fb81e28cb7032c79042af84260abc14b464f87421b3211ecb59047914962e283ab0e4110fe1a0843e825b0cc4292812c8c1b159c2b98e0c8a4b18cc35585eb0e624b8222fc20901b104b63b0833102261aac319845f082e0cc409687610226568c306852488bf1d841988113025a18cc327878908be196a3c4c7410e060f1c1778c3d187d193e3b083310226568c327865b88d6196c32187d3148d193e198812d0ec2044cad1860d8e8218cc08287868a4b11ac87f86431c7912963a087710b8e2f9a21fc34718d50c9e7e089eb0d350c2e0a381e2825b0cc4355843f094a18cca938023061649d42f583270b9204b47d344a5866210fc252852526fe0cc422f843f094a149474e45118ebe1442292c6ab004618cc17a91050e2611dc46685f6894b0cc422f84a50c9e149431987890e6e) (ReplayFast.packedGroup 6 0x36415f816d0332163c0a7847328224baa0ccc3610ec2044c0cc8765117e231440c879704d212da15fc1cb24dd09a64e092f70aee23640a7856f090e1eac37c8325194105c63b088dd0226083402382c1025a05c410dc78f0fe227846034171808e1d8446e81130d020d840e58f9528c20c1400e92eb02e100fe359829b0116171401f874127b60e8c13481c1069e0c420ebc21b0ef1059e08183f281c31d74334820b2ac20b8499783cd0dc502161b0827a80871de4398876b0f5a010c2f74047841a0da477c874101c21714ad1875d11ba0afc13e86b300160a5c14e803f07ce027c41f837f1fe60e8c0e085f92a5a0fd4254808502ce45d460987b50f5e1ec43ca81d71e920a8c02340858eba17cc8ba87b50f5e1f043d687b10f8e02140d5845d28110fd63bc81cb098a304c0fc8a5f03410dfe3ae959f075e0dfc1bd9487038240c431842bf841a2374070867115d20124ad185c50e821d843e582bf0be21dd40fa837106c6045c0e389af00920364219855309760f3460483f4857f03843e5820d11ba19c45748049135e0afa219c4330262181215fd30d0b8a0b8c15f81f5022d26064c0876284d31dcc1348720931f16dc2dd85431ead237677c889d868220223e5c6690e35196e2db84ef0b75045e18a811682d3188c01b873b0796145a070c20d01c22ba409695191c2a503c3e740e1841a1d840b486b3053a012c14b83610382091c32d86b3052e038444e8c1282d33be40b4834111b905a6338820d1df226340cc898f02d21f2a4c7c6710d560dac42e82e325c1261625d8f910c5626124c6cfe9064612ec2a1898581ca144409b4671841a1d844c281130ce204b43c787f127f6301a4c4c3611825196e34085f123fa196a4c2c671294918de31b85ea8ce32ba433846f1a4ee4a643784981867e1f4a4bfc5391f25038614e80e106e125ee2b48b1c92ef32ac2b585611801190617380408c1b00fc40e924e85171acc2e5860f013e3e5a144c289051516ce38785bb08ef073407c446585ce002c35987410ef21dc4114c6df008105a6114847708ca183442086bb02d111de2b9856500de2b3435d8ace86bf11dc24185b2841b1a941af40cb9f82083432040a990ce02a4065827a8cb73e5c32d827a89a31a0499c84c909a10a26115828882871dc40a147db961215a458140e781ce16fc3ed4973a0f241ec2d1906092e3095c33b465f8116021c06380cf0cbd25b6016802f0bad259e2e693c88cef19dc7ee49618ad615a45ff484b90963a824aec56d1489256e5b885731499256629f852d1709255e2b08a40909715842b58b688f031e042b3857116e91fbe3f7884a92a713ac22a494d95c615b476049499c5215ac760472f891a1cba475c3bd11d5250e103820900051a8635085730aca2b4a3ebcba50fae0002386ca610ace30c2338d0ff0e190bde17b8670814f029c07a8670823304cc08c8036927b1504114493b8cf2191a073ce3d0ac6039a293c3470a4d18262df86089077120c100480f907615c440749338de6213e24386888f4f1e9c427492f925e15c42b38c0c925f29542b18a5691fb1a9c47e4671986613822d2c5410ce106f60de8a9287e3419c8e583f10b4923e626a862b11f124ae3bf86bf0f49203e2b18ad480ab134c02a469b85761a6a385d19720a60f7c8ce42f19f5e40ac3854139901e23fc01a82f080ab04e402a49278a323bf408541cf839e16ea48cc0cb0e8d2456a3d845692234bacad048eb8b7e181c4a085de8ff323642b484ab185223ac3fc48d991b25064a0e48dba70a21ae30593828ba71cec43543018ba6046608c88da85e3174c17842b385660c0246cce671cba398a049c09311b1219e9ec82968def219c72185671581149e29386f6891f493424741bf825a4bda0dec1bf037a363a486c14d0eb524163b881ea833f210c0ab819e9207159c2b68e0891ff0f4477d880f01ae079a47ec77125c10bc635182f10d3123d605c85338a660b4a475c6bf1d89000e13880028d432acc2b38e1288f311e4350425f8e9e097a474c22724fd238e113924891b71084774409381263abc2bc8e8a91b3024c76448cd95ea159c75b4383883a0e320acc51d02b20e0c2bc8e9291970c3438c8f332aa5231e14a829d0d522fda460c19d06e100960468087004a2632299c8a10a650ade35482b687ff1a0c1ff48bb96ee15ec5ba48b98d4e3f1c09948b787de118243bd23d10ee43122f0c5e1046208948eb4893a02e089432b45e1a0f208648444475818e17820d5c1a903561c8c44f87a887ff141c26443f98dbe1f24226924a87e711d425643ef81ae033417f43ed91262cec1f683ef07fe0fcc1fc90a08e3b2b8c2b38ea487f716ac387418d8e3a405c1ef8ba500020fec0c69132915b1a8c3894623915a188c01b4863a6de459c1ef916c8eb740cc81c44398872275c8b243fba28a0f7c8a340698ee2173403443f58eb6218c28b43ed87de0fec1fa83ed21750fee85383fb24550ff65d0856117290fde1fb848b09222dba1fbcb9f091a2daa1f7c3fd07ee0fbc1f890c087ef42dc1fb9240891f37c46d9848f1bb1227635594d28d371f9434d40fd81fa3d4a0cdc19b113a22da299d0670a66054c45bd38d209514ae33e9340821714ac0854861818e033c17f42b786e2059c15b829487cb0f9436347c98f922182295c31b0a55))))) (q (q (q (ReplayFast.packedGroup 6 0x1274a6386b91f5e0a6c09d82650aa24bdc2068f4b1e9a1de214dc6b5298e3f3c1738369042a09f411f88fd0f86253c7b58c3303824cc42d593490e0e1f1c3ec87b50f6206c430e41c183820d320dfcef9025a1d84acd8541037e19b410584e305361ad441187f1117e231445e879724b2207440c85e2903b1af449948198e921d747fa8966837f3be43b0959b0a82176433c86af11ba206430386b9037e208a40ccef90f55201e3b38593246a27bc90747f19af637aa3d5d3e50676550a34cc9690ac22592348c3410a49143e1a0881489330d1c287445980620c5410395f485d33fc477c9055001a107c174810f814a26dc08781a284d7034c7e286910bf609ac1c942e98baa0ba4133914288ab11640d981a681371a9c22a86991dd2026c24c478d90761a6229ec0a50d4e50921dbc6bd076e14f442788d08ed71d9c4e0474dabc2570a381c2572be11a460988e6c8d17114c0ce84d88ce3069c0d1812b25d5043e08788e08c431ca4310451587de145231dc0cd0bed18de2d1842a8c3b0a8c8d145b3902a0cfc3c041798d4e0bd4250870f0b661ae428c92f681bb49dc4628797117e22543a48d5d0d7a27840bc86f304560372303c4a128e61c0a302c6b90d1117aea6389c48ba31d342b689568b7716ec2b0856715b916ee74d856d15a116d62da85610ace29622dacc270ada295a1eec96f07ba21e223bcfcf1e8211dc7a9405d80ba3f72150c2a12345147e243887e8a2319b407e405180a220aa287c34118e113d62a0959a89a315cc1e044c38b9a186225ec09127bd0f66aad83d9270912de64d833f16d511ce2df887d111251044b744658682338222ec27501e60d3221ecc032bb6386221ac5bf2a5d10ce1a4852d163d10569308f6480970b9c2a38361009618ec123404b85ce012c941861d052a007c6094401904a15bc52943f5a4b2508a1f9c219031d08363b8820c866300cc19840c99272032208bc5d1022d034e25e80d2816b1f1405a41559df205521bfc3a50a3d0de63ae843c83b304ac0ec40c985620322014c0291e2d0d3e39f850e844319cc110429385264b321a5cd1d28c103ce7a992a101e617b21a2c7710b9a1c8478b842301b10c163a180f0857f3f0433d8bb685674f2c0be898f01590a2e35f900882cf13f49e580ad0e2222b461940499df200fc02481670016261a0b3c049007e3be43b0812f01f7568c33487cb0416558412680fb0565012601f8ef90ec20afc1a28049022628741618e8f09c618343a5834b26fe178c35d828b00dd012615f803f1df21d8450e8e8f0e96044c02481df26fe138c2a0806f0d76178a024c761057e0d1401f8ef9022604b41a5828b071e3a3c3a58765118a20e4024834702cd0126747874b0eca22fc44a87610586287418280490aca1e34a8c856b1a1605ac74d434b9df200fc1a2838f0ec20afc089812d0ee20834411834726fe150493b88c51072059e1a08166868b00fc77c8761087e15bc50e43118ebe051c26195d0860b0e8c1d584bb1fd2150c2888304861f10d42e1946d0c0e0de42ab8414860b0e8c3af8741109a17e4307860109a1032e06582ae82cf31b40b38c66857f00fc77c829b8ec20a3e1e0857314390a2e77c82698a824dfa094d2510676560a054c0a9068a04a2054c955067e244a028c051015108365ef81df094a09720b6c9030d21059e63c8c69080231d2070d583067e2562055c737103a1362023c7370e620d2a01fc0470a3208343b080ab02da044c0b382690d660b9c2f88a2f1fe60eac1d1803f010e0a3c2fd803101c109a60238519015605b43b0811302ce0834096874100923984187899b0636249c3af8f9107560e8c09585f90bf6097430781172ade1dd42f5824109a1059e963816726a509761d583a31099066660d952d090902ae0238519041a3be4055816d03321acc14e825d063623047c8425d8d660a5c045860d1fe61d041fa4199808e14643b08ae913360c6c4938f9107560e8c095884d05c64c3413f928282db24f402340ab808e1d840558ae9145d02ae429804791ba011c1068761022605b40cc80ab0d660b9c1768ff30be226941d583a3007e021c14785f901c200c42fd8553028e097441687a91272054c3d6425d8d0218da070c28b006e450408b8680807f0b9c35985f105da269416e829b007e1a044b140ab8ec22374089819902da011c1068ef9025a012405580e10de222fc44a8e152a321f3c68586c50b863f4c4bb40e18eba03820f1c01d02621982055c049022621840f180f51f7a02ac00f8131272210ca0f1c11307de2184024874104d24c1c5f9811b04ba4bac79d8031003a00cc0f185fb0ebe154a134c36f0345066646e87610226011c0cc846505e608f61b0821b857e4bac34594608333011c46e816d1fb6072c1068ef90e82060c0cc86b30ef218341a787d500e207e419782cc833323740238761022621ec77c812d0a5e05c64cb814e82db1d8446e8113008e0b041068ef9025a05b435982e70be24acc10d86b30e82072c3bc92ed2b9d05b63b088dd0226011c106816d0eba05c4070c6690416201c07085b482e31d8446e8113041a011c160812d0436011c3b088dd022621ec1f7816d0eba17140e585bb029e08f41b0855109ea518407a83571a5251d20b6c76111ba044c106804705823be4096817105e60b8410d8fdb06c2) (q (ReplayFast.packedGroup 6 0x4b43b083050bc6170435e89e12862249c20a88a681c3070413580e101d62602070c26b009a14bc01e80fd00d203cc3ae812d0e86092c3ba86a906e2178c1b0836327f614640708f9109760574463424b83821d0c135804d07ce00f4079812d049612ec14b829d1f1e027c41f84c905be262413386970689092e135803d049509ae079803d0e35070634881c1049b1ad446e41c1807a013407981c107ce1d0c096824d0976237414b829d014620fc26482df04d617344c4426b89761d0c5f382d10c31093601e804d01e60704125c12d01c21d843b385930aa6491a0e0c9a9250e0dc2079c03d009a03f409681c101e5081635f852e81e703cc026803d01fa04b4075820500d2041c297874b13021afc12586a906e2178c9fd93f70a32038412987eb1f21092e01e804d01fa0814297810700d21d842ec8297057e50cc1a08eb0840b013401e820504a21fec354898926620a52079c04d007a03f409680f303830b041738069020e14bc2df86bf2862229c4549261108a1774378838f0a32038477e897e81e71a4401e804d01fa070403481070a5e092c0799432849714bc07094328383237435a8129853a00f43cc4107869216ba079c519130902a620e83c90ba5013e3af83312ba2130401b404d807a04b43b0812f01520134083820b26fe09b4191843f0496013c1cb84e31fc23f8c92f80f2820f04a4026c761025e00f424c826b041609b4126804d0ad210fc08380ef038109b61058646838309ac3b0812f007a4dfc24c812d041607042718491143a12a41ca804f245509ae3b0937f1d1e126429d92df117e49842218a1d0d6a23143cb812f025a1eac052826b1032138a135c49127e61be2102c207049102a63b0812f007a04b4054820b26fe1504102843f0aa20e5c027922c840b00f43b0812f0152082c0f1c107039f013c12687270c8d02a605481299d1e16fc9bf854102521d84097803d025a0bac1e38a1d072a52644114129a6fe150474785bf0ec204b42719437117e2314930888b0f2e148c1ec882281531d84097803d025a126409480a904160704271855326fe0d3c80384912482497c25441c18ec204bc1758248815300f4096819d0ec212647478129253222fc93085bf26fe4a2c50e8553118a1e5c09780d307a648dc1de80a909c60bac07581d324f6474a054c5bf0922177492086f9071e0b04128937309b5026676285611d5101be04f81e2807b3be401e8761025e07042ec80a900de02647a981cd06c6036424f86d51e81070677c806f007a04b43b085d9013204bc7a983630a5e073c1028f9312fe15bc97b86b91e8212740e0420586c60bbc0968761097619fc1028f4102020a44398849d17220024a3a42058d7218547a194df25ed073e29780e10ed507062b484b681531d8433f40999f9e02a2037c03d0ec21764341406986920d04595404b8f460cfc292403d813200f4357866d1316012c2a3836106c6036424f847703821a7a025c2eb0d5e3be409687610bb23a3c2df874b0096128430386b910020a7407581cf26621464123876503f6569a025cef90ec20bac3578a1d052e0a7499882470ade2154970843e807b02643b085d90cf2082c01e831b05ce2ba43b085d9009500f62ec87610cf202640378ef9025a566c16184e301e61ad4411874900d210fc29a913524ee178c46287970a4e0ab401e810f05d2099c24d85d480d31d243b082c3025a150c19180d30bf201a41db85e281e73be43b082c32b3604b42ec8a1d091a0e5446e88230ade081421f85e30a861b2425d832311f21aa438f8b3726b617fca2284090b1e0d4a04cc26b05ce09b404c834d04ea03ac07942b7986602940e8409984d609b41b186af06c20b9c46e834d0d3e026442a877906ba0702136c26b1df21d842ec8679041609b415b831b8d6a1a7a136c06f04d617643b086790e8612ec13642d1826e190a136c36104160b9c34f82470eea1aa499882df18260a52135cef904d606760ce849884d751bc35a8ef9025a1d84acd84990a7609ac33682eb1d1e208c37888c511160a74998824703f6082411185e304da0d9a155c5f91d6909ae77c876128de1ad4acd84990a7604b4271882324ee23f446282d10bc506fe2b58a1c80df06fc18d879300de06fc40c876104d63be4acd8541063601bc0df812d09c603ac16088230fe2278446285e30f2e0aac174426b9df21d84acd854100de1ad40968743104649dc45f826b0cda0bac0828e8f0bc61b1494a426b9df21d84acd8541025a06fc18d806f0d6a208c93b88c50f2e22fc16180a50bb219e4271875d041620742f189670d721b6c36c86f30baa121c22a826a863706fc03780a50d6a509418d81bf00de18ac3b085530faa3be424c823f033b15a421f406f837e06743c98ef90ec2287477c87612b360e542a0812d00de19b47478581104501be77c87612b360e542a0812d0bb219e4271875d041612344118749040a01bc2f186b90d52259a0cec19d1bf10d76392835c856f0d043e9419da8de0b9c3b08553037e176415b83611ea6189c148819d129d0ade0df946f05ce1d842a985d90cf21d7410583610c4e04acafa82b70d3d206617580ea8c570914075429b98fe15bc64041bf8bb206fc46e86b505361876105869e8b571d743b885cd0e4245d439d862a85371ad477c812d0ec219e41b08fcf06c6) (ReplayFast.packedGroup 6 0x35ac20a8d80829712540a58cd08897112c2b08ce106723642225c8751b09093e1278561088735f419c8ccc87eb358419c8cae8763112c69c4313862631fa1cacc8b0672350a189c3391a6d093e6c4833919b1078e67983391b39073e3a9863925262504a6b400d807a3be400681bb8886128a006c4c31df200f42ec874303c61d7c7f486c90a260724a8483f5039e00341ca877306260e2446781bb00ea0ec2006cef9104600f426d86c50d920e3cacd898d0c72093c7fd88f7143a095c20584a1001a12da0e7c4bb041619b40e743f5807a3be40f184c30a2654240e488230d920e3c1918fe90a86137c29384db08ce148c93288790aae0fd2293c03d1df2137c35e85c109761d0c086959b026e101c50e83a70c020b7a289c743020a130c0f186c9071e3be4411803d09be144c26d84770a45144e01e8ef903c6130c19184bb0a861d0c02680d31b41078e0f1803d0a25149631c88ea8a273be43a195090ace15941e080751439143635e877d0c96207a0f1c03d1df2142c261882303c6136c28981c90d8a1434a8485850aca541c50e88d109421ab4acd86390d11143601e8ef909b6208c285850d09bd144e77c803d0e86144c08284de8a273be4411803d0a1b54242c28217077a566a0f1c20b0a1a19b40f1450d807a3be428681c90b821d7422c820b0a16208c3a884df0d7a144c50e95090b0a159c25c877b078223441d388b30a320c1c0a045139df2101cacd450d8eba116410587431df21dc42e69175063a1ceca8485670aca0f0450e8f63009a04641cf842122ad110e2b1950887d307cc4b8439587d2341214fc395053e110a285ccc5067235d226dc4db1b3513d62b0950889b70ce4678446789be119c31a868c874f034c2fd83a70262136a1f1c3e31b1d130e01e8ef9289e00f419c8d8f0ac2360a25bcbd506722fba251c8571acd123e6dd8339278a337a086c317021a0ba202ec1f300b911de956887888cf33ec31a8cf0886710cc4404457914a56ca204c6510f1e301c204883688ab21ac21a441b88361f8a219c85909950b2e3f282cb08ad106e4428062882b12442bf90f488131f4c0f989611092303a08ac1f302290f66356849d05ae30cc2f542d78d5a127406c82d708890e162478ed110ca37c21a2c38502d90a5668f8cd30e063aca148ced50ac23aea0a5c49121e900f60a5803d1df2092e3b082c31fb60d04472856712c9052e01e8ef906821a6206ec2c104b500f677c803d01ba0a540a58519098a143a01ec0dd052a052c01e824b07a6143a125c0dd0a1e03740a58295007a1d8457484c504fe0d8417080d904360476275814f0b1e154206ec14b052a00f43a180dd0a32131412588dd01a60a443af84bb06463fa44c284a30bf204dc026810d0a1a1014289833512a61dd408e4291868210ca125c2950296037428c84c505220d04296824a81bb00f406e814b052a0f4c1a083491472159c1a243d3825a2ba41b1852f057e05c206ec14b052a0d0401e83d301ba29442b38bca81bb052c14a803d06820f4c14883d9025a37ac45f889506d22024204801301ba20f417a84a10d5a181438740dd8d820372204c8fd10110f661a093b287a704b457484c504fe0d8416082e10a8603646f5821b28c2126c45f88fd011e053c3fb80130aee2704233850b18c90a5677c8295076f0d043a6436d98b6158c62e4295852a0d761a09542852b0a541a0853f2b290a5614a8341068a15841a7c34916450d161a48b20852b00f414a83412bd22f3214ac14b06c20a5219fcccd1f0a334214ac31b067e0a540969277117e22540a5874306ba12ec7b1834f0ac2317c1a2836d19b90d1601e812d27f650cc009834519b10d3e25d8f63025a49dc45f889502961d0c62e834f19a20db617a8105045a004c7ea8040869f00f409693fb28660d3a1aec33f06a704b43b5434f802633341a2c30100990a560969277117e1d8414a876a867f0d04aa4431b86825602174c20b29990b462e8833f2a850afe08180d9093e0bfa156d4f1196d052e77c814a85231d7c1918fe9026e0c5c0a3833504162632137c761078204bc2b98571143a10fc2a183231fd2263406981370bf23b1a0a5c3470ec2052c1e085670831052e0a58267887e0d1c137414b84d21d84148814b10461d24364838f1fd204ac1918543007a0d1c3cd812d04ce106c06982ad1439052e1a3814b087e09be2b1841882971d8427a8347007a1e6c09687f1117e052c3b0882304de27020a5d2610ec204bc09681f3029625bc396873b097e3a3c10595f4855b159420c414ba4c2052ca5c9366852b49840a59367023e0e3c9c98f90852312641a38561083109b69cf951084d74c7422242678eca22fc93093f126ce004a126c56d146d092e65c856714d507061de91f282bb15843ab41298bb2206a070d417002500f677c803c809b1dc4261403d807a04b402680fd01c204a4034815d15d213147ed85190a5e180c9fd94330bc6041c354875d0d29061e2f1853927f50576287803d009a04a4070812d049a0c142f1874301fa01a43bc852f09920db40e680788253013407082e715d2093402682e7025103ce0628837030d038602680e105ce057407986b5130103ce5ec804d01c20b9c0ae897f007a03f403482c101e61d74096852f13c2178c34a860282bb013407082e70a5e00f407e80690582))) (q (ReplayFast.packedGroup 6 0x3841eb83610b6a0fa45404011801a01340aa816b105e1d6422c92d70e860a0c00c81cf0021006625f84cd099e0062008c743001a0554026816b050620bc3ac845904f209fc2c993410c6652c49eb86df0bb23d8c941811503c60dc4123836300821de4197832901b21cf40ad92c30bae524c0088381090a1ddc24381eb04661f24385823d21ea1af404c423d895615840ab8c2f213646bc8124233a186055c8d241eb8126097c05d41e384fe05ac7b19283105e164c3ac8459268218cc96b94b127ae3be42ec82410d0a07ac0d9812b23ee00dc49081e3083a0e341dc80b9012602ec2df88da822b17640068155105e1d6422c804d02d63d8c13f92830e860a0c13c94b127ae1b7c119811506e2091c0208779065e0ca439e92c300221ddc0cf411584fe4a0c3a18283105e164c9a0863327ae3be4160824103d604ac8fb92eb03c6068c05c808f012612542df811483d720bc3ac86430bf20cd41b786fc82d720bc2c993410c6652c49eb86df2a3238541a284a90f9e170413f874f0d8a1dbc4838fb30816234c242888929b10556026800d007a05ac0aa401980320284330416ba96605ac0e7c2e701d505aea59829103d612ec7b18ef906c205ac17a86ad045a09fc1b18041250612747a18c0b06b61ed43e087130fb2023c2c386330aae0a520b5c36129660a440f584bb1ec61d0c77c85d90a0a08f436f8227000a19e480783e1127648040fd8207188a00443a7811f0c12073c4438561112a3b34691816b187108f625d87430bb2082c138823d074e135416f804104923d0c2849266847b082c1b084bb1ec61d7c77c85d9047a1cd413f8335250609241b1804106b6051c44f8c530f6a18cca17808f11360a542c3423d841612ec7b18ef9123208f2138c20b09763d8c3a18ef905e60b84941826d05be08f41d3426d8e6201c4957826c847b12ec7b1874305be08f40d982b90c320f2c1c6826da85e51d211ec4bb1ec61d7c32182ab002107ae2a9851d0216164c80183a708b21d7411686df11c5055601e8e1e809b003401e804d02aa07ac1aa888d0479033635380cd083e126c222424f8b324aec3b7423d939e52c49eb8ef9042e1dfc3c487a50f76100423585bf0e9e1afc0f984070a4a210210bc27f047907ae701809b0ded0796002867922f1026e3538ae9257a0b8434284eb083e026c0a741559df2003c39f93d729620d544828408809b00340268095007a23f40aa41dd86c613ac2db898f04d507660f983dc82ab1a84069c30506c223f403a404d807a00340268369042a034c0aa8351111a05b20aac82f0eb211641aa92d70e863be42ec888d02aa160c099836106520774ac88142826709fc941882f0eb211642c18ef906aa223496b8361048e077472f868509b21a6c0958133006e108c0ec41dd83664d6c4884155a96222342549341105e0d543ac87430ee23be42ec813103ba13643e78e152b0212cc39b84670b7e1d3c121806106c2030468581550f1615842b28879087a36b20eec01d03ba14820f1c36f048d034e02687430ee2176406981e303d652aa0f1c743020a1d7c25d81e11c3e3d8c49d82090a7a12ec7b186a70e8604143af81e30066051c1b088ff0a2e09c49d48c1f0d39078e45c8389023107863b88315040e079421240d3809a1d0c2ec810501a5073e6698ead1a3e30c42df84e481a719e400285530216164c0ac9246809b01343b8874303d60c141b093d70d4201d613f821a809b082c3b8875d0b9a45d439d93d701a6073c3a18075009a3d8ca5940758b9a0f2c2108074839f4f5c70f40d384161dc43ae85cd22ea0c542a985ab01a6387a0a5c543098a263203ac39f07190036006824f00e9018e444806280eb085c006875902964b442a494b127ae1d643b4863325a2146439f8ef900ea038446c85630d86110a070d4b124fd01d607081e103c609b414d81cf1ab234ec3f6856f0a62353c43c925f00ea223c5f2816b1a05073e2e082ad0ade15c40e78313150e319c92f8075024a2f842728d00855b1d3c35e85c118d60ec420384350a4a3534443888903e622a42258be285370fd41ca8d6f18ea0e5c0929293096a10ca136cd631b2e35c46a28013072e049426141e3882a0ab41368d47039e367a0f0cd6903c2078c2658c7c81c30ce4009840f01c2144c14d8ca7190632fc23b929285371d4428684550536497c22b8bc48a1b0fd464583970a19144e20a82ad04da073c647440f996e078420781e3198e4a4c4a0806288cf1d6439f87370e761b4a225c6b51039105666183391ae5085e0068217049f273c77c882f049d103e6a5833919250ab66b283391965085e006875929621cfc77c821725a21da49eb85190c66105422582ad081e158c23b8523072e3212207c56f0672103c4828d4e881f049428c84b50ac6119c1cb840e855b131c15684cb867204946a58d77072e130e25a84678866148a225c5bf17ea0ce40928d471ae60e5c25a8591099510562b1844284db366419c8cee842f00343ac94b11df2052c968876927ae152431983b107ea085c1368d6508aa3562136c33919661154653424f84da0ce43a642179ad20ce465b414b801a4f5ca588ef90296093a0f0ccfd067236920a5c14b081e15840f08d3e8297112c0a584151af236346b683bd0b0a085a20ac639067232ec22a8cdc8297112c2b0814b0672) (q (ReplayFast.packedGroup 6 0x1cfc18b83c3006505468fb92d51042136202bc5d902ba10aa02ac05502a2015a0f1d1c702be456a0a8d3410e0a4e64002873f02a2062e3d7877880ab0154061c33d2a85015600280570632062c00283ef0bb24d0496b939906c220bc230859703c61f0c1b182ff01ea030c072805523ee0f3c47a41e3800a054202bc05706e1073e8f4823720f5030e2c980c280af00a40e78056832b0eb40c791e5032a443a0b6c13b02da00041cc828522bd073e96592a11bea074416c8344835f455411b902e80af015c55c418b800a1e8a02bc005275a015c03085d080af00142ec802906c222d413b93410cfa045c95092d7275a1d6439f86170c3618440c587750d6e05cc8fa87210bb6133c2668056831700149d681510f5e4b820a8c5d9049a10aa088c5d9075a063c8df816520e903ce8f2823720e9037e2dc907a8187062c0888a43149e15ec52040298ee200a43518aee80c306bc0e74029805220bc4468df880531cfc96b877101be17340a883610eb21534014846722ea09cc1b18061038e0dc407a811b034501862e6869701b211e431840298ee2054496b80df0e7e1734019888d06c24d0400286170c3600a403083ef06ae4d8c0e38e6880c34d0430d861704221d6439f806125ae1534254800506e2071c9d691f50186133c26680f30222176421595650181076e8de822520c107660a98165208d073e434855b20dd06be1158219046242020cdc3ad146e1f5c1f98656832f13cc604416d93c605844214151911a0d12019c031003a00cc5f387210a99037e9a080052231009681781572241001601e85d91df2001400d802b004a25e416180df1fb6240409b812121d6021c04580890876252c0c5915306de0e6206fc03d000a4034012c02501be0012099c24107cd0096a58800501a2033c063802f0056006c77c85d927ae4b5c1e8928302a23f6c4e78549026e4aa41d988f1004a033c06886e1026613fc2b888d8826744ac0ab9040804b031c00d9283019e00ac0458ff1032e04cc0124151800a4f5ca5880d1019e066c3708151028626ba0a8c005019e52c406893d703361b8406384af1df2054451889ff12fa28844a889ad1456124435d81f323f5054600280cf296203449eb819b0dc217644b68ef902da3f140a8836f000a006c77c80c725064b5c9eb875929621cfc011808706b6091c0fd832f06521cf438081af12ea285c4a386c503b106be01186bd046606bc4f9857b13b506be435822282a32894509894502a2004a0b6c00500363be4a5880d103360d8406384af06d2008c04680870056085409b81d111da06bc16081cf0d7a1bd44539261251e0d441c7845302d9073e4fa856d11f506be23a800483370014a5893d70116023406880cf0dca1a7435389ae80e7204440581b70f0a0a340398324828b15c453c40278396009c4468216828719041eb4141862e3ad2099c8630eb50116517855503c900ee254803b214a426c81290b921861bbc15280448077055c8c590f1231e0a8c01d4131833e309208ed1390dbe08cc3e4870b023a06bc0ab907b21361564812411da37246dc1ef905e822b05249618060822345640b0907a821b05940af903c81f345340b0906a81e70b4c0cd88a1121903be3ac93d70e861364098812b02660ca40a140e9a6b63ef40fc866081cf1a8c06c80f9280a079a070c315086d01362c9815909520e140858553247d004617382f306de49ba006d307029247dc25f95bf09b100160068ef9007a17640268005002203849eb94b126821b7c319836100e203a43d3880f14fa205407380ef00820f5c49781f301e620dc11785c11cae15c457340ef9df2205409d89cf0eb24d049eb873f0bb20b9c1b78241273224bc16681f302921ebc961831c81cf1e9c2ec80e7125643fc20387e680e3273c1b0875926824f5c39f8ae904fe0b9c12093990d0a518410d849b0142053c23d847f00e21de4233844f01de2484322833481df1cfc0a492c31811038601e80111c061bdc57484c505c2047434240119df2003c39f93d729624d04319874d1bf22ae4aa982830ff203841eb87190caa07cc33b4005809a0034008809506d2085401e85d901321a8406b800504fa0b9c0a28547047e0dc422c876f0082253c3e282991312120c23e93311ed61c8c44d87c70fb21ecc3da89e503620a8206bcef902963fa4191810d026d00162ec80990d4203bc00282f50d5a0bdc16b80d7049d001607785d901320d8477c8227000a19e446681151a661df446888d311aa225444487970dea0b0412481fb0c123b9c62586c11a5503be2ec80990d4203bc17a866d078d03be3ae84590416176404c86a106c223341b184eb039e050402081db01de1cdc33740ef8eba116410587431df203bc8fb80e51242044412340ef81de1d1a0edc1cd131d0506105875d1df20b041b786850b4e16dc28c857708fe173c31886330e7204540ed86bd1d1a050475941cf84163be44c18255090611f41af85b7088a0dbc3ba824906f21cec18b816b036653b4229416b8c8603bc94b415588be092208acc591de22bdc67f805d1a6902666da8ae906c20b9c1708e6128c21a1403a84eb2662053c883847f0132089c002867910ee485c4558dec81331d7410586310e6e4af415c844f09b10046026800d1df205549eb94b1268218cc0b5801115b61fccaa185bb0d7a) (ReplayFast.packedGroup 6 0x5ec0c7805b02c501ce012875925a215243b4873f000a17643c081e70cd63be40d681eb0ac601cc574811103174e64382818a83cf0014012875925a215243c085d903ce3be40f5c0ed0ac607ea0f3c07300b506b63ac92d10a9214644e7800503f62dd458e8b5716e62dec1b084b90b7e2cc418488510b0a2e020c7c0250eb24b442a487690e7e17640bd836102c62ba4a30834b273202943d783ad03e21fd43db417b867a079a0b1c163067a32a20b1c33d2a29040e0f8936080e71d6496885490ed21cfc1b08ae928c20d2c9cc80a5031e0eb43db405b86c22ba4a3083632afd009677c8073004a0014054805b1ea64b2c0f59581067a212a02dc005268218cc1aa81031572016c0d68df90e9a2fa4aa986b5014a07c428f93ee82070014054835506c24b5c2a28103035a058c0cb833d2b01058e4188adb2a861fcc3a8932724c23f62081cb8516462e7c5d18b9d166a1d442e09327061222cc25c8b8a81db05ec08140738eb24b4400280730ac2058c5cb407380e61584076817b867a0d0c63740ed800a03b20b4cb3f06722c6a081c103168901ce002817b02d201ca0bdc005004a030c2a2800506c205ec0cb833d2aed05ee42585930b1601bc0bd823e818715b42b080c3148102860508a39067228ea0fdc1fb1639055e0ab8b4a83f70ce45a041eb86c60bbc357849d1e8207ac15b829c83d712747a086d10bb609d20f3c34318d504a61a1812883b3076458f41db868631b20ecc339168506e60dc833d068631f20dcc71516a506b619e8cdc834f164c3ec41978e7e029435a83d7102e06120bdc0770fb1055e19c8b2682530cf463a41118eae235c0f78bca804b3be401240738ac215a45ba405b96ee158c5c5402580b6009400280a9025201cc0ab8343067a20d2039c7590ed219ac39f882f00e604420aec343067a2f0a039c34300e60cf463e8c6d18ea1d44292810507350446002882f0eb21da4335863325a21464054815d000a04420aecb53162e2cf45a18b4b0ea215fc4b783bd10f2220c42d881309da1c5c9ab41578152399419c897a8253009402d8129068604a400283db015201cc24883db05fa0cf40368bc3058a479c9a690728253001405480ed81da04462b0810386722c82076c561168902a60548343067a31c2054cb2306722d1a050c343067a298a04bc34300e70cf4633405b804a3be400285d9025210ac1a1815c80af38cca0995f480732454254402980e607da012cef925ae4d0400285d900520d8401c92cb004a0dc49cc87050e1201544178057012e02840ab40578bb2001496b934106e24e64382870900aa20bc02b87af2872044202ac54d0b264b843d687c70f5e18dc3ec4025a68200e4965805500520d8400285d925ae1cfc9d68025105e016c04b87af07c2028418c800500c20d8c109801f029a04f40d740a18c66025c27b84fb01420b0437f87090b421214205833d0026228c992825b06d902861978060812f07bc0f8884680b700944178005275a015c3d794390ec5009696b9341000a4eb496583610bb218cc3ac873f0a9a009402d87af28724b8408a8705008e01841b1821302d6007c97284cf1221016e2ec842b08da07bc0f88bd100262f243a786c508e6234c1ba40258a9a4eb496585d90c661cfc02b87af25c2045438281f5029a016c484802480b7067c5848aff25960d6c0cf9439160a2c3414f8b00807301540148005268218cc96b83690e7e02a4050837105824e641f783630dc60bfc08180391132016c0ab87af09ba062427b84fb065e065c41480df0bc2076c2de80ed035a168c2ef87d1110621b43fe858d0ac6303c41982871c95016e2ec842b03de07c4aaa403986e200141b182ff01ea040c06d83ef0dc64d0496b93990bb2226426e867d0be6016c0ab814709ee13ec0d3813d036600e404b816512e61b1c5ad4097a386418404b91c080b74b5c9a08371273200142ec865d00b60b340d98537072e2c740f98b0280b7001496b865d0bb210ac2f984dd26820dc49cc83611cc213dc27d81a7065e06cc02d859f07e1016e02d81650372425485c90c3215e422c153846302f5016e1f8906b00b647220abc1d920c2055c8be40a18152001418c80a102d30cf43a6411f8bb210ac23681ef045608c40f88bcb0af6426a050c0050052015496b81e726820d842ec80a900ae4eb43d7867d038e1d6439f836301b20f3408f81e50142120c27791f50c222482050c5d92682001433e81c706c603641e6873f06c207d408b93ad0eb23e6c39b81690fb6067c05095d2823f176433e83cd03ea0624319814709ee13cc197832b032e189430985bd0072177c441881303d6121425480a10cc2047c0fd82110ac622ec5c04211964207dc59941fba3d2478488887a123b107ae2ec85bd0bbe21e4447840b1195079e96b80a90a9905360b0814d208d05ae3ac873f0062084c18e40a980aa0d8400280a906e205461b182ff01ea19c2054c0a90bb24d0400292d70cfa015401483610eb21cfc9d683190013018410786170c36184400491f525c2006435b40a98bb24d04002805500520d8439f80a927320fbc02b87af25c21adc18c83631e1616c407a925b25d502a61b085d926824b5c33e882f0e7e0dc40e393ad06c607d406c811700ae1ebc3bc86b700323d8c0a881e50c4a05ac94b81b30151079696b93410eb2)))) (q (q (ReplayFast.packedGroup 6 0x21bc96b85450b2e4d041ea80f9116e4e6418c810d059a02e42698532821b4b5c2a280c123ee4e541a240f9957200441b893ad10de0d8c2ed835b018221c41a240ef839e08c4115909a81830044295401982ca40e2008d2d70022151492a8005061900461b093410032091447380c106c24d0412088e7048a49543ac80050b2603a419a83070236004444680b90926024c1698edf1d0e3a9c2e184291d8503a698391f70341030600292550b2600a405c91f7021a03e200cc3630eb20da496b925506c222641b8812104fe036422d8459100a085439f80050b26030436f804125c2045435b80191ec64a14123832902b61cf42eb92c30c860e7c9758909023a124c09840c191324b5c92a8361024209fc00293410ee22234254800d01d203bc23384cf0486030468c8e171d7e12346eb4121800a1fba088cb5d031a291206fc0df0b7211c2082ccd7067a2e6204bc893067a29c2047c3a1075217e201ed2d7268217943ac873f075613341d186628053124c27c40258dbe089c91040059df20094002803d005224d4035c33d12f10176224867b23d500a60128005007a00a4596811100ba00a40028025025e01ac01e85d9011e0bbc7a986af01fa073467f876f093e025c7a080130d721b548cd8cf111aa3eca047c05d004a0014014812f00d6023c1b0803d004a00145968bd503de04bc63181050026111c12d82c1043e2ba409d83eb22a61fa48a84105807a00940028b2d17aa07bc09787710d4604140e5877928c23dfc41f81651dfd0416012803d01bb051465a408f807a00940028029165a2f540f7805d025e0d846318105011e0374009408f804a00f40148a7900ba2f540028b2d00d6041400984470b8247c443c8883111e1ff434782890816023c0488ca30d5a12841c38444820b1d0c082806a8223194c64840978d5e0bbca0283330cfd017601e8025289e00a60358005004a04bc01e809700ba0cf42be8b1303e6058c5bf81250052058c5bf81250afa2c4c0f9863302763cf408883611772048459c41118afa1a8c94f85d90c6604420b1c57d162618cc2ec816306c22ee459c825702422ba417c8e6100f21ecc116821a82432c4c12b85c103e6293409081f7102206dc44884bd078a2dc20b1c7430c661a8c94f8111838a1d7473987e90d9d017604b806b000a009409785d900ba3d4c07e81cd06c6036424f8f410daa19fa02ec09700d60cf402e40dd81ba2ba202ec03d000a00940978b1303e601745bf8125115e00a657481cb05820d84014405d804a001401e8b1303e61d0c02e8a4d0222058a02ecb13036a0d8402e4097800a009401e833d07f901765dc805d167101ae0c5809700d600f40128005025e131453c856719a5062e01e8025012e0014596942d01e5025e19e806b000a0094097803d012e13140a6ca4d0ace2e52035c005004a04bc01e85d9029a062c08f864d00d6064465a81a30d0604241cb806d034a2ba4176836100f20ffc78a834a834b04ec1f5916b261a40fa0d1c03d004a062c08f819117aa0b140f780050bb21934341810923d60ac403683ef1fce41f2035c18b007a009408f864d000a053428c85d90a861a0c0848191198a01b40d1830519fe004c3a885c10d7a4c9c130926119463f7435a823f0d1208ac807806b1fad068e3268bd503de0b1483e818323d5064619e818b800a009401e818b16fe158c5ca402980522ce20c5c025000a00f45de8b2d025e05342ec87430a86141c3418b8903160d840788bc116722ee43a883090b824c9c45984b91729062e0028025007a2cb458981f30a862e245e0818b1729058e57481cb0306058c8e2418b8b0a47fc2d68f57238a01e40b1c16520f90536012803d012e03cc2b08135867a334a08fc33d19f5042619e8c9081e70cf466f4097804a001401e83fc804b3be40128005003600bc3ac85d90316042496885490766069408f8097072e03cc7ef816281e7031c00d8beb019e197c181815d1fca03ca08fc1090eb24b440128fdb031615240c74109804a006c0d1818b000a031c5f580cf005a4d0408492cb04260184384808d0bb2006c01783b3010e114c0c84109804a02342ec81a3003600bc1d98087018e034425784532682001433e802b027a062c08f82fb06ca074419e8108823f00942ec81a3003606b406380d12682001433e92d7005604f40c58beb0e7e218417180610c22186c2ca811f026a06bc62a814c835b4b5c0d1854c834b0cf44af41a38316001401280c700362fac067802b005a1d649a0882f034619ac10995f500c21cd438292e0834720bc01280d125ae031c2ec800500362fac0468087011212bc0d681a3034a06cc267868b135d06b606880c7019e4aa4015801b026e0744166418b804a031c002801b17d60344043802f005602242ec890f0672244c96b818b139e05247ed8549123a237c09d88f1122e0f3c1d9891b031a0e5c2d684e68317009400289230ac2247a0b1c343067a39da081c33d0f7501ce57c833915f90096012875925a215243b4873f000a01cc0b18ef9031e062c0e58ae91ea64e64382877902061eba0c5c0ed0ac605ea088c18b15d1040e08885630205058e77c8073004a1d6496885490ed21cfc00281630ac603b41b0818f03962ba402d946127320a4c3bc80a50f5e07c44c9418f867a20520b1c0250eb24b4400280730a92) (q (ReplayFast.packedGroup 6 0x2c2c19e8bce8053001433e93410cfa33a46218bab0a0e3b6c7718ee103da0b1435f805d0a2a4802013c027005203ec01481270ce6026c611800924aa009c089898d0f0e0442093c00900524954013809b09be136cacd88230e9e049c50e80f9891a03e42bb814f0ade128a0a7c5430d9212ec4589266824f06ec02cc54300b1044650e84b7078204ec1f581108137009c0149255013606ea07fd2c12056306c228409b8052009c00480950136568c33986ab0f9a03fc285959b096e136c50e83bd02260f040b380911e5a3efa04dc027005203ec0048095004e142cacd882309be12dc26d93c70d7e18fc22b802700120254014809b02a2355c2b2950881370f042b395088053009c04d8005019a158c01440d3819a15c4548833914e103362d48d5e813700140138009012a0e42013c009004e026c1b58075139e05144c68e0300ea05144c6813b139e0fac3a086b1019a089c36f8f4f0ef103363a086b1253e01d43af85c7094a03344a1815d04020c54a6981e103d21a1412384411186196a04dc009004e01c403acae904fe0d8417086850b1e086c275814e80e3273c0028ae301ae0622013c00900e20bd4013867306ee127c253815480e300240139255028a01c403a8e0324aa1d0404d88e9082101d61b0925501a601d2038c02724aa01c437b40998aa20fac132813b01e501c692a86a106c2051492a86b1074a05cc00194d31ebe089c36f827901322a845788aeb150a2b1c0388a608133159c73a8567044e1b7c0b98f5f1d661c347568dd300e2347a013c009024e131404c80270aa1049e004812702b506262b88e5282b700142ba4127800a025438e41118122000457684fd04a103ce11386df22f501d603a822724fe21c2038c3bd0221000e35883a529a60d842e38002804f009c0384099812a034c04c40bd817a2c4a055c0f31741003e0558baa80130024007812702630d243aa40098012049c0078341190d0026098815b001e00240c481130ab90626093833b001204c40ad836b001e044c343415b824e003c0c4813102b6049c096800f0316323c64586bf0a7e3e142ce92f283170d0409341898682324a093c00f0012049c6ec415b801e00240a2959a824f003c00486ca80070d8c001400f824e056c007816b86820d3a007c15b024e1264007836b02b60014a338126801f056c093800f068233720adc1270312056c0b5800902260b44093415b82b60624004811303161eac093418d8d5619cca9389d506b200da0c5c15b06d60626093800f0ac20d04668415b824e00141a08561199504d62b684028237046c6754127824e00240078ed1000a3b0408994b28257182ca6b4127800a00240078505295e044ca914119945e155425181d307820fac09d8127037a452a007c00f0692003c00480f3001e15840048134817b0cf45ea40ab867a33a2007c00902b6003c5d083411645003e0ad800f0932003c1db800f0636056c007818b017a0514232818d0d7e0d740c487490976131c09686b1085a0e947cf8f630a32534c055812b0de23e149798389023222fc46284890bc622544458797061d062e007818b076d06361a08cd88317062c00780090aa610b418d418b801e056c05ec00528cd003e0ad8009000a3b040c5800f097652cc70f8f630d620e9405e85ee8317056c00480051d82154c007842d1c3d05ae002806682b700240ad8561172a0d04590415b82b615840b5817b868e10620b5c00909e9058e31f841a82bb0c0401b83a903bd056e0988491001205142b0815b285a14ec66a86e9067d056e00483410ad6158400794af1c2605461d280ab0d6217ba0a2c6690b8a5584105833709021a143e54131800a55140048341023b0014a91411b86823b8a088c257242503fe15d8c1b0bd103e635f842e805357cc665400d801a00a2077c0a90ad203060bd81fa8013002406080a90ac203b206fc5e50155030692a80c0819300a437585690b5103060048073800a01ca05ccc9d06723552039c0290ac257ccaa24055800a52c409f83be807715b4050403382ba01ca014ccd70672361a006c56d14e215b419c8a908013003411a8005061a00349eb8029104e001496b800d046a4f5c965810506c2151401486dd0066002445b831906c60bfc02a80e901ea1dd40f28e6880134b5c965823526821d6439f8008806700344468005046a4f5c01d4029801a4b2c9eb886f06c600a47f3885c8053001496b800d259608d42a2934127ae00a44378597020a257439f80ef01be1f6418c86110066001406083ef0292165c01480b8818300142c9802901dd025e39f8081821a1de2006c00d027e52c496b9341000a02041b887050e124e6402a8545061902060068081000a04fc1864081a9624eb409f873f01920b8c1168005007734640824011812e0442006c0f900221cfc00680c100760dc41b182ff01ea37e43588184807703fc00680c100221cfc9d682e3082237e2006c36101f20044006831902a100369a0867d007a0dc41b181c701b20d840fa92d726820dc49d683630dbe19f42a2818906d21d6439f8593001a011c7c684a9033217bc3ba816b25d6046c2678909010201840cf8b09162a162c01d411b89b25684233801f1c6500368fb9395001900f63b8803d03bd019610c806481f303e455c410d82761e5493f840d018a1af405a40f98022) (ReplayFast.packedGroup 6 0x116001925500021acc005800d2b360044274863f008a03fc075882305821afc02e82650aa205fc36f9239077a142c4f085e280bb0e94306404580064954000800d2b36011413386f6808b49542748001001600441d2842d09e2146441193832866234c28580630391004674784da801b1acc00840038006001400683b5012a0334022856f01710116002800d076a1d6422c873f00021ad40ba804506aa029416d4045801a001400183b5012a034a006c003000200141738ae90f7e00140008003008a00342a3836301b21ad4275861d0d6a0b9c33c805d06be19040c9823f04c901761738551273a0c141148778808b0b9c5748005012a4f5c1aa86df02861e0a004c0850471000e0048003008a01240264003808a000400486b30016000c052839313620b2c2a9810b085a208c24780b11d1e21544034045a4aa002201fccd706823b02006c4b11dc1002600280090216046c006835312910036002800900020ed417380eb000500260008009000a4d049eb863306aa00fc6eb8ebf1d86003475e403f807e15ac7138daf1c46058c712403f9d0e3a0c6e38e81001b1cbc12f40098002000c03980a50d6a0b9c4a78aee80070034004800324aa0a3a006c003000200240068553021610b40ce80338276074c1f183eb0232452c0e18c7a801b1d6433a92250eda0e942a640098006001400640038006002401f925500990026001800527d9000e00180010d6a0b9c13e800900231d0411c869f10aa1de2004c8990a3604ec2a78369042a0014477804522c217cc105915d0546080c5ed8803059e301406d93448007048421692550aa50006004800100061d84002839d02260004001876100222874411812d04d249dc462879709c64dfc002839d0ec204bc096828b20120ad474740118002000c1338001000a000c1ce81510013000c00087610782159c0bd4003800200240018011098a14641e940118002227400280010006019c00880090ec200cc25086ab00ba154409394c080bb1aac02e81dc8023000444e8009000a00040018067002200ce02c85b280230014000800300ce1d842d9823b014d000e0048001000636d446e800900060bd46da8001025a1d8400284a1078e0ddc336811b02f20d8c1ec40038012000c10b800111ba000e0048001025a00443a086b1253e000c0e58ae900ea1de407486210e6a1164174833502ee0904264400380120004001802781ae143a001c009002200040a2850f0d620e94001817328164e5448481dc80230004004812d0ec2001408d8011098a2ba428c82e109d605c2008c005068229c42b38cca8003000401380090022273c0974011800200440138009025e06e4019875925a21da404a813f0a3218cc33380c107b61a4c012806d00fe1614076405b82d20d0c02d407f83b20cf40ed406d8d7e508c46988d510be1e5c99495c92b662d0a02dc169067a31a2021c5710181009609481568003009c004800103962ba41b08363057e16dc01280298b1e518407a80d8804b009c004800115d20d8c15f80290022072c2db8ae902260fbc2cc4001804e00a40218011000208ec01486a08003002401380250296024402d80af06c200a431d813b07d602f403c82cd1e2602b4000807f02120cf4036901714f102bea62858f0bed016e004814b027600a41f5802700220734355874100b502460048025029600a41f58027002211a40a5813b0e821ac4340879126d101fe526809116e1016e03c9368804b009c0148025008722bc19e80dc804b009c00480110e82009403f86ab015e0be40c1805b0566010a057c6ab06c602bc06c849f07f616da057c4a7131d01fe0128009004e00a400883630d020dfc159895b023e042432c837107de0afc7f383d50b4e0dcc43981f902c201fa053c68106fd009600480110e82009c0e680250d5601e402e82b3112e1aac3a089390ef101760e6805b89420e9406a94ed2729009600481cd00220d840148027017a053408f82c511ce047c3a080790d0204243da86590ef21a94012402980120044013813f00b600a40048095004e040c02e4083867a328202ec0950d9900a60048011027e08d43a080270d6200a41b8809526824e6404040298d6204fc11a8095275a025a008c0270012001400889cf001d00460088027005200140078009000a0254965805b01361e7c19e86fa8023009c0088029800a0efa008c02700520014041800f0012001439f875926820d8402e80110eea1a8c3828ae906e204549d6817d03ea067a008c00906c2004457482f904350046004809526821d6439f800511de04ec053801106e24e643ca81150599004600483610272025400288ef0276029c1d69341015e1bfc9cc880d09fa1f0c00840af8012025400288ef0276029c02e83610eb21cfc1b180e709c202bc0c08149008e0b3403b883f003e0e6419388050336454a057c031003a27ac4028077015e01840b68194814f1cfc07d4083804e00a400286ad010633a46218e85175619fc76d81c51bc207b417881c081071ab400484a108621ba42cd934106c2029c0e58ae901fe2234a1c85a10dfe4e6473080e9016e1eb405987c703561ecc22d91390552020c24b40a78012025435684a1000a23bc09d888d022253147ab85fd088a104c05341279eae09aa088c73f0d5a03ee9d6936881372de419e8cac80bb))) (q (ReplayFast.packedGroup 6 0x1aec35f833d177500ee35a80a5030900d60d392e0802f000c00281050ac2003a00ac6b303be20aa004c003001200ec05440098002117400b813b0012005411a803d00021acc00185f10043155451780010006019a00cc22700d208140834015807a005c004800100e20054000800300121acc01e80170042006403b804f0bd2025c340401982761d7c359804b06c212a43a080650bde077c96b80470dbe20ac4c484fb107e01b400c87c903c600d40918321190100d68208165229d006602e83f707e2057c00c40218d6612a49868053004213042e4837b06fa00d43408a2f0aaa52441f6878d07f1014e3598741075e014c0eb404f8e821cdc39885c9009d00f600a8017000200240018075046a000400485c524761d04001813b145e155401c80770faa2f9c01e8315041e045c16f82c7299a109c13185030a0254c435c87e104aa4a849f083eb25ee103201ec7410b8a2f9c31180370e76023c1e5803d0b2a511203ac0730d02155419885f480e70d8400f8077021a0f5a038d59f0065019e25486b326e2012403d838522e647e485b832104622cb200ac01700ce002411a8003002901b61b7829680973f0410982dd052d00560258014806b008401a86b310ce0d544c440658d0247f435985f1279e014c1b0882a80bb01941f2401f8d66007c1d480a300b9019e00b800100121acc00187410a9a07f496b86810f22305a00bc0010012000c00b882f007e12ec036806709ae0c4409b406d81ca3432033c067105e00fc03b85c509761acc3a0861900da134c2f8406d9f3e12a43e380490709019e417804480bb077c7cb404f8ebe17e41858036808b1acc34091fd1c5a00fc01b814700c61014109403f8d660eac2f8403d87920e0a019c6b329a5005e0018017006500e60b580aa80670b44a5940278ece056200bc009046a4d04013801706e24e6401e86df00661f7461480b4804f00040048235002e0dc401e86df26824e643598593004e00cc3ec87dd017602fc05a403380021624004402795de1b7c2c987d90fba02ec2bc80930d761ef200bc00100121acc45a92a10bce176c14e4011975a0cf4675400f99960cf45c6400d80ce003a005cb87067a32f2004c003000a030c0824003800a0024a588003001636d408983b48017000400494b1000a105c1da800b025a00240018001082e52c40028547023618b43b7854100e5002e00480012962105c002871c80070024a5880030226004409680092962001401f811b0b4a27042bd83411995000e008800100121abc1758003001a002c10e863d0ce6012414e85c901ee06346e08016801b00140138011001a4faa013c011025a000400494b1000a3d4c08d81d10b4a040492e92f680230024a58801102260112008c00100121abc17580030022002c10e863d0ce60a742e485cb291e028c07b8dc1006e005e388941109060882008c009296200144a640098006000400489cf002e1e4c0088027001601242718e8f00b200cc1c9843f2b36178c129846e8023000400480170f26000c4e784e90002002400b87930006273c01c8a1d004e002c00888230e9e03e4acd4039800600244e78001004e002c00b87930022208c35f803301d60e4cacd81c90582094c31f86f5289a563a013c0010012005c3c98003139e009a00bc0090006005c1378039002e000c00489cf143a273c26840398072005c0018009139e01641e08571094500e60018009139e005c013c0050769005e0018009000200e400b8027000500e601c805c802f000c0388009801200040018017009200e4005812d00661264271937f1d1e178c29d816f25bd00ce070803280731acc34f8239040e08240198084802f002400284b1000a005c3b0806c802f00143b0811b0e9204b401c85e30d7a1d8401f862d0b4a124400b4039800200143b083b50a7a00143b08135007d00ce3a087710b8e13c491d864e801300040018045001200cc92a81bf07c500ce0008003008a0024400804f00ea28bc2aa8033072600e498485ec80eb3e343988870809f4954022400980ea08e492a89b10d66002c3a084a9070a1a7c99887c7040e0824004809f01221554198804f0c1e0cb41c54091841a3fcc13d40098d661a7c104820724aa002451783eb0aaa04ec8b940759362028c17380eb04724954359800b0e821a7c103820910aa002451783eb18ae155407985c70c9e13c2004c20d001101160028045076a000c4178005019100e605286b5021e41544008038808b001402289490006001496b85450c5d018e3af8140808b000435a82e7008a029414e404585ce0dc435a81d1013a0a72001c00100060bac0318045082e03ac024404580c600141ce800100060114031812d2962001408d862d0dda151c1b180d90a5201ce97b849f24b9011600080030d5e0bac02286730f3901160318005073a000ca588005008a01b668c803e808b000c00083631ea614440318005296204b424e8f410d7201b428d92f7160e0112036c2eb045a23f415b894e80c7000ca58800100da018c00194b1000200141da82eb29620014574871c80c7018c0018001296201b6089841680c7000ca58811c808b0014761400d8ada1b5a001c0010006002c92a804500920034411959b002213a450e850b1a661afc246863f256e1614a84405d8d660b9c11c89b10a8e1f7c79084f11311) (q (ReplayFast.packedGroup 6 0x40048003000a003a001c009000e000406780030ee60d9c3b880d1010e00ac00d8089001a002c373814b1fb6441402080b7027a24e499984fe800b0004001808d018e021c00d800517d61d12003c001019e000c3b983670e6a1ca43ba877101a200ac00495f5000a003c00686e7008209047ca40058002033c001802d17fa08d410940039df2001c000800905861d649ee800700020b0c02a800917be034406780c7010e01f4017802b0036022c0168089000a1b8400892a717d6009418183db0006273c05481d5095e1a4c9858491002a1aec009833d12590056919920d242a42f48dd921b2236474402f83bb054e08940d482812675000e00380010586004406380d1019e4a9c00487412552119c001855e8023000400492550585001e0008009000e08d40068ef9001d0036000800917be0344067820b0cd2558412482f50dc5001e77c8001000e0034007c011069201aa006c00d0002031c00d800717d60d840048bdf010e00b4002813f139e003c3598f96801f031c06884af019e1b84953808b002a0bfc4968929126224dc491891712161b142489214801b0004063801b000e2fac06880cf254e00243a0802f2552000c006800f002202c400a86ab1fbe4b84172401585fe0182008c90f068224d2007c0010056006c0068fdb026e034406380cf000e4a9c95482c903fe063c48f856711bd003600080090e8210444d740078002002492a80070016052c7ed850f0ded002e00080090056006c006800b027900360049255000203445ef80cf0dce44145ef80d1019e1b9c0058a2f0aaa55c406380870112074447888c909fe45ea005c8f3135d001e00080090056006c003813d026e23cc7ed89ae800f000406780d100122f7c373910524aa001c7ed800b04960262005cfdb0036031c94180cf01a24aa4045823911e612b42cc85b706de021c04588dd033e252a003c01b018e4a0c06780d12552154c003400980020014004800b06820cf450593d71249002e77c896a80133be4002800101a2031c0468087005e00ac00d896b06820cf45058925296200244e7882f095e26fc09e83b308a6049421c89b48013000400d80c7000a0d04505833d124a4a0c4ce94b1140e4d04501802301a2033c4e692a90ea6002449080e3141a281409593828013021c04581330482067c49f40019df20002001c72b008d0006004800300020014005800f139e003435993710002003c0018009139e04bc002800d0e821acc005866500222ba40788779253e0b749cc826d0e6600a430d832f1f35004600580050006002400789cf001a1994319812f00020d840088015027604bc3598741003e24143bc80770f2a03141f5840d030e3e4a008c6b300b23fa41918305026e00c4028400f8016000c0008005001e4d048b7800c801f002c004800300020014007800d025e1d04359836100222ba40e58779030603a43d681530f510046001800b001e04bc0008005001a0d8400882650aa200f400ac8dd1c0500460978005001a1d0435983610cca1d741828779007e08ec433873510aa304c01895f4801f00240018667000a025400785630135002e00480030002002c3a086b30022273c097814b002a47f43c880fd055e018c1b092eb002e072cae740178296020200ac9cf0d02044c7a98361039a01e43b787c308b6163c24f8f410c3e0bbc37483690d661d0413e834d0ef23f043838f6b26921ec43da87d903623d2415182d48023000400586b30e82000c0088791268204bc07e80150f224d0413285510c510056182877900321b7c3ee40118002002c359800900060044097868102263d4c17781cd0ede127c7a0829d090600d42f28f2129823e342a840118002002c00480030eb2025409f801106aa162436f87310e6a005401283db15f606e200ac7410d664a7c57481cb05ba03a401d83350bde567c109401180120254001801100860282008c0090eb2002c00086b300060d840088033055e005c01986b30bde005401a873927aa0074afa4017827e025403940118d661d0404a813f261a0202005c0090006000400283bf001a4d0496b873f139e004433e800b0d5e3d4c2d693ad0ef2096400740098002005c0048003009a04bc07e80270ebe1acc3a08791006e17142f48045095200e43e38be704ba0c7c0104045857a155418885f4806f0024001801700021acc3c891fd009a04bc07e802700ca01142aa8a2f066200dc1ac84a900720fb4226924080130004001804d002e1acc00481130092442201cc039070a012c0984049802e013400180090002044c34085c5004e1d04986804f009212a41c287c717ce09744708020809f1acc3a0823b0aaa1922026c027001220bc00081971bf1012e248848b01060fda013c027002e000c097875927ba009c00180a9025e1d6400b804b0eda15ac02d837f0a99012e0018027004a04bc02a875900fe000400b86b30e82002434983bd01de037c9ed80770096306c1d187b9019617e4369404b80661d64359924f0ffe015a01ac0330d660a5c0ef8988804f005c01a8027000600046fc83610a36152c01ec01f00ee1f547b34027802e002401a8113000600e40858553004e164c01e84a9009a48fc0348491026100f674c83a6806b000400b86b30012000c11a813f25ae0d842a692e100de0d5403b86df006a1f7405d8093092a) (ReplayFast.packedGroup 0 0x1df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40446 : (runProg 6 (evenMask 217) (s40446,get4 s40446 0) p40446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h109 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s40446 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z6688,(R u1 Z4 1)⟩,⟨(R Z941 u27 27),Z4675,(R Z7566 u82 82),(R Z941 u27 27)⟩,⟨Z1839,(R Z5260 u109 109),Z1839,Z1839⟩,⟨Z2631,Z5714,Z2631,Z2631⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z6807,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4972,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5353 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2717 u100 100),Z5802,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z4116,(R Z6932 u82 82),(R u71 Z369 71)⟩,⟨Z1232,Z5062,Z1232,Z1232⟩,⟨Z2228,(R Z5509 u100 100),Z2228,Z2228⟩,⟨Z2914,(R Z5976 u82 82),Z2914,Z2914⟩⟩,⟨⟨(R Z646 u79 79),Z4405,Z7197,(R Z646 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5156 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,(R Z5629 u109 109),Z2408,Z2408⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6296 u82 82),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3617,Z6725,(R u65 Z23 65)⟩,⟨Z976,(R Z4708 u127 127),Z7732,Z976⟩,⟨Z1903,Z5281,Z1903,Z1903⟩,⟨Z2656,(R Z5737 u127 127),Z2656,Z2656⟩⟩,⟨⟨Z291,Z3824,Z6858,Z291⟩,⟨(R u7 Z1132 7),(R Z5000 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z5370,Z2070,Z2070⟩,⟨Z2771,(R Z5824 u109 109),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z452 12),Z4162,(R Z7039 u82 82),(R u12 Z452 12)⟩,⟨(R u28 Z1302 28),(R Z5080 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u12 Z2246 12),(R (R Z5565 u109 109) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z2949 121),Z6040,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4495 u100 100),Z7284,(R (R Z701 u94 94) u110 110)⟩,⟨Z1744,Z5176,Z1744,Z1744⟩,⟨Z2459,Z5648,Z2459,Z2459⟩,⟨Z3353,(R Z6380 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z6747,(R u1 Z40 1)⟩,⟨Z1003,(R Z4913 u109 109),Z7844,Z1003⟩,⟨Z1951,Z5300,Z1951,Z1951⟩,⟨Z2673,(R Z5765 u109 109),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z6879,(R u7 Z315 7)⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5386,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2833,Z5841,Z2833,Z2833⟩⟩,⟨⟨Z493,Z4235,Z7069,Z493⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5117,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u12 Z2262 12),(R Z5592 u100 100),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6120,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z774,Z4571,(R Z7404 u82 82),Z774⟩,⟨Z1788,(R Z5192 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2512 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3425,Z6468,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R Z6779 u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z4935,Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z5336,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2690,Z5784,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z337 7),Z4056,Z6899,(R u7 Z337 7)⟩,⟨Z1213,(R Z5041 u127 127),Z1213,Z1213⟩,⟨Z2198,(R Z5402 u127 127),Z2198,Z2198⟩,⟨Z2874,Z5860,Z2874,Z2874⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4278,Z7124,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5134 u100 100),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5612,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3071,Z6220,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z851 65),(R Z4638 u109 109),(R Z7509 u82 82),(R u65 Z851 65)⟩,⟨Z1823,(R Z5235 u100 100),Z1823,Z1823⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5696 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3498,Z6622,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3551,Z6700,(R u1 Z10 1)⟩,⟨(R u91 Z948 91),Z4686,Z7607,(R u91 Z948 91)⟩,⟨Z1844,(R Z5267 u127 127),Z1844,Z1844⟩,⟨Z2635,(R Z5725 u109 109),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,Z6813,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4981,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,(R Z5357 u100 100),Z2036,Z2036⟩,⟨(R (R Z2740 u54 54) u61 61),Z5809,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4123,Z6939,(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5066,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z5530 u100 100),Z2234,Z2234⟩,⟨Z2923,Z6000,Z2923,Z2923⟩⟩,⟨⟨Z652,Z4462,(R Z7204 u82 82),Z652⟩,⟨(R u65 Z1703 65),Z5163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2417,Z5633,Z2417,Z2417⟩,⟨Z3320,Z6324,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z6731,(R u65 Z27 65)⟩,⟨Z980,Z4716,Z7808,Z980⟩,⟨Z1920,(R Z5286 u109 109),Z1920,Z1920⟩,⟨Z2661,Z5741,Z2661,Z2661⟩⟩,⟨⟨Z295,Z3828,Z6863,Z295⟩,⟨(R u7 Z1145 7),Z5005,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u100 100),(R Z5374 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z2807 126),(R Z5828 u109 109),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z472,Z4172,Z7049,Z472⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5084,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2250,Z5578,Z2250,Z2250⟩,⟨(R u121 Z2954 121),Z6056,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4508 u100 100),Z7294,(R u7 Z707 7)⟩,⟨Z1757,Z5180,Z1757,Z1757⟩,⟨(R Z2479 u64 64),(R Z5653 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3373,Z6404,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z6756,(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u92 92),Z4917,Z7850,(R (R Z1018 u82 82) u92 92)⟩,⟨Z1962,Z5304,Z1962,Z1962⟩,⟨Z2677,Z5769,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),Z3868,Z6885,(R u71 Z319 71)⟩,⟨Z1198,(R Z5029 u109 109),Z1198,Z1198⟩,⟨(R u46 Z2137 46),(R Z5390 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2839,(R Z5846 u127 127),Z2839,Z2839⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4246,Z7076,(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5121,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2280,(R Z5596 u100 100),Z2280,Z2280⟩,⟨(R u57 Z3019 57),Z6152,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z799,(R Z4590 u109 109),Z7420,Z799⟩,⟨Z1803,Z5199,Z1803,Z1803⟩,⟨(R u121 Z2541 121),(R Z5678 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,Z6488,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z6789,Z141⟩,⟨Z1054,Z4942,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5341,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2696,(R Z5788 u127 127),Z2696,Z2696⟩⟩,⟨⟨(R u7 Z341 7),(R Z4074 u100 100),Z6906,(R u7 Z341 7)⟩,⟨Z1220,Z5048,Z1220,Z1220⟩,⟨Z2210,Z5406,Z2210,Z2210⟩,⟨Z2878,(R Z5865 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4288,Z7149,(R u28 (R u12 Z565 12) 28)⟩,⟨Z1606,(R Z5140 u109 109),Z1606,Z1606⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5616 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6240 u82 82),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z859 u82 82),(R Z4644 u109 109),(R Z7519 u82 82),(R Z859 u82 82)⟩,⟨Z1827,Z5240,Z1827,Z1827⟩,⟨Z2607,(R (R Z5701 u100 100) u127 127),Z2607,Z2607⟩,⟨Z3505,Z6636,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z6713,(R u1 Z15 1)⟩,⟨(R u91 Z961 91),Z4695,Z7642,(R u91 Z961 91)⟩,⟨Z1885,Z5271,Z1885,Z1885⟩,⟨Z2643,(R Z5729 u109 109),Z2643,Z2643⟩⟩,⟨⟨Z267,Z3800,Z6822,Z267⟩,⟨Z1106,Z4985,Z1106,Z1106⟩,⟨Z2047,(R Z5361 u100 100),Z2047,Z2047⟩,⟨Z2757,(R Z5815 u127 127),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z421 65),Z4136,(R Z6956 u82 82),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z5538,Z2238,Z2238⟩,⟨(R Z2929 u128 128),Z6016,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4478 u100 100),Z7265,(R u46 Z661 46)⟩,⟨Z1715,(R Z5168 u109 109),Z1715,Z1715⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5637 u127 127),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3326,Z6340,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z6736,(R u65 Z31 65)⟩,⟨(R u28 Z984 28),(R Z4728 u127 127),Z7825,(R u28 Z984 28)⟩,⟨Z1924,(R Z5290 u109 109),Z1924,Z1924⟩,⟨Z2665,Z5757,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3833,Z6867,(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5009,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2082 u100 100),Z5378,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z2815 126),(R Z5832 u109 109),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,Z4180,Z7056,Z484⟩,⟨(R u95 (R u91 Z1385 91) 95),Z5105,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2254,(R Z5583 u127 127),Z2254,Z2254⟩,⟨(R u121 Z2958 121),Z6084,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4524 u109 109),Z7301,(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),Z5184,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2498,(R Z5660 u100 100),Z2498,Z2498⟩,⟨Z3384,Z6428,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,Z6760,(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u92 92),Z4921,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1971 u110 110),Z5308,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2681,(R Z5773 u127 127),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),Z3882,Z6889,(R u71 Z326 71)⟩,⟨Z1204,(R Z5033 u109 109),Z1204,Z1204⟩,⟨Z2171,(R Z5394 u109 109),Z2171,Z2171⟩,⟨Z2854,Z5850,Z2854,Z2854⟩⟩,⟨⟨(R u12 Z551 12),(R Z4252 u127 127),(R Z7082 u82 82),(R u12 Z551 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5125,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5600 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u57 Z3030 57),Z6172,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4614,Z7482,(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1814 u100 100),Z5203,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2548 121),(R (R Z5684 u100 100) u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z6516,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3756,(R Z6794 u82 82),(R Z188 u76 76)⟩,⟨Z1070,Z4946,Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z5345,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2703,(R Z5792 u109 109),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z361 71),Z4084,Z6914,(R u71 Z361 71)⟩,⟨Z1224,Z5052,Z1224,Z1224⟩,⟨Z2217,Z5410,Z2217,Z2217⟩,⟨Z2897,(R Z5871 u127 127),Z2897,Z2897⟩⟩,⟨⟨Z603,Z4298,Z7158,Z603⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5146,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5621,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6264,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z879,Z4655,(R Z7547 u82 82),Z879⟩,⟨Z1831,(R Z5246 u127 127),Z1831,Z1831⟩,⟨(R Z2612 u82 82),(R Z5705 u100 100),(R Z2612 u82 82),(R Z2612 u82 82)⟩,⟨Z3521,Z6652,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z6717 u82 82),(R u65 Z19 65)⟩,⟨(R u28 Z972 28),Z4702,Z7723,(R u28 Z972 28)⟩,⟨Z1895,(R Z5276 u127 127),Z1895,Z1895⟩,⟨Z2647,Z5733,Z2647,Z2647⟩⟩,⟨⟨Z287,Z3806,Z6833,Z287⟩,⟨(R Z1126 u94 94),(R Z4993 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,(R Z5365 u109 109),Z2055,Z2055⟩,⟨Z2766,(R Z5819 u109 109),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z428 65),Z4150,Z7029,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5076 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5551 u109 109),Z2242,Z2242⟩,⟨(R u57 Z2945 57),Z6028,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,(R Z4487 u100 100),Z7273,Z680⟩,⟨Z1729,Z5172,Z1729,Z1729⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5644,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3335,(R Z6356 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z6743,Z35⟩,⟨(R u28 Z988 28),Z4905,Z7829,(R u28 Z988 28)⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨Z2669,(R Z5761 u109 109),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),Z3841,Z6875,(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5382 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2825,(R (R Z5836 u109 109) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),(R Z4221 u109 109),Z7063,(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5113,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2258 12),(R Z5588 u100 100),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z2962 121),Z6108,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z765 12),Z4546,Z7380,(R u12 Z765 12)⟩,⟨Z1765,Z5188,Z1765,Z1765⟩,⟨(R Z2505 u128 128),(R Z5665 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3390,Z6444,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,Z6767,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z4930,Z1038,Z1038⟩,⟨(R Z1976 u110 110),(R Z5312 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2685,Z5780,Z2685,Z2685⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3886,Z6895,(R (R u71 Z333 71) u79 79)⟩,⟨Z1208,Z5037,Z1208,Z1208⟩,⟨(R Z2187 u110 110),Z5398,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2863,Z5854,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z555 12),(R Z4268 u100 100),(R Z7092 u82 82),(R u12 Z555 12)⟩,⟨(R u95 Z1484 95),(R (R Z5130 u100 100) u109 109),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u46 Z2299 46),Z5608,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6192,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4631 u109 109),(R Z7498 u82 82),(R u1 Z814 1)⟩,⟨Z1819,(R Z5227 u109 109),Z1819,Z1819⟩,⟨Z2560,(R Z5691 u100 100),Z2560,Z2560⟩,⟨Z3488,Z6532,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3775,(R Z6801 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,Z4950,Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z5349,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2713 u100 100),Z5796,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z365 71),Z4104,Z6924,(R u71 Z365 71)⟩,⟨Z1228,Z5057,Z1228,Z1228⟩,⟨Z2223,(R Z5414 u127 127),Z2223,Z2223⟩,⟨(R (R Z2904 u54 54) u64 64),Z5964,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z620,Z4308,Z7168,Z620⟩,⟨(R u1 Z1672 1),Z5151,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z5625 u109 109),Z2402,Z2402⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6284,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z887,Z4666,(R Z7557 u82 82),Z887⟩,⟨Z1835,(R Z5253 u100 100),Z1835,Z1835⟩,⟨Z2623,Z5710,Z2623,Z2623⟩,⟨Z3530,Z6668,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z6692,(R u1 Z5 1)⟩,⟨(R Z942 u27 27),Z4676,Z7577,(R Z942 u27 27)⟩,⟨Z1841,Z5261,Z1841,Z1841⟩,⟨Z2632,Z5715,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z6810,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4975,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5354 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2718 u100 100),Z5804,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4120 u127 127),Z6933,(R u71 Z370 71)⟩,⟨Z1233,Z5063,Z1233,Z1233⟩,⟨Z2230,Z5512,Z2230,Z2230⟩,⟨Z2916,Z5980,Z2916,Z2916⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4407,Z7198,(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5157 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2411,(R Z5630 u109 109),Z2411,Z2411⟩,⟨Z3317,Z6300,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,Z6726,(R u65 Z24 65)⟩,⟨Z977,Z4709,Z7798,Z977⟩,⟨Z1909,Z5283,Z1909,Z1909⟩,⟨Z2658,Z5738,Z2658,Z2658⟩⟩,⟨⟨Z292,Z3825,Z6859,Z292⟩,⟨(R u7 Z1135 7),Z5002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5371,Z2071,Z2071⟩,⟨(R u126 Z2800 126),(R Z5825 u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4164,Z7045,(R u12 Z453 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5081,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2247,Z5570,Z2247,Z2247⟩,⟨(R u121 Z2950 121),Z6044,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4496 u100 100),Z7287,(R (R Z702 u94 94) u110 110)⟩,⟨Z1746,(R Z5177 u127 127),Z1746,Z1746⟩,⟨Z2463,Z5650,Z2463,Z2463⟩,⟨Z3357,(R Z6384 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z6748,(R u1 Z41 1)⟩,⟨Z1006,Z4914,Z7845,Z1006⟩,⟨Z1954,Z5301,Z1954,Z1954⟩,⟨Z2674,(R Z5766 u109 109),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z6882,(R u7 Z316 7)⟩,⟨Z1193,(R Z5020 u127 127),Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z5387,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2834,(R Z5842 u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u12 Z500 12),Z4236,Z7070,(R u12 Z500 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5118,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2269,(R Z5593 u100 100),Z2269,Z2269⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6124,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z777 12),Z4582,(R Z7406 u82 82),(R u12 Z777 12)⟩,⟨Z1789,Z5195,Z1789,Z1789⟩,⟨(R u57 Z2518 57),(R (R Z5672 u100 100) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3427,Z6472,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,Z6785,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,Z4939,Z1050,Z1050⟩,⟨(R u7 Z1987 7),Z5338,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2691,(R Z5785 u127 127),Z2691,Z2691⟩⟩,⟨⟨(R u7 Z338 7),Z4058,Z6900,(R u7 Z338 7)⟩,⟨Z1215,Z5045,Z1215,Z1215⟩,⟨Z2200,Z5403,Z2200,Z2200⟩,⟨(R Z2875 u127 127),(R Z5862 u127 127),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4282 u109 109),Z7145,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u95 (R u91 Z1584 91) 95),(R Z5135 u100 100),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5613,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u28 Z3091 28),Z6224,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4640 u109 109),(R Z7511 u82 82),(R u65 Z853 65)⟩,⟨Z1824,Z5237,Z1824,Z1824⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5698 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3500,Z6624,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,Z6704,(R u1 Z12 1)⟩,⟨(R u91 Z952 91),Z4688,Z7613,(R u91 Z952 91)⟩,⟨Z1871,Z5268,Z1871,Z1871⟩,⟨Z2639,(R Z5726 u109 109),Z2639,Z2639⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,Z6815,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4982,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,(R Z5358 u100 100),Z2041,Z2041⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5810 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z410,Z4124,Z6940,Z410⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5067,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2235,(R Z5534 u109 109),Z2235,Z2235⟩,⟨(R Z2925 u128 128),Z6004,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z653,Z4464,Z7224,Z653⟩,⟨(R u65 Z1704 65),(R Z5165 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2418,Z5634,Z2418,Z2418⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z6732,(R u65 Z28 65)⟩,⟨(R u28 Z981 28),(R Z4720 u127 127),Z7810,(R u28 Z981 28)⟩,⟨(R Z1921 u109 109),(R Z5287 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2662,Z5750,Z2662,Z2662⟩⟩,⟨⟨Z296,Z3829,Z6864,Z296⟩,⟨(R u7 Z1148 7),Z5006,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z5375,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z2809 126),(R Z5829 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,Z4174,Z7052,Z473⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5085,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u12 Z2251 12),Z5579,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u121 Z2955 121),Z6060,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4510 u100 100) u127 127),Z7295,(R u7 Z710 7)⟩,⟨Z1758,Z5181,Z1758,Z1758⟩,⟨Z2485,(R (R Z5655 u100 100) u109 109),Z2485,Z2485⟩,⟨Z3375,Z6408,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z6757,(R u65 Z62 65)⟩,⟨(R Z1019 u82 82),Z4918,Z7851,(R Z1019 u82 82)⟩,⟨Z1963,Z5305,Z1963,Z1963⟩,⟨Z2678,Z5770,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z321 71),Z3875,Z6886,(R u71 Z321 71)⟩,⟨Z1200,(R Z5030 u109 109),Z1200,Z1200⟩,⟨(R Z2160 u58 58),(R Z5391 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2848,Z5847,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z548 12),Z4248,Z7078,(R u12 Z548 12)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5122,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R Z2289 u100 100),(R (R Z5597 u100 100) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u57 Z3020 57),Z6154,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z800,Z4594,Z7461,Z800⟩,⟨Z1805,(R Z5200 u109 109),Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3445,Z6492,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z160,Z3742,Z6790,Z160⟩,⟨Z1056,Z4943,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5342,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2697,(R Z5789 u109 109),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z342 7),(R Z4076 u100 100),Z6909,(R u7 Z342 7)⟩,⟨Z1221,Z5049,Z1221,Z1221⟩,⟨Z2212,(R Z5407 u127 127),Z2212,Z2212⟩,⟨Z2884,Z5866,Z2884,Z2884⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4292,Z7150,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1623 28),Z5141,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5617 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6244,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z873,(R (R Z4646 u109 109) u127 127),(R Z7520 u82 82),Z873⟩,⟨Z1828,Z5241,Z1828,Z1828⟩,⟨(R Z2608 u82 82),(R Z5702 u100 100),(R Z2608 u82 82),(R Z2608 u82 82)⟩,⟨Z3506,Z6640,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z6714,(R u1 Z16 1)⟩,⟨Z966,Z4696,Z7672,Z966⟩,⟨Z1888,Z5273,Z1888,Z1888⟩,⟨Z2644,(R Z5730 u109 109),Z2644,Z2644⟩⟩,⟨⟨Z268,Z3801,Z6823,Z268⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨Z2052,(R (R Z5362 u100 100) u127 127),Z2052,Z2052⟩,⟨Z2758,(R Z5816 u127 127),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z422 65),Z4140,Z6981,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5071,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2239,(R Z5541 u127 127),Z2239,Z2239⟩,⟨(R Z2930 u128 128),Z6020,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z663,(R (R Z4482 u100 100) u109 109),Z7266,Z663⟩,⟨Z1723,(R Z5169 u109 109),Z1723,Z1723⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5638,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3328,Z6344,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z6740,(R u65 Z32 65)⟩,⟨(R u28 Z985 28),(R Z4730 u127 127),Z7826,(R u28 Z985 28)⟩,⟨Z1925,(R (R Z5291 u109 109) u127 127),Z1925,Z1925⟩,⟨Z2666,Z5758,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z305 7),Z3835,Z6869,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5379,Z2083,Z2083⟩,⟨(R u126 Z2816 126),(R Z5833 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,Z4182,Z7060,Z485⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5107 u109 109),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u12 Z2255 12),(R Z5585 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z2959 121),Z6092,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4528,Z7303,(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),Z5185,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5661 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3385,Z6432,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z6761,(R u65 Z68 65)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R Z5309 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2682,Z5777,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z328 71),Z3883,Z6890,(R u71 Z328 71)⟩,⟨Z1205,(R Z5034 u109 109),Z1205,Z1205⟩,⟨Z2177,(R Z5395 u109 109),Z2177,Z2177⟩,⟨Z2855,(R Z5851 u127 127),Z2855,Z2855⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4262,(R Z7083 u82 82),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5126 u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5601,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u57 Z3032 57),Z6176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4616,Z7484,(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1815 u100 100),Z5204,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2550 121),(R (R Z5685 u100 100) u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3470,Z6520,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3757,(R Z6795 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1071,Z4947,Z1071,Z1071⟩,⟨(R u71 Z2010 71),Z5346,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2705,(R Z5793 u109 109),Z2705,Z2705⟩⟩,⟨⟨(R u71 Z362 71),(R Z4092 u109 109),(R Z6918 u82 82),(R u71 Z362 71)⟩,⟨Z1225,(R Z5053 u127 127),Z1225,Z1225⟩,⟨Z2219,(R Z5411 u127 127),Z2219,Z2219⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5872 u127 127),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z606,Z4300,Z7163,Z606⟩,⟨Z1659,Z5148,Z1659,Z1659⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5622,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6268,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z882,Z4656,(R Z7550 u82 82),Z882⟩,⟨Z1832,(R Z5248 u100 100),Z1832,Z1832⟩,⟨Z2613,(R (R Z5706 u100 100) u127 127),Z2613,Z2613⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6719,(R u65 Z20 65)⟩,⟨Z973,Z4703,Z7726,Z973⟩,⟨Z1897,(R Z5277 u109 109),Z1897,Z1897⟩,⟨Z2649,Z5734,Z2649,Z2649⟩⟩,⟨⟨Z288,Z3818,Z6836,Z288⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4994 u100 100) u109 109),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2058,Z5366,Z2058,Z2058⟩,⟨Z2767,(R Z5820 u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z430 65),Z4152,Z7030,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5077,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5559 u109 109),Z2243,Z2243⟩,⟨(R u57 Z2946 57),Z6030,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,(R Z4488 u100 100),Z7274,Z683⟩,⟨Z1734,Z5173,Z1734,Z1734⟩,⟨Z2454,Z5645,Z2454,Z2454⟩,⟨Z3341,(R Z6360 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,Z6744,(R u1 Z36 1)⟩,⟨Z989,Z4908,Z7831,Z989⟩,⟨(R u46 Z1933 46),(R Z5297 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2670,(R Z5762 u109 109),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z311 7),Z3854,Z6876,(R u7 Z311 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5015,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2112 121),Z5383,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2826,(R (R Z5837 u109 109) u127 127),Z2826,Z2826⟩⟩,⟨⟨(R Z489 u76 76),(R Z4222 u109 109),Z7064,(R Z489 u76 76)⟩,⟨(R u28 Z1407 28),(R Z5114 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2259,(R Z5589 u100 100),Z2259,Z2259⟩,⟨(R u121 Z2963 121),Z6112,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4548,Z7391,(R u12 Z769 12)⟩,⟨Z1771,(R Z5189 u127 127),Z1771,Z1771⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5668 u100 100),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3410,Z6448,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,Z6772,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z4931,Z1041,Z1041⟩,⟨Z1977,Z5330,Z1977,Z1977⟩,⟨Z2686,Z5781,Z2686,Z2686⟩⟩,⟨⟨Z334,(R Z3927 u100 100),Z6896,Z334⟩,⟨Z1209,Z5038,Z1209,Z1209⟩,⟨(R Z2188 u110 110),Z5399,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2864,Z5855,Z2864,Z2864⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4272,(R Z7094 u82 82),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u95 Z1485 95),(R Z5131 u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u46 Z2304 46),(R Z5609 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3058 121),Z6208,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4632 u109 109),(R Z7499 u82 82),(R u1 Z817 1)⟩,⟨Z1820,Z5230,Z1820,Z1820⟩,⟨Z2576,(R (R Z5692 u100 100) u127 127),Z2576,Z2576⟩,⟨Z3489,Z6604,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3776,(R Z6803 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,(R Z4951 u127 127),Z1075,Z1075⟩,⟨(R u71 Z2018 71),Z5350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2714,Z5797,Z2714,Z2714⟩⟩,⟨⟨(R u71 Z366 71),Z4108,Z6925,(R u71 Z366 71)⟩,⟨Z1229,Z5059,Z1229,Z1229⟩,⟨Z2224,Z5415,Z2224,Z2224⟩,⟨Z2905,Z5968,Z2905,Z2905⟩⟩,⟨⟨Z621,(R Z4310 u127 127),Z7169,Z621⟩,⟨(R u65 Z1689 65),Z5152,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,(R Z5626 u109 109),Z2404,Z2404⟩,⟨(R (R Z3232 u61 61) u64 64),Z6288,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z917,Z4668,(R Z7560 u82 82),Z917⟩,⟨Z1836,(R Z5256 u100 100),Z1836,Z1836⟩,⟨Z2625,Z5711,Z2625,Z2625⟩,⟨Z3531,Z6672,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z6694,(R u1 Z6 1)⟩,⟨(R Z943 u27 27),Z4680,Z7586,(R Z943 u27 27)⟩,⟨Z1842,Z5264,Z1842,Z1842⟩,⟨Z2633,(R Z5716 u127 127),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z6811,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z4977,Z1088,Z1088⟩,⟨Z2024,(R (R Z5355 u100 100) u109 109),Z2024,Z2024⟩,⟨Z2719,Z5805,Z2719,Z2719⟩⟩,⟨⟨Z387,Z4121,Z6934,Z387⟩,⟨Z1234,Z5064,Z1234,Z1234⟩,⟨Z2232,Z5519,Z2232,Z2232⟩,⟨Z2917,Z5984,Z2917,Z2917⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4412,Z7199,(R (R Z649 u79 79) u109 109)⟩,⟨(R u65 Z1700 65),Z5158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2413,(R (R Z5631 u109 109) u127 127),Z2413,Z2413⟩,⟨Z3318,Z6304,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z6728,(R u65 Z25 65)⟩,⟨(R u28 Z978 28),Z4712,Z7799,(R u28 Z978 28)⟩,⟨(R Z1918 u109 109),(R Z5284 u127 127),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2659,Z5739,Z2659,Z2659⟩⟩,⟨⟨Z293,Z3826,Z6860,Z293⟩,⟨(R u7 Z1139 7),Z5003,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R Z5372 u127 127),Z2072,Z2072⟩,⟨(R u126 Z2803 126),(R Z5826 u109 109),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4168,Z7046,(R u12 Z456 12)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5082,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2248,Z5573,Z2248,Z2248⟩,⟨(R u121 Z2951 121),(R Z6048 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4500 u100 100),Z7291,(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,Z5178,Z1755,Z1755⟩,⟨(R u46 Z2469 46),(R Z5651 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3359,(R Z6392 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,Z6749,(R u1 Z42 1)⟩,⟨Z1015,Z4915,Z7848,Z1015⟩,⟨Z1956,(R Z5302 u127 127),Z1956,Z1956⟩,⟨Z2675,(R (R Z5767 u109 109) u127 127),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),Z3862,Z6883,(R u7 Z317 7)⟩,⟨Z1195,Z5022,Z1195,Z1195⟩,⟨(R Z2131 u109 109),Z5388,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2836,Z5843,Z2836,Z2836⟩⟩,⟨⟨(R Z519 u27 27),Z4240,Z7074,(R Z519 u27 27)⟩,⟨(R u28 Z1412 28),(R Z5119 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,(R Z5594 u100 100),Z2271,Z2271⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6128,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z782,Z4584,(R Z7409 u82 82),Z782⟩,⟨Z1790,(R Z5196 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2535 121),(R Z5673 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3428,Z6476,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z6786,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4940 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5339 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2693,Z5786,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z339 7),Z4060,(R Z6903 u82 82),(R u7 Z339 7)⟩,⟨Z1217,(R Z5046 u127 127),Z1217,Z1217⟩,⟨Z2202,Z5404,Z2202,Z2202⟩,⟨(R Z2876 u127 127),Z5863,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4284 u109 109),Z7146,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5136 u100 100),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5614,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6232,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4641 u109 109),(R Z7514 u82 82),(R u65 Z854 65)⟩,⟨Z1825,Z5238,Z1825,Z1825⟩,⟨Z2589,(R Z5699 u100 100),Z2589,Z2589⟩,⟨Z3501,Z6628,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z6708,(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z4692 u127 127),Z7626,(R u91 Z954 91)⟩,⟨Z1876,(R Z5269 u109 109),Z1876,Z1876⟩,⟨Z2640,(R Z5727 u109 109),Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3791,Z6816,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4983 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,(R Z5359 u100 100),Z2042,Z2042⟩,⟨(R (R Z2743 u54 54) u61 61),Z5812,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,Z6942,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5068,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z5535,Z2236,Z2236⟩,⟨(R Z2926 u128 128),Z6008,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z654,(R Z4472 u100 100),Z7227,Z654⟩,⟨Z1706,(R Z5166 u109 109),Z1706,Z1706⟩,⟨Z2423,Z5635,Z2423,Z2423⟩,⟨Z3322,Z6332,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z6733,(R u65 Z29 65)⟩,⟨Z982,Z4722,Z7813,Z982⟩,⟨(R Z1922 u109 109),(R Z5288 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2663,(R Z5753 u109 109),Z2663,Z2663⟩⟩,⟨⟨Z297,Z3830,Z6865,Z297⟩,⟨(R u71 Z1158 71),Z5007,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u100 100),Z5376,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z2812 126),(R Z5830 u109 109),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,Z4176,(R Z7054 u82 82),Z476⟩,⟨(R u91 Z1381 91),Z5086,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u12 Z2252 12),(R Z5580 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z2956 121),Z6076,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4512 u100 100) u127 127),Z7299,(R u7 Z714 7)⟩,⟨(R Z1759 u100 100),(R Z5182 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2487,(R Z5656 u100 100),Z2487,Z2487⟩,⟨Z3378,Z6420,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z6758,(R u65 Z63 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4919,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1966,(R Z5306 u127 127),Z1966,Z1966⟩,⟨Z2679,Z5771,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z322 71),Z3880,(R Z6887 u82 82),(R u71 Z322 71)⟩,⟨Z1202,(R Z5031 u109 109),Z1202,Z1202⟩,⟨Z2164,(R Z5392 u109 109),Z2164,Z2164⟩,⟨Z2850,Z5848,Z2850,Z2850⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4249 u127 127),Z7079,(R u28 (R u12 Z549 12) 28)⟩,⟨Z1447,Z5123,Z1447,Z1447⟩,⟨(R (R Z2290 u76 76) u100 100),Z5598,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u57 Z3021 57),Z6156,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z804,Z4600,Z7463,Z804⟩,⟨Z1808,Z5201,Z1808,Z1808⟩,⟨(R u121 Z2544 121),(R (R Z5680 u100 100) u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3446,Z6508,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3750,Z6791,(R u12 Z161 12)⟩,⟨Z1058,(R Z4944 u109 109),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z5343,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2699,(R Z5790 u109 109),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z343 7),Z4080,Z6911,(R u7 Z343 7)⟩,⟨Z1222,(R Z5050 u127 127),Z1222,Z1222⟩,⟨Z2214,Z5408,Z2214,Z2214⟩,⟨Z2885,(R Z5868 u127 127),Z2885,Z2885⟩⟩,⟨⟨Z599,Z4294,Z7153,Z599⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5142,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5618,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R Z3121 u92 92),Z6248,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z875,Z4650,(R Z7521 u82 82),Z875⟩,⟨Z1829,Z5242,Z1829,Z1829⟩,⟨(R Z2610 u82 82),(R Z5703 u100 100),(R Z2610 u82 82),(R Z2610 u82 82)⟩,⟨Z3517,Z6644,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,Z6715,(R u1 Z17 1)⟩,⟨Z970,Z4699,Z7681,Z970⟩,⟨Z1893,Z5274,Z1893,Z1893⟩,⟨Z2645,(R (R Z5731 u109 109) u127 127),Z2645,Z2645⟩⟩,⟨⟨Z269,Z3803,Z6826,Z269⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4991 u100 100),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2053,Z5363,Z2053,Z2053⟩,⟨Z2761,(R Z5817 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z424 65),(R Z4142 u100 100),Z6985,(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5072 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2240,(R Z5543 u109 109),Z2240,Z2240⟩,⟨(R u57 Z2939 57),Z6022,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4484 u100 100) u109 109),Z7267,(R u46 Z667 46)⟩,⟨Z1724,(R Z5170 u109 109),Z1724,Z1724⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5641,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3331,Z6348,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z6741,(R u65 Z33 65)⟩,⟨Z986,(R Z4732 u127 127),Z7827,Z986⟩,⟨(R u46 Z1926 46),Z5292,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2667,Z5759,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),Z3839,Z6871,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5011 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5380,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),(R (R Z5834 u109 109) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,Z4184,Z7061,Z486⟩,⟨(R (R u91 Z1391 91) u92 92),Z5108,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2256,(R Z5586 u127 127),Z2256,Z2256⟩,⟨(R u121 Z2960 121),Z6100,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z758,Z4532,Z7342,Z758⟩,⟨Z1763,(R Z5186 u127 127),Z1763,Z1763⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5663 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3386,Z6436,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z6764,(R u65 Z70 65)⟩,⟨Z1025,Z4927,Z1025,Z1025⟩,⟨(R Z1974 u110 110),Z5310,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2683,(R Z5778 u127 127),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z329 71),Z3884,Z6893,(R u71 Z329 71)⟩,⟨Z1206,(R (R Z5035 u109 109) u127 127),Z1206,Z1206⟩,⟨(R Z2183 u110 110),(R (R Z5396 u109 109) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2857,(R Z5852 u127 127),Z2857,Z2857⟩⟩,⟨⟨(R u12 Z553 12),Z4264,(R Z7084 u82 82),(R u12 Z553 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5127 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5602,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z3046 121),(R Z6180 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4618 u127 127),(R Z7490 u82 82),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1816 u100 100),Z5206,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2551 121),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3472,Z6524,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3762,(R Z6798 u82 82),(R Z190 u100 100)⟩,⟨Z1072,Z4948,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z5347,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2707,(R Z5794 u109 109),Z2707,Z2707⟩⟩,⟨⟨(R u71 Z363 71),Z4096,Z6919,(R u71 Z363 71)⟩,⟨Z1226,Z5054,Z1226,Z1226⟩,⟨Z2220,Z5412,Z2220,Z2220⟩,⟨(R (R Z2900 u54 54) u64 64),Z5956,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z609,Z4304,Z7165,Z609⟩,⟨(R u1 Z1663 1),(R Z5149 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2370 46),Z5623,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u126 Z3197 126),Z6272,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z884,Z4660,(R Z7551 u82 82),Z884⟩,⟨Z1833,(R (R Z5250 u100 100) u109 109),Z1833,Z1833⟩,⟨Z2619,(R (R Z5707 u100 100) u127 127),Z2619,Z2619⟩,⟨Z3527,Z6660,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6720,(R u65 Z21 65)⟩,⟨Z974,Z4704,Z7728,Z974⟩,⟨Z1898,Z5278,Z1898,Z1898⟩,⟨Z2651,Z5735,Z2651,Z2651⟩⟩,⟨⟨Z289,Z3821,Z6856,Z289⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4995 u100 100),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2059,Z5367,Z2059,Z2059⟩,⟨Z2769,(R Z5821 u109 109),Z2769,Z2769⟩⟩,⟨⟨Z436,Z4156,Z7037,Z436⟩,⟨Z1288,Z5078,Z1288,Z1288⟩,⟨Z2244,(R Z5562 u109 109),Z2244,Z2244⟩,⟨(R u57 Z2947 57),Z6032,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,(R Z4492 u100 100),Z7275,Z689⟩,⟨Z1735,Z5174,Z1735,Z1735⟩,⟨(R u46 Z2456 46),(R Z5646 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3351,(R Z6372 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z6745,(R u1 Z38 1)⟩,⟨(R u28 Z990 28),Z4910,Z7832,(R u28 Z990 28)⟩,⟨Z1937,Z5298,Z1937,Z1937⟩,⟨Z2671,(R Z5763 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z312 7),Z3858,Z6877,(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5384,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2827,Z5838,Z2827,Z2827⟩⟩,⟨⟨(R Z490 u76 76),(R Z4224 u109 109),Z7066,(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5115 u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u12 Z2260 12),(R (R Z5590 u100 100) u109 109),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u121 Z2964 121),(R Z6114 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4560 u109 109),(R Z7398 u82 82),(R u12 Z770 12)⟩,⟨Z1773,Z5190,Z1773,Z1773⟩,⟨Z2507,(R Z5669 u100 100),Z2507,Z2507⟩,⟨Z3422,Z6452,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,Z6773,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4932,Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5332 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2688,(R Z5782 u127 127),Z2688,Z2688⟩⟩,⟨⟨(R u7 Z335 7),Z3955,Z6897,(R u7 Z335 7)⟩,⟨Z1210,Z5039,Z1210,Z1210⟩,⟨Z2189,Z5400,Z2189,Z2189⟩,⟨(R Z2872 u127 127),Z5857,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4274,Z7103,(R u12 Z557 12)⟩,⟨(R u95 Z1487 95),(R Z5132 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2310,Z5610,Z2310,Z2310⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6212,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4633 u109 109),(R Z7504 u82 82),(R u1 Z823 1)⟩,⟨Z1821,Z5231,Z1821,Z1821⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5693 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3491,Z6612,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3778,(R Z6804 u82 82),Z194⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z5351 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2715 u100 100),Z5799,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u71 Z367 71),Z4112,Z6926,(R u71 Z367 71)⟩,⟨Z1230,Z5060,Z1230,Z1230⟩,⟨Z2225,(R Z5416 u127 127),Z2225,Z2225⟩,⟨Z2910,Z5972,Z2910,Z2910⟩⟩,⟨⟨Z625,(R Z4312 u127 127),(R Z7188 u82 82),Z625⟩,⟨(R u65 Z1692 65),Z5153,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2405,(R Z5627 u109 109),Z2405,Z2405⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6292,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4670 u127 127),(R Z7563 u82 82),(R Z938 u27 27)⟩,⟨Z1837,(R (R Z5257 u100 100) u127 127),Z1837,Z1837⟩,⟨Z2626,Z5712,Z2626,Z2626⟩,⟨Z3534,Z6680,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z6696,(R u1 Z7 1)⟩,⟨(R u91 Z945 91),Z4684,Z7605,(R u91 Z945 91)⟩,⟨Z1843,Z5266,Z1843,Z1843⟩,⟨Z2634,(R Z5717 u109 109),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,Z6812,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4979 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5356 u100 100),Z2030,Z2030⟩,⟨Z2735,(R Z5806 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4122,Z6938,(R u1 Z392 1)⟩,⟨Z1235,(R Z5065 u109 109),Z1235,Z1235⟩,⟨Z2233,(R Z5528 u100 100),Z2233,Z2233⟩,⟨Z2920,Z5988,Z2920,Z2920⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4416,(R Z7203 u82 82),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1701 65),Z5159,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2415,Z5632,Z2415,Z2415⟩,⟨Z3319,Z6308,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z6729,(R u65 Z26 65)⟩,⟨(R u28 Z979 28),Z4714,Z7801,(R u28 Z979 28)⟩,⟨(R Z1919 u109 109),(R Z5285 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2660,Z5740,Z2660,Z2660⟩⟩,⟨⟨Z294,Z3827,Z6861,Z294⟩,⟨(R u7 Z1141 7),(R Z5004 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z5373,Z2076,Z2076⟩,⟨(R u126 Z2806 126),(R (R Z5827 u109 109) u127 127),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z459,Z4171,Z7048,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),Z5083,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2249 12),Z5577,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z2953 121),Z6052,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4506 u100 100),(R Z7293 u82 82),(R (R Z704 u94 94) u110 110)⟩,⟨Z1756,Z5179,Z1756,Z1756⟩,⟨Z2472,(R Z5652 u127 127),Z2472,Z2472⟩,⟨Z3372,(R Z6400 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z6750 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u92 92),Z4916,Z7849,(R (R Z1017 u82 82) u92 92)⟩,⟨Z1957,Z5303,Z1957,Z1957⟩,⟨Z2676,Z5768,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z318 71),Z3866,Z6884,(R u71 Z318 71)⟩,⟨Z1197,Z5027,Z1197,Z1197⟩,⟨Z2136,(R Z5389 u127 127),Z2136,Z2136⟩,⟨Z2837,Z5844,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z535 91),Z4244,Z7075,(R u91 Z535 91)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5120,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2274,(R Z5595 u100 100),Z2274,Z2274⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨Z798,(R Z4586 u127 127),(R Z7410 u82 82),Z798⟩,⟨Z1791,Z5198,Z1791,Z1791⟩,⟨(R u121 Z2538 121),(R Z5674 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3430,Z6484,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,Z6788,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,Z4941,Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z5340 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2694,(R Z5787 u127 127),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z340 7),Z4068,Z6905,(R u7 Z340 7)⟩,⟨Z1219,Z5047,Z1219,Z1219⟩,⟨Z2207,Z5405,Z2207,Z2207⟩,⟨(R Z2877 u127 127),Z5864,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u12 Z564 12),Z4286,Z7147,(R u12 Z564 12)⟩,⟨(R (R u95 (R Z1603 u79 79) 95) u127 127),Z5138,(R (R u95 (R Z1603 u79 79) 95) u127 127),(R (R u95 (R Z1603 u79 79) 95) u127 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5615,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R Z3118 u128 128),Z6236,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4642 u109 109),(R Z7517 u82 82),(R u65 Z856 65)⟩,⟨Z1826,(R Z5239 u109 109),Z1826,Z1826⟩,⟨Z2598,(R Z5700 u100 100),Z2598,Z2598⟩,⟨Z3503,Z6632,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z6712,(R u1 Z14 1)⟩,⟨(R u91 Z958 91),Z4693,Z7627,(R u91 Z958 91)⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨Z2642,(R Z5728 u109 109),Z2642,Z2642⟩⟩,⟨⟨Z247,Z3799,Z6818,Z247⟩,⟨Z1105,Z4984,Z1105,Z1105⟩,⟨Z2044,(R Z5360 u100 100),Z2044,Z2044⟩,⟨(R (R Z2744 u54 54) u61 61),Z5814,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4128,(R Z6951 u82 82),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5069,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,Z5537,Z2237,Z2237⟩,⟨(R Z2928 u128 128),Z6012,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z657,(R Z4474 u100 100),Z7245,Z657⟩,⟨Z1712,(R Z5167 u109 109),Z1712,Z1712⟩,⟨Z2432,Z5636,Z2432,Z2432⟩,⟨Z3324,Z6336,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z6734 u82 82),(R u65 Z30 65)⟩,⟨Z983,Z4724,Z7823,Z983⟩,⟨(R Z1923 u109 109),(R Z5289 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2664,Z5754,Z2664,Z2664⟩⟩,⟨⟨Z298,Z3832,Z6866,Z298⟩,⟨(R u71 Z1161 71),Z5008,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z5377,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2813 126),(R (R Z5831 u109 109) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,Z4179,Z7055,Z483⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5087 u127 127),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2253,Z5581,Z2253,Z2253⟩,⟨(R u121 Z2957 121),Z6080,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4516,Z7300,(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z5183,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2489,(R Z5657 u100 100),Z2489,Z2489⟩,⟨Z3382,Z6424,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z6759,(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),(R Z4920 u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1969,Z5307,Z1969,Z1969⟩,⟨Z2680,Z5772,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),Z3881,Z6888,(R u71 Z325 71)⟩,⟨Z1203,(R Z5032 u109 109),Z1203,Z1203⟩,⟨Z2166,(R Z5393 u109 109),Z2166,Z2166⟩,⟨Z2852,(R Z5849 u127 127),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z550 12),(R Z4250 u127 127),Z7081,(R u12 Z550 12)⟩,⟨Z1464,Z5124,Z1464,Z1464⟩,⟨(R Z2291 u76 76),Z5599,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u57 Z3029 57),Z6168,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4603,Z7469,(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1813 u100 100),Z5202,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2547 121),(R (R Z5683 u100 100) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3449,Z6512,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z164,Z3752,(R Z6793 u82 82),Z164⟩,⟨Z1060,Z4945,Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z5344 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2701,(R Z5791 u109 109),Z2701,Z2701⟩⟩,⟨⟨(R u7 Z344 7),Z4082,Z6912,(R u7 Z344 7)⟩,⟨Z1223,Z5051,Z1223,Z1223⟩,⟨Z2216,Z5409,Z2216,Z2216⟩,⟨Z2888,Z5869,Z2888,Z2888⟩⟩,⟨⟨Z602,Z4295,Z7156,Z602⟩,⟨(R u95 Z1640 95),Z5145,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5620,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6252,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z877,Z4654,(R Z7544 u82 82),Z877⟩,⟨Z1830,Z5245,Z1830,Z1830⟩,⟨(R Z2611 u82 82),(R (R Z5704 u100 100) u127 127),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3519,Z6648,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6716,(R u1 Z18 1)⟩,⟨Z971,Z4700,Z7687,Z971⟩,⟨Z1894,Z5275,Z1894,Z1894⟩,⟨Z2646,Z5732,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3805,Z6828,Z270⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4992 u100 100),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2054,Z5364,Z2054,Z2054⟩,⟨Z2764,(R Z5818 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z427 65),(R Z4144 u100 100),Z6991,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5075,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2241,Z5544,Z2241,Z2241⟩,⟨(R u57 Z2941 57),Z6024,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,(R Z4486 u100 100),Z7269,Z679⟩,⟨Z1726,(R (R Z5171 u109 109) u127 127),Z1726,Z1726⟩,⟨(R (R Z2452 u79 79) u127 127),Z5643,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3333,(R Z6352 u82 82),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z6742,(R u65 Z34 65)⟩,⟨(R u28 Z987 28),Z4904,Z7828,(R u28 Z987 28)⟩,⟨Z1928,Z5293,Z1928,Z1928⟩,⟨Z2668,(R Z5760 u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),Z3840,Z6874,(R u7 Z308 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5013 u109 109),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2089 57),(R Z5381 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2821,(R Z5835 u109 109),Z2821,Z2821⟩⟩,⟨⟨(R Z487 u76 76),(R Z4188 u127 127),Z7062,(R Z487 u76 76)⟩,⟨(R u28 Z1405 28),Z5110,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2257 12),(R Z5587 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u121 Z2961 121),Z6104,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z762,Z4535,Z7374,Z762⟩,⟨(R Z1764 u100 100),Z5187,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5664 u100 100) u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3388,Z6440,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3712,Z6766,(R Z87 u82 82)⟩,⟨Z1032,(R Z4929 u109 109),Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R Z5311 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2684,Z5779,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z332 71),Z3885,Z6894,(R u71 Z332 71)⟩,⟨Z1207,Z5036,Z1207,Z1207⟩,⟨(R Z2185 u110 110),Z5397,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2858,Z5853,Z2858,Z2858⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4266 u100 100),(R Z7087 u82 82),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5128 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),Z5606,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3047 121),Z6188,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z811,(R Z4624 u109 109),(R Z7496 u82 82),Z811⟩,⟨Z1817,(R Z5207 u127 127),Z1817,Z1817⟩,⟨Z2556,(R Z5687 u100 100),Z2556,Z2556⟩,⟨Z3475,Z6528,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3763,(R Z6799 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1073,Z4949,Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z5348,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2710,(R (R Z5795 u109 109) u127 127),Z2710,Z2710⟩⟩,⟨⟨(R u71 Z364 71),Z4103,Z6920,(R u71 Z364 71)⟩,⟨Z1227,(R Z5056 u127 127),Z1227,Z1227⟩,⟨Z2222,Z5413,Z2222,Z2222⟩,⟨(R (R Z2902 u54 54) u64 64),Z5960,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z615,Z4306,Z7167,Z615⟩,⟨(R u1 Z1666 1),Z5150,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z5624 u127 127),Z2401,Z2401⟩,⟨(R u126 Z3204 126),Z6276,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z885,Z4662,(R Z7553 u82 82),Z885⟩,⟨Z1834,(R Z5252 u100 100),Z1834,Z1834⟩,⟨Z2620,(R Z5709 u109 109),Z2620,Z2620⟩,⟨Z3528,Z6664,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z6723,(R u65 Z22 65)⟩,⟨(R u28 Z975 28),(R Z4707 u127 127),Z7729,(R u28 Z975 28)⟩,⟨Z1900,Z5280,Z1900,Z1900⟩,⟨Z2655,Z5736,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3823,Z6857,Z290⟩,⟨Z1129,(R Z4998 u100 100),Z1129,Z1129⟩,⟨Z2064,Z5369,Z2064,Z2064⟩,⟨Z2770,(R (R Z5822 u109 109) u127 127),Z2770,Z2770⟩⟩,⟨⟨Z440,(R Z4160 u109 109),Z7038,Z440⟩,⟨(R u28 Z1290 28),Z5079,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,(R Z5564 u109 109),Z2245,Z2245⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6036,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4494 u100 100),Z7278,(R Z699 u94 94)⟩,⟨Z1743,Z5175,Z1743,Z1743⟩,⟨(R u46 Z2458 46),Z5647,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3352,(R Z6376 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z6746,(R u1 Z39 1)⟩,⟨Z1002,Z4911,Z7843,Z1002⟩,⟨(R Z1947 u54 54),Z5299,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2672,(R Z5764 u109 109),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z314 7),Z3859,Z6878,(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5018,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2119 121),Z5385,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2830,Z5840,Z2830,Z2830⟩⟩,⟨⟨(R Z492 u76 76),Z4232,(R Z7068 u82 82),(R Z492 u76 76)⟩,⟨(R u28 Z1409 28),Z5116,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2261 12),(R Z5591 u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6116 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z771 12),Z4568,(R Z7403 u82 82),(R u12 Z771 12)⟩,⟨Z1787,(R Z5191 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2509 57),(R Z5670 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3424,Z6464,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,Z6776,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z4933,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z5333,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2689,Z5783,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z336 7),Z4052,Z6898,(R u7 Z336 7)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨Z2194,Z5401,Z2194,Z2194⟩,⟨(R Z2873 u127 127),(R Z5859 u127 127),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4276,Z7107,(R u28 (R u12 Z558 12) 28)⟩,⟨(R Z1498 u94 94),(R Z5133 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2321 u61 61),Z5611,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6216,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4636 u109 109),(R Z7508 u82 82),(R u65 Z849 65)⟩,⟨Z1822,(R Z5234 u127 127),Z1822,Z1822⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5695 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3495,Z6620,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z6806,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4971 u109 109),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z5352 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2716 u100 100),Z5800,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u71 Z368 71),Z4114,Z6928,(R u71 Z368 71)⟩,⟨Z1231,(R Z5061 u100 100),Z1231,Z1231⟩,⟨Z2226,(R Z5417 u127 127),Z2226,Z2226⟩,⟨Z2911,(R Z5974 u82 82),Z2911,Z2911⟩⟩,⟨⟨Z631,(R Z4392 u109 109),Z7194,Z631⟩,⟨(R u65 Z1694 65),Z5155,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,(R Z5628 u109 109),Z2407,Z2407⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6294 u82 82),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z940,(R Z4672 u127 127),(R Z7564 u82 82),Z940⟩,⟨Z1838,Z5258,Z1838,Z1838⟩,⟨Z2629,Z5713,Z2629,Z2629⟩,⟨Z3545,Z6684,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40446 ok40446)
