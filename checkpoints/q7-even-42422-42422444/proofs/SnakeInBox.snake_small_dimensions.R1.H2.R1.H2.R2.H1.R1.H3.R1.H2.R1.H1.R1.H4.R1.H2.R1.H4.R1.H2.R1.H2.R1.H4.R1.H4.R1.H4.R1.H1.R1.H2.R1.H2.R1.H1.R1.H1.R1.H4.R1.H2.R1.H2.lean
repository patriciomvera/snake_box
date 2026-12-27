import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30583 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 963870383869182006) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 1585320401457250336)) (node (node (lf 614411) (lf 10200743943) (lf 614411) (lf 614411)) (node (lf 8412490009117514285188) (lf 1144030862041350228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1035945575395639430) (lf 16040878251)) (node (node (lf 7674638256168252833928) (lf 7822338305145354944536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 7305649318299359805448) (lf 26941055131661) (lf 26941055131661)) (lf 6510223437) (lf 111830139851395718072385586)) (node (node (lf 2214797333) (lf 8486529186987256873000) (lf 2214797333) (lf 2214797333)) (node (lf 12282388627) (lf 7305703369191469744150) (lf 12282388627) (lf 12282388627)) (lf 14430150809) (lf 3244303))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884619280) (lf 1080966173204283450) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1144019321196232862) (lf 1859779)) (node (node (lf 7527046280383705464964) (lf 12080734260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875364007) (lf 1008926171352268890) (lf 127005875364007) (lf 127005875364007)) (lf 12175256455500754599946) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 810733702887145500) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 6493920523659648335884) (lf 3288719399) (lf 3288719399)) (lf 1080987069898670224) (lf 8121147447)) (node (node (lf 50031738724379) (lf 11543707692) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 8781532972581023940640) (lf 3691307031) (lf 3691307031)) (lf 122610245066955) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 14161633475) (lf 61029808136231)) (node (node (lf 1302673) (lf 16107233392) (lf 1302673) (lf 1302673)) (node (lf 2751782921) (lf 1144039658134372452) (lf 2751782921) (lf 2751782921)) (lf 12249124496039062568972) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 1035913684256079900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 7231844329804901122060) (lf 12819226791) (lf 12819226791)) (lf 8043744303020015894674) (lf 1007707)) (node (node (lf 8043618172539944263818) (lf 837768494790950964) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3691421721) (lf 8781587024572645507120) (lf 3691421721) (lf 3691421721)) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 29140078338053) (lf 963882478497087564) (lf 29140078338053) (lf 29140078338053)) (lf 954875284410613892) (lf 843877)) (node (node (lf 2214731785) (lf 756688308335345688) (lf 2214731785) (lf 2214731785)) (node (lf 96768366002340) (lf 936859781019861066) (lf 96768366002340) (lf 96768366002340)) (lf 7449731147) (lf 13577312605488510795824)) (node (node (lf 100615985504407) (lf 119858042454056) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 7010456383720266088468) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430134471) (lf 1148553160883421374)) (node (node (lf 720662262378037388) (lf 1035926878395613236) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819325099) (lf 140202699612375) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 1080963974181027894) (lf 14966579351) (lf 14966579351)) (lf 11732696719070564040734) (lf 123710025113761)) (node (node (lf 1663115) (lf 981868290979348504) (lf 1663115) (lf 1663115)) (node (lf 1368103) (lf 9371927891819419615318) (lf 1368103) (lf 1368103)) (lf 581701) (lf 15973761194)) (node (node (lf 10134659219) (lf 8486484142194890063896) (lf 10134659219) (lf 10134659219)) (node (lf 11068532857727317475340) (lf 7674701293364533772296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6510223377) (lf 1859795)) (node (node (lf 10268893333) (lf 1035920281325846568) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 6125039693076896153626) (lf 1482805) (lf 1482805)) (lf 123159665344664) (lf 3227925))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 126457528238156) (lf 88521223381137) (lf 88521223381137)) (lf 4765294659) (lf 6778560549)) (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 9371981937213971415130) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13758980291) (lf 13503521126143398363182)) (node (node (lf 86321931657363) (lf 119857237147676) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 7453151215494289850380) (lf 4228243499) (lf 4228243499)) (lf 5704933443) (lf 7986798679)) (node (node (lf 85232590957989897410068490) (lf 954857687056285740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 7305703376888051138596) (lf 100617327796375) (lf 100617327796375)) (lf 122060489244826) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 15033368672) (lf 12013838499) (lf 12013838499)) (lf 5704884293) (lf 135805726941383)) (node (node (lf 1433739) (lf 983051) (lf 1433739) (lf 1433739)) (node (lf 2751766537) (lf 666609718516678668) (lf 2751766537) (lf 2751766537)) (lf 114912724033677) (lf 17114718415)) (node (node (lf 7822230220957885309060) (lf 774711502937882664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 7010555458514021908492) (lf 62125695672361) (lf 62125695672361)) (lf 12544308434414017740820) (lf 2089087)) (node (node (lf 18143888236565) (lf 119858847760436) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623129) (lf 7674737351848366751806) (lf 8120623129) (lf 8120623129)) (lf 105785658228184424664121374) (lf 3178801))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 8855464088253328293964) (lf 125905424130211) (lf 125905424130211)) (lf 1630279) (lf 8121016361)) (node (node (lf 5436088337) (lf 8412535036313332006936) (lf 5436088337) (lf 5436088337)) (node (lf 96768365985928) (lf 5903588682303826657288) (lf 96768365985928) (lf 96768365985928)) (lf 14027448523) (lf 132507124760752)) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026295952) (lf 6125039689778361270292) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14967038103) (lf 3318163)) (node (node (lf 4228128799) (lf 112162400469046) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 140202699579599) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 18144022470681) (lf 125356808634426) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866551) (lf 6913040483)) (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952419553286) (lf 1026938370838528086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 581641) (lf 7584194661)) (node (node (lf 10403111059) (lf 1035911485232824344) (lf 10403111059) (lf 10403111059)) (node (lf 95119232770189) (lf 8191246156226359771144) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353741) (lf 991349)) (node (node (lf 88520954912905) (lf 810742498980167724) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170917) (lf 7305631313796454940698) (lf 12148170917) (lf 12148170917)) (lf 15034122392) (lf 3277079))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 725166411895472272) (lf 125358553464916) (lf 725166411895472272) (lf 725166411895472272)) (lf 6644359235) (lf 15369781412)) (node (node (lf 385035) (lf 1144016569262653498) (lf 385035) (lf 385035)) (node (lf 2751782949) (lf 1026943868396666976) (lf 2751782949) (lf 2751782949)) (lf 14698504387) (lf 16175194343)) (node (node (lf 117110136283283) (lf 131951865233436) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 6125012663782550487052) (lf 7449600047) (lf 7449600047)) (lf 14698586323) (lf 17114783959)) (node (node (lf 120407060603027) (lf 8855464070661142249516) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 7231979452087373643814) (lf 135801968320663) (lf 135801968320663)) (lf 1826911) (lf 3293473))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (lf 117111747289283) (lf 1108016365720846534)) (node (node (lf 1695879) (lf 1144031961552699403) (lf 1695879) (lf 1695879)) (node (lf 401449) (lf 891789699885613068) (lf 401449) (lf 401449)) (lf 114362968211596) (lf 9372026984762097385646)) (node (node (lf 84022336846697872777953286) (lf 8855247895680004816936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914660876304) (lf 7674701295563557027852) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14295802005) (lf 14093884496544902398014)) (node (node (lf 1279039888305635348) (lf 131953475846196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120508441) (lf 8781541999571487998020) (lf 8120508441) (lf 8120508441)) (lf 140202833862875) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 1144026463994839116) (lf 125905692598437) (lf 125905692598437)) (lf 56630687883331) (lf 991333)) (node (node (lf 11879456909) (lf 117657945423896) (lf 11879456909) (lf 11879456909)) (node (lf 10994520702000933650442) (lf 6272559592575707807752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 13893198023) (lf 1007735)) (node (node (lf 7896026205551489900678) (lf 8412634124301227360296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 7305631310497920057364) (lf 3959857203) (lf 3959857203)) (lf 122609976631495) (lf 3227913)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (lf 1532077) (lf 9371954918371161194654) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 139650460008506) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833759) (lf 15369789603)) (node (node (lf 112711552868493) (lf 1080956277062172683) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059377319) (lf 9372026971011221946454) (lf 100617059377319) (lf 100617059377319)) (lf 663561) (lf 7315693613)) (node (node (lf 14161240211) (lf 8486258964412544385052) (lf 14161240211) (lf 14161240211)) (node (lf 11611185293) (lf 5903624713299868942348) (lf 11611185293) (lf 11611185293)) (lf 1080987069898670284) (lf 2023543)) (node (node (lf 720660063086346376) (lf 112161729380396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517749035156) (lf 7231979448788838760480) (lf 99517749035156) (lf 99517749035156)) (lf 12765696389844703002650) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 139652204838996) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 15235326147) (lf 7449927751)) (node (node (lf 647215) (lf 15301959780) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 1144037459111116896) (lf 26940786663433) (lf 26940786663433)) (lf 44535388921869) (lf 140203907735783)) (node (node (lf 117110136316053) (lf 963856090218020892) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 7305604284502109274124) (lf 16040468655) (lf 16040468655)) (lf 14430134467) (lf 16577650871)) (node (node (lf 120409073901723) (lf 1144008871808794668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107986125593821334) (lf 7231979454286396899370) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690034719) (lf 3227943))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 16107110512) (lf 1351717) (lf 1351717)) (lf 117111747289221) (lf 1108016365720617126)) (node (node (lf 7600842271574581133446) (lf 6862945483724127797272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 92919941079177) (lf 936836691275677728) (lf 92919941079177) (lf 92919941079177)) (lf 6376005711) (lf 7584210993)) (node (node (lf 84023517546408279781031942) (lf 837761897721184296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318390276241) (lf 7010438369321756573716) (lf 97318390276241) (lf 97318390276241)) (lf 12618104422856248672326) (lf 140204243271902)) (node (node (lf 88521223397525) (lf 954862085102796852) (lf 88521223397525) (lf 88521223397525)) (lf 34638576050203) (lf 123710025162911) (lf 3522869))) (node (node (node (lf 756688309946753158) (lf 756688309610414104) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 125905692565637) (lf 8855464092651374805076) (lf 125905692565637) (lf 125905692565637)) (lf 127008023044291) (lf 8121098281)) (node (node (lf 14026940553) (lf 126454038577176) (lf 14026940553) (lf 14026940553)) (node (lf 12550758563) (lf 5903651732698609958920) (lf 12550758563) (lf 12550758563)) (lf 16040714439) (lf 1007667)) (node (node (lf 1677910037) (lf 954855488033030184) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 7674701299961603538964) (lf 12148170915) (lf 12148170915)) (lf 135804653068439) (lf 3195149)) (node (node (lf 10805829787) (lf 12214796342) (lf 10805829787) (lf 10805829787)) (lf 1417373) (lf 1843297) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 981884782378696758) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 193520556703776)) (node (node (lf 1155211) (lf 10201653272) (lf 1155211) (lf 1155211)) (node (lf 8412526037914533249156) (lf 8412697199984778100822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1035945575865442438) (lf 16040681643)) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 6494001586253917896712) (lf 24741897609229) (lf 24741897609229)) (lf 7583965261) (lf 2023651)) (node (node (lf 1677893641) (lf 8855464068462118993960) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 7674638250666331865110) (lf 12550824099) (lf 12550824099)) (lf 15101255833) (lf 3260687))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 1144016568390189114) (lf 88521357631641) (lf 88521357631641)) (lf 1144019320927797406) (lf 1859747)) (node (node (lf 7527046286980976582794) (lf 12214919222) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6715398561535624495238) (lf 8855464095949909688410) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 7010429357724455305228) (lf 4228259887) (lf 4228259887)) (lf 1080987069898653840) (lf 8523800679)) (node (node (lf 50031738740763) (lf 8412634126500250615852) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 7305658340891777351716) (lf 34638307581975) (lf 34638307581975)) (lf 122610245066907) (lf 3473693))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 14630715482) (lf 2886000675) (lf 2886000675)) (lf 15235375299) (lf 131407143526599)) (node (node (lf 1433745) (lf 16107266160) (lf 1433745) (lf 1433745)) (node (lf 3288670245) (lf 1080990362460094566) (lf 3288670245) (lf 3288670245)) (lf 12249124497688531337228) (lf 17114718439)) (node (node (lf 7822230220957885309074) (lf 1080949680529866780) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 7305631306099873546252) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 1007675)) (node (node (lf 8043618171440365453450) (lf 112162266251316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120623157) (lf 7305793463174249873470) (lf 8120623157) (lf 8120623157)) (lf 69825364451407) (lf 3195179))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 981896877006602316) (lf 55528894341157) (lf 55528894341157)) (lf 1026932878448541828) (lf 8121098343)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (node (lf 792726454291169416) (lf 999913474338046032) (lf 792726454291169416) (lf 792726454291169416)) (lf 6375989319) (lf 132507191877809)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 7231817312605183361044) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14430134423) (lf 3187075)) (node (node (lf 1302559) (lf 1144013269855305780) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 122610245099679) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 1144014369366933558) (lf 14966841503) (lf 14966841503)) (lf 96114251522628260181950494) (lf 15101206689)) (node (node (lf 42333143965709) (lf 1008889888743620632) (lf 42333143965709) (lf 42333143965709)) (node (lf 88858040197222780681601030) (lf 8412724221582542372950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294601) (lf 15973564586)) (node (node (lf 10403094675) (lf 8855446045267516456984) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 7305793433487435923464) (lf 97318390292645) (lf 97318390292645)) (lf 123709085573325) (lf 1859763)) (node (node (lf 88520954929289) (lf 9371981909726180720680) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187621) (lf 6272613645666841002010) (lf 3557187621) (lf 3557187621)) (lf 123159665344664) (lf 3162391))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 131955086458956) (lf 123705863938201) (lf 123705863938201)) (lf 5033730115) (lf 107598678076771388835266596)) (node (node (lf 385041) (lf 12483387450) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 1080983765390327898) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14698520779) (lf 13503584177088541343790)) (node (node (lf 99516071190675) (lf 123155772080156) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 7674512144379207122956) (lf 7449468971) (lf 7449468971)) (lf 5704933395) (lf 7986798647)) (node (node (lf 87421711769747) (lf 963864886311043116) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 7231979450987862016036) (lf 105015642742935) (lf 105015642742935)) (lf 122060489179290) (lf 3211553))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (lf 6778626117) (lf 135805726941351)) (node (node (lf 1695883) (lf 1138808) (lf 1695883) (lf 1695883)) (node (lf 335909) (lf 666609718919331852) (lf 335909) (lf 335909)) (lf 114362968260804) (lf 17114718383)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 7305703363693911605260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1531287650685190164) (lf 69826438225983)) (node (node (lf 18143888236557) (lf 123157382692916) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557105689) (lf 8191246185913173721150) (lf 3557105689) (lf 3557105689)) (lf 105785658223678075989245982) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905692565667) (lf 1026932873280389196) (lf 125905692565667) (lf 125905692565667)) (lf 5839118407) (lf 843817)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 5534689829625983565832) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 132507124760752)) (node (node (lf 6715326495144419672198) (lf 11275272232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961228892078224) (lf 6272613642368306118676) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16577650887) (lf 3482023)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 140202699579551) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 126456320278586) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866543) (lf 15504023779)) (node (node (lf 81000834017446539126980612) (lf 11275395112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 9371972927815693402198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 663621) (lf 7584194637)) (node (node (lf 12013723795) (lf 1080947481506611224) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 8191291192222633558024) (lf 11879686309) (lf 11879686309)) (lf 123709085556881) (lf 958565)) (node (node (lf 10805780629) (lf 100067101294636) (lf 10805780629) (lf 10805780629)) (node (lf 12148170901) (lf 7231979445490303877146) (lf 12148170901) (lf 12148170901)) (lf 1794139) (lf 3293463))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 126458065109076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13356277955) (lf 125909249589412)) (node (node (lf 647179) (lf 14630871130) (lf 647179) (lf 647179)) (node (lf 22542605918217) (lf 9371972933313251541088) (lf 22542605918217) (lf 22542605918217)) (lf 8043708269824413548682) (lf 17114734831)) (node (node (lf 117108525703317) (lf 10469965852) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 6272586616372495335436) (lf 11879702699) (lf 11879702699)) (lf 14295916739) (lf 17114783927)) (node (node (lf 120409073885339) (lf 1026915281094344748) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 7305766428382346068006) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332690034775) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 131956831289446) (lf 12013887651) (lf 12013887651)) (lf 125907840311491) (lf 1108016365720846502)) (node (node (lf 1433759) (lf 1144034160575987719) (lf 1433759) (lf 1433759)) (node (lf 3288670217) (lf 936825696562053132) (lf 3288670217) (lf 3288670217)) (lf 1695823) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 810740299956912168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 8191210129628363997196) (lf 97318524526761) (lf 97318524526761)) (lf 117112082825364) (lf 140204310388959)) (node (node (lf 1279039888305635340) (lf 12080578612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1405152774043533336) (lf 8781587035567761784900) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517145063557) (lf 963886876543598676) (lf 99517145063557) (lf 99517145063557)) (lf 56630687948871) (lf 8120999977)) (node (node (lf 14026940557) (lf 119856968712216) (lf 14026940557) (lf 14026940557)) (node (lf 11745468587) (lf 5903633718300100444168) (lf 11745468587) (lf 11745468587)) (lf 14966972619) (lf 974947)) (node (node (lf 7896026205551422750854) (lf 8486421100596199784488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 7674566191972782178324) (lf 3959873587) (lf 3959873587)) (lf 118211661586583) (lf 3260681)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (lf 1532061) (lf 9371954918371161129118) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 10625473221738958618640) (lf 954865383637680186) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 860289795624386718) (lf 1892579)) (node (node (lf 112710479093893) (lf 1026915282369413164) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 1144031961552978006) (lf 127005338443943) (lf 127005338443943)) (lf 1663051) (lf 7315497005)) (node (node (lf 7748434236364146507923) (lf 756690507358601244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 6051198665889813790732) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008921229322190992) (lf 8523817079)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7305766425083811184672) (lf 1499191) (lf 1499191)) (lf 12765696389844702937114) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837687255184) (lf 126458199326806) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 13624729795) (lf 7449927719)) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670247) (lf 8855473108646722584676) (lf 3288670247) (lf 3288670247)) (lf 59928551710733) (lf 132507192058063)) (node (node (lf 117108525670533) (lf 8486484144393913319452) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 6125039685380314759180) (lf 11745452199) (lf 11745452199)) (lf 14430134419) (lf 1144050110474928310)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220062870) (lf 7231979457584931782704) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690001999) (lf 3260711))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 29139809902627) (lf 17046683768) (lf 29139809902627) (lf 29139809902627)) (lf 125907840311429) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (node (lf 97318121824393) (lf 936853183950094398) (lf 97318121824393) (lf 97318121824393)) (lf 7449747535) (lf 62129856716849)) (node (node (lf 87421443301523) (lf 112161460944936) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 7674521155976508391444) (lf 132503030833321) (lf 132503030833321)) (lf 12618104422856248672278) (lf 140204243271870)) (node (node (lf 10805813403) (lf 963869284357554228) (lf 10805813403) (lf 10805813403)) (lf 11585104751532957909034) (lf 140202833862863) (lf 3227961))) (node (node (node (lf 106507) (lf 810731504870522904) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 1026937271326900308) (lf 125906229436549) (lf 125906229436549)) (lf 127008023109831) (lf 925737)) (node (node (lf 11879587985) (lf 131951596797976) (lf 11879587985) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 7010483398720960593928) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040845519) (lf 811091)) (node (node (lf 18143619768329) (lf 963862687287787560) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 8191210134026410508308) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 3244301)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 102266662387868) (lf 53332689952801) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 1026920778652483638) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 15101321425)) (node (node (lf 1269899) (lf 10200743947) (lf 1269899) (lf 1269899)) (node (lf 8412526040113556504708) (lf 8855419057754612645974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8486466157489704943750) (lf 15235375275)) (node (node (lf 1543675923) (lf 8855355973274968883224) (lf 1543675923) (lf 1543675923)) (node (lf 59926403964965) (lf 7231979435594699227144) (lf 59926403964965) (lf 59926403964965)) (lf 62128917192781) (lf 2023635)) (node (node (lf 2214797321) (lf 1026913082071089192) (lf 2214797321) (lf 2214797321)) (node (lf 12550824083) (lf 7231979443291280621590) (lf 12550824083) (lf 12550824083)) (lf 15101239449) (lf 3293455))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 116561923440716) (lf 123705863954589) (lf 123705863954589)) (lf 9371806279240076607646) (lf 1876069)) (node (node (lf 7527046286980775231620) (lf 12214255627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8486285992611741450374) (lf 1026940569861783642) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13893214411) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 7231790286609372577804) (lf 7449485359) (lf 7449485359)) (lf 5839167571) (lf 8523800663)) (node (node (lf 85231410240267290920763402) (lf 8855355984270085161004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 7305676355290286866468) (lf 105015642841255) (lf 105015642841255)) (lf 122610245001371) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (lf 8338874188302428700867) (lf 131407143526567)) (node (node (lf 1695889) (lf 983047) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 1144040757646000230) (lf 26940786647049) (lf 26940786647049)) (lf 114912724082885) (lf 16040911055)) (node (node (lf 7822230218758660702340) (lf 1144000075715772444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 7010501415318493364236) (lf 16040583343) (lf 16040583343)) (lf 1531287650685304900) (lf 1007725)) (node (node (lf 8043618172539877081226) (lf 116560312827956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3691323417) (lf 7674728344649111994430) (lf 3691323417) (lf 3691323417)) (lf 69825364451359) (lf 3244331))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1008918474770874444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1026937276495052932) (lf 925799)) (node (node (lf 5435957257) (lf 810731503863889944) (lf 5435957257) (lf 5435957257)) (node (lf 92919873962120) (lf 5460866824533992112136) (lf 92919873962120) (lf 92919873962120)) (lf 7449731143) (lf 16175186128)) (node (node (lf 100615985488019) (lf 125355600674856) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855234388183685070992) (lf 7305604288900155785236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14967038151) (lf 3195139)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 12550824107) (lf 140202699612367) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 123709957996704)) (node (node (lf 42334217805837) (lf 1035911486507892760) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811084653856798556166) (lf 8855446079352376918102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 663623) (lf 15168258218)) (node (node (lf 12013707411) (lf 8855464059666025971736) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 7674728314962298044424) (lf 11879686315) (lf 11879686315)) (lf 132505178595533) (lf 1728691)) (node (node (lf 10805780631) (lf 1080956277599633448) (lf 10805780631) (lf 10805780631)) (node (lf 3557187605) (lf 7010483408616565243930) (lf 3557187605) (lf 3557187605)) (lf 14363033752) (lf 3211543))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 13691191372) (lf 123705863938193) (lf 123705863938193)) (lf 5033746499) (lf 125909316706469)) (node (node (lf 647185) (lf 981886982677020730) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 9372026973210245202010) (lf 1384489) (lf 1384489)) (lf 13893198019) (lf 110621361578709332299202606)) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 8191020978444014092300) (lf 4228243495) (lf 4228243495)) (lf 6107619411) (lf 7986667575)) (node (node (lf 120407194837147) (lf 981879284820557868) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 7674701308757696561188) (lf 135802505322663) (lf 135802505322663)) (lf 120410617757850) (lf 3244321))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 131956697071716) (lf 11476983971) (lf 11476983971)) (lf 6778691653) (lf 131407143297191)) (node (node (lf 1302663) (lf 17046790270) (lf 1302663) (lf 1302663)) (node (lf 2751766537) (lf 720652914045222924) (lf 2751766537) (lf 2751766537)) (lf 114362968260748) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 8412526037910170271784) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494582086001678942224) (lf 7674638245168773726220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14295916741) (lf 14093884496544902529118)) (node (node (lf 15944730714125) (lf 125356405981236) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606761) (lf 8191291221909447508030) (lf 8120606761) (lf 8120606761)) (lf 123710025195735) (lf 3244337))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229436579) (lf 1035940072535146572) (lf 125906229436579) (lf 125906229436579)) (lf 6912860231) (lf 8121098341)) (node (node (lf 9731940489) (lf 112160387203096) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 5682263782215928414216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14966989007) (lf 16174940336)) (node (node (lf 7895918115861830975622) (lf 139649252048936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 7010483405318030360596) (lf 1466419) (lf 1466419)) (lf 14430036119) (lf 3383707)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 9371954918371161194702) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 18143888220177) (lf 131953878499386) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866527) (lf 1876195)) (node (node (lf 112709673787525) (lf 11274616843) (lf 112709673787525) (lf 112709673787525)) (node (lf 100616656707747) (lf 1035945570093285462) (lf 100616656707747) (lf 100616656707747)) (lf 5436383241) (lf 7584194605)) (node (node (lf 14161207443) (lf 6862945485923151052828) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 5534689831825006821388) (lf 97318390243469) (lf 97318390243469)) (lf 132505178579089) (lf 958549)) (node (node (lf 10268876937) (lf 819749698234925100) (lf 10268876937) (lf 10268876937)) (node (lf 99517816152213) (lf 7305703374689027883040) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505688) (lf 131955623329876) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 13624713411) (lf 15369535652)) (node (node (lf 385055) (lf 15033171975) (lf 385055) (lf 385055)) (node (lf 2751782949) (lf 1080987063925211232) (lf 2751782949) (lf 2751782949)) (lf 1679437) (lf 16175194319)) (node (node (lf 99516071190661) (lf 139648446742556) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 7010456379322219577356) (lf 11879702695) (lf 11879702695)) (lf 14295916691) (lf 16577781975)) (node (node (lf 102815008776339) (lf 1035922480349102124) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974220161190) (lf 7305793449980110340134) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690034767) (lf 3162407))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 15436021862) (lf 15235113123) (lf 15235113123)) (lf 125908377182403) (lf 1071983720075411622)) (node (node (lf 1695903) (lf 85772107743256) (lf 1695903) (lf 1695903)) (node (lf 335881) (lf 936831193717538838) (lf 335881) (lf 335881)) (lf 5436465227) (lf 7584211053)) (node (node (lf 84023517546404981246148614) (lf 100066832859176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849709) (lf 5903633724897170210836) (lf 132503030849709) (lf 132503030849709)) (lf 1761367) (lf 140204310388927)) (node (node (lf 1279038238836817932) (lf 139650057355316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1405189058061467672) (lf 8781650085962545086532) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 123710025162959) (lf 3424565))) (node (node (node (lf 756683911430455428) (lf 3506559) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229469349) (lf 981901275053113428) (lf 125906229469349) (lf 125906229469349)) (lf 98531217821735768159698950) (lf 827433)) (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (node (lf 12550774955) (lf 7010438362724686807048) (lf 12550774955) (lf 12550774955)) (lf 16040714443) (lf 974931)) (node (node (lf 1253401) (lf 918826691014000680) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 7305703368091958116372) (lf 12282405043) (lf 12282405043)) (lf 135804653068487) (lf 3293449)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 1482925) (lf 9371954918370892693662) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 9371927876426256826426) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019321196298414) (lf 15504007363)) (node (node (lf 6346382602072256233604) (lf 12080701492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127005875314855) (lf 8412724223781565628506) (lf 127005875314855) (lf 127005875314855)) (lf 12175202411205714526218) (lf 1957999)) (node (node (lf 1220629) (lf 774704905868115996) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 6124985642184786214924) (lf 1433647) (lf 1433647)) (lf 1080978823360118928) (lf 8121147495)) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309031) (lf 7674701306558673305632) (lf 4228309031) (lf 4228309031)) (lf 12765696388194831515674) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 14362280022) (lf 1335331) (lf 1335331)) (lf 14161600707) (lf 6912794663)) (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 2751782921) (lf 1035953266674679908) (lf 2751782921) (lf 2751782921)) (lf 12249124497688531386436) (lf 132507192058031)) (node (node (lf 117110136283269) (lf 1008892086491807772) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 6272613637970259607564) (lf 12819226795) (lf 12819226795)) (lf 14698569923) (lf 991351)) (node (node (lf 6862900449933387776138) (lf 819754096281436212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 7305766433879904206896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825498701911) (lf 3309863))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 8486457149184428113996) (lf 29140078338083) (lf 29140078338083)) (lf 125908377182341) (lf 7584145509)) (node (node (lf 1140957193) (lf 8412471985918548705304) (lf 1140957193) (lf 1140957193)) (node (lf 97318121808009) (lf 891820486613844036) (lf 97318121808009) (lf 97318121808009)) (lf 5302214727) (lf 7584194641)) (node (node (lf 100615582834835) (lf 116559507521576) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 6125012668180596998164) (lf 132503030833297) (lf 132503030833297)) (lf 12618104419007622332438) (lf 140204243140798)) (node (node (lf 10537361557) (lf 1026919679140855860) (lf 10537361557) (lf 10537361557)) (lf 11585104751532957909018) (lf 140202833862815) (lf 3277113))) (node (node (node (lf 221195) (lf 819738704393715736) (lf 221195) (lf 221195)) (node (lf 6641602578041397330052) (lf 1035944470581657684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 963883583311200390) (lf 991273)) (node (node (lf 14027071633) (lf 10201530392) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 8191075019440519381000) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 811059)) (node (node (lf 2214797335) (lf 8486484150990983086120) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 7010483406417541988374) (lf 12550856883) (lf 12550856883)) (lf 9076798001593970114710) (lf 3162383)) (node (node (lf 12819112095) (lf 918834387595395126) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 193520556818512) (lf 3293511))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 1035927977907241014) (lf 12819095703) (lf 12819095703)) (lf 11732412989545260630046) (lf 15101321377)) (node (node (lf 1400971) (lf 10201686040) (lf 1400971) (lf 1400971)) (node (lf 8412526040113757855876) (lf 981902374564741206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5436399685) (lf 15973761226)) (node (node (lf 1812127763) (lf 954846691940007960) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416805) (lf 7305766411889671651336) (lf 59926672416805) (lf 59926672416805)) (lf 7584096337) (lf 2023603)) (node (node (lf 84122774184073) (lf 8855473075661373751336) (lf 84122774184073) (lf 84122774184073)) (node (lf 6863008549520194945170) (lf 7305766419586253045782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15034138836) (lf 3326223))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 125358016593996) (lf 123705863954585) (lf 123705863954585)) (lf 1597507) (lf 6778806341)) (node (node (lf 139275) (lf 12214951990) (lf 139275) (lf 139275)) (node (lf 8486322021408760414342) (lf 9371972930014716657754) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 120410282221763) (lf 13503584177088541540398)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 7305577262904345001996) (lf 3154468903) (lf 3154468903)) (lf 6107603027) (lf 8523800631)) (node (node (lf 85232590831888008332066826) (lf 918828890037256236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 7010555471708161441828) (lf 105015642841239) (lf 105015642841239)) (lf 122060489244874) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (lf 1613893) (lf 127008828350631)) (node (node (lf 1302667) (lf 1106040) (lf 1302667) (lf 1302667)) (node (lf 3288670245) (lf 1144046255204139120) (lf 3288670245) (lf 3288670245)) (lf 112713566560397) (lf 16040911023)) (node (node (lf 7822230220957683957892) (lf 8486276985408123666472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 7305649320498383061004) (lf 1450033) (lf 1450033)) (lf 1531287650685304852) (lf 208915397509228)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 8191237178713918963774) (lf 8120623145) (lf 8120623145)) (lf 105784551419033653416149022) (lf 3457325))) (node (node (node (lf 2751668233) (lf 3473789) (lf 2751668233) (lf 2751668233)) (node (lf 99517145063587) (lf 8486529206778466173004) (lf 99517145063587) (lf 99517145063587)) (lf 1026937276964839556) (lf 991335)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (node (lf 96768366002312) (lf 5682227753418909384712) (lf 96768366002312) (lf 96768366002312)) (lf 7449862223) (lf 16175186096)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 7674539170375017906196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16577716439) (lf 3252619)) (node (node (lf 2214846487) (lf 837769594302578742) (lf 2214846487) (lf 2214846487)) (lf 12550758555) (lf 140202699612319) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 1859683)) (node (node (lf 80999653353768227677749252) (lf 1143997877564981272) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120682653817520134) (lf 1008923972329013334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436399625) (lf 130857051963562)) (node (node (lf 14161191059) (lf 1026904285978066968) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 7674737322161552801800) (lf 11611234469) (lf 11611234469)) (lf 132506252353743) (lf 135255098540210)) (node (node (lf 10268893321) (lf 1144006672785539112) (lf 10268893321) (lf 10268893321)) (node (lf 11363716796102272647188) (lf 7231844337501482516506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15034138776) (lf 3227927))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (lf 5570617411) (lf 15369781444)) (node (node (lf 253963) (lf 1008908580441292858) (lf 253963) (lf 253963)) (node (lf 26940786663461) (lf 1144034160576233562) (lf 26940786663461) (lf 26940786663461)) (lf 14698537163) (lf 13503584176538181550126)) (node (node (lf 117108525670547) (lf 126454307012636) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 8781316788803793485836) (lf 7449468967) (lf 7449468967)) (lf 14430150867) (lf 17114783975)) (node (node (lf 102814874558611) (lf 1008900882584829996) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 8781587017975575740452) (lf 135802505322647) (lf 135802505322647)) (lf 999919527894007962) (lf 3277089))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 15301804132) (lf 12013854883) (lf 12013854883)) (lf 55531042086981) (lf 135805189808295)) (node (node (lf 1433735) (lf 1026932874555457612) (lf 1433735) (lf 1433735)) (node (lf 3288670217) (lf 720652914447876108) (lf 3288670217) (lf 3288670217)) (lf 112713499443340) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 8486313014205142695976) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795094032) (lf 7231979437793722482700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14295916693) (lf 14093884496544902529086)) (node (node (lf 18143888187405) (lf 126455917625396) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606745) (lf 7674737355146901635140) (lf 8120606745) (lf 8120606745)) (lf 123710025195727) (lf 3260721))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517413531813) (lf 1080976068808933452) (lf 99517413531813) (lf 99517413531813)) (lf 6912925767) (lf 925797)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (node (lf 10994466657705893576714) (lf 5903624711100845686792) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 16040730831) (lf 958547)) (node (node (lf 7896026202252887867526) (lf 7822338313941447966760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 7231844334202947633172) (lf 3691421747) (lf 3691421747)) (lf 16577650839) (lf 3178761)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (lf 1532085) (lf 8265145767599913156766) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 12483231802) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833775) (lf 15369789635)) (node (node (lf 112710479126669) (lf 1080956277062172679) (lf 112710479126669) (lf 112710479126669)) (node (lf 127004935774371) (lf 1080981566367072342) (lf 127004935774371) (lf 127004935774371)) (lf 565257) (lf 7315693645)) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (node (lf 11879686285) (lf 5682263784414951669772) (lf 11879686285) (lf 11879686285)) (lf 132506252353681) (lf 958517)) (node (node (lf 10805780617) (lf 837764096744439852) (lf 10805780617) (lf 10805780617)) (node (lf 12148056213) (lf 7674638256163890004000) (lf 12148056213) (lf 12148056213)) (lf 12765696389844703002698) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505680) (lf 14228062292) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14161584323) (lf 1892455)) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 3288670247) (lf 9372026976508780085344) (lf 3288670247) (lf 3288670247)) (lf 44535388921925) (lf 16175194287)) (node (node (lf 117108257235077) (lf 954848890963263516) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 7231817308207136849932) (lf 12819243183) (lf 12819243183)) (lf 14698602707) (lf 16577781943)) (node (node (lf 120407194820755) (lf 1080958476622889004) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161174) (lf 8191246172719034187814) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 69825498701915) (lf 3211559))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 139653412798566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125908377247941) (lf 1108012517094375590)) (node (node (lf 1695919) (lf 702645112806801432) (lf 1695919) (lf 1695919)) (node (lf 97318121824421) (lf 936833392740794394) (lf 97318121824421) (lf 97318121824421)) (lf 5436465223) (lf 7584211025)) (node (node (lf 84023517546408279848181766) (lf 102265856147496) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849705) (lf 6272568606372032331796) (lf 132503030849705) (lf 132503030849705)) (lf 52232641372183) (lf 140203773386943)) (node (node (lf 1279039888305586188) (lf 918833288083767348) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 8191291226307494019142) (lf 1531963) (lf 1531963)) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 756688309476966532) (lf 702645114081869848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125905424130181) (lf 8486529211176512684116) (lf 125905424130181) (lf 125905424130181)) (lf 118211393151171) (lf 991345)) (node (node (lf 11879456905) (lf 125354526933016) (lf 11879456905) (lf 11879456905)) (node (lf 11745452195) (lf 8191029983444245594120) (lf 11745452195) (lf 11745452195)) (lf 14966972615) (lf 1007699)) (node (node (lf 18143619768341) (lf 8412670153098246389800) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 7231979442191768993812) (lf 12550840499) (lf 12550840499)) (lf 122609976533143) (lf 3178765)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 1482909) (lf 9371950412022486253726) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 10625756950164884652048) (lf 1026922977675739194) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1144019321196298398) (lf 15504007331)) (node (node (lf 7526974222789667537028) (lf 12080021515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875298467) (lf 8855446081551400173658) (lf 127005875298467) (lf 127005875298467)) (lf 12175256455500821782538) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 6272559594774731063308) (lf 3288719403) (lf 3288719403)) (lf 8855446076609906966672) (lf 8121147479)) (node (node (lf 32437539397651) (lf 131952938975276) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309015) (lf 8191210140623480274976) (lf 4228309015) (lf 4228309015)) (lf 104576584825607806998102042) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 139652339056726) (lf 2617548835) (lf 2617548835)) (lf 15235342531) (lf 61029808365607)) (node (node (lf 1187975) (lf 15436177510) (lf 1187975) (lf 1187975)) (node (lf 335911) (lf 1080989262948466788) (lf 335911) (lf 335911)) (lf 12249124497688531386380) (lf 140203907735759)) (node (node (lf 6641530511650192507012) (lf 1026906485001322524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 7010483400919983849484) (lf 16040452267) (lf 16040452267)) (lf 14698569875) (lf 1040507)) (node (node (lf 8043492070650799079562) (lf 102266661453876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3691421737) (lf 7674701315354766327856) (lf 3691421737) (lf 3691421737)) (lf 53332690001951) (lf 3326247))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 954875279242330188) (lf 29140078370853) (lf 29140078370853)) (lf 1026937276964839618) (lf 8121016421)) (node (node (lf 2214731789) (lf 8486258962213521129496) (lf 2214731789) (lf 2214731789)) (node (lf 792726454291169416) (lf 936857581996605510) (lf 792726454291169416) (lf 792726454291169416)) (lf 6375989323) (lf 7583965233)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030800529) (lf 6272586620770541846548) (lf 132503030800529) (lf 132503030800529)) (lf 14967038163) (lf 140203706269886)) (node (node (lf 10805813389) (lf 8855473082258443518004) (lf 10805813389) (lf 10805813389)) (lf 11585104749883086422042) (lf 122610245099727) (lf 3309881))) (node (node (node (lf 352267) (lf 837753102903230488) (lf 352267) (lf 352267)) (node (lf 8412526040113757855906) (lf 1080980466855444564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1035941177349128326) (lf 16040878283)) (node (node (lf 14027202705) (lf 139648178307096) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 6125057697579801018376) (lf 26941055131685) (lf 26941055131685)) (lf 6510223439) (lf 679987)) (node (node (lf 1677910025) (lf 981877085797302312) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 8191075027137100775446) (lf 12282388643) (lf 12282388643)) (lf 15101255893) (lf 3211535)) (node (node (lf 14966595743) (lf 8486466144289054965814) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 193520556818464) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p30583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f2608c43b182108ee022823a97b701845ed4d29807e03b463c4d27868a32e266dccdb00d11f063e082ee9a4b188401747c7909e1f1a691c3231a43039c1a54c8b873a1ee23e1cc8b0f8533560f780590746335268fc01d005611fa68ec60b0a4108ce0ff86070465346e3038234890b018c2424d198be617d468bc5370b59339e359875e98c703f428e47f190561fc23dcc32d00b207bc67387b918c534561d087bc9a270cb40f783d918c6102c3dcc7b910ae1fb2402c7f3100930960218c2482ef04140bb81509a230214102878e80eb017403a4bff80862ffa687c1fb01b134360ae811a99fb09141404cb399660bc25f7c04517dd1e0e02c8cfc80e7017403940bb8f0602ea039c58300e5342e07f8c9989d603623c7c0ff0f0313b406c40939932024a3bec055017601543be878110b6215c3b7878f00d20544156839b0545342603f8ca6998b33141104d07885a1282682c055030a0af40348005051531f663e80ba9a070c9c6314d0181fe33fa554c46f15511fde3fb880190ba200267fc0870666036267ec39d052533ee1ae80d899f31d2c2e54c7f817631fc0a94cf780c20cd406c4cf383de01f46794cf587461ef2679c10719e30e8c65347878f0e02ea677c74b081533b602a817b02a5331e0bd8cc699d71df405d486f81761df442d886e99d30a1c14642b380aa0acc01a806899cf0f642034ce582f6038415c83210f7931b606080d30e961ab436983688f7b0154646882b0f7a0a2c006800518d9323602a87750f26323263ecc7d052131d63a5840898df02ec20487830fdf21143f74765817631bc1104013802602ec63a876499c7081c1da4ce180be08242b4816c8fff1fcc3ff4c99993202ea66fc24704f91dfe3bf80ba99bb0ce43724cdb9956086a66cc0c106c1335e3b8877a99ab041c0a842ed87b20bb2669c52d0b661662668c5b3156531660308c58999f080c666c3370841332e03f82ec999321c43f1c8630fc5331e02a80e103ce086c0a88cc599061eb264fc08301e20c5464f4cc3866a0a8a62cc33518b13086438882390c6208a3c2c7850175203e431880e8f831f04610834a99830a641da47518e4a16f43a84cbf8406109265ec37308020f7265dc9ad0b8226aa65cc4ef01b132de27d85f2992f03b464b4cb585de32ce05d8c750f8532c642d87c0995f090c3208292995b215c3dc4cab8f5a1dc642b8770995305ec10d4ca780ae02ec63f815890df1f241a747e190de1f82652c0fd0c1608e21a6c7c319160d323bcc85d0ef12f9662f834c90a31c043a38be510a1328e436875099431c44623886d8e8e2f94436476d8eda21b461c4c9f80920272649c07f00b2090c64982ef0f6e327642e87c298fb31f43dc4c9b80b2324a64cc77d10b61dda64bc083007e027264ac78101751fe642b87f89927090c1464c91885a155c23a4c8f82fe31720c8c04103211d9e08387d08ec7015c07182cf02fe02ec3be87810ec61d9c3b7878f191b01a40018150991721743e54c898112321e27480d8990b31fc05d47d18fa202ea641c8570f1d32060738c6098ff1e3c63ec8570f011f463c18c1902a11da63b487d08f17216c3c54c6980ae00d4070817b18bb01a405d8c5d0edd1e6642287988f6b31a43da4c7b83da054263cc05d00e531de42d87b480e30174038479790ba1e5a63ac85d0efd31ce02c82b70516086c3da885b0f5131c610d80bb18df31743d441c1810a07023c8c791108a1eea636c15100d231ae3c58c6990b61dba633c7690f7931961a083b8850f1ef405d87690f0909fe13f8019050d318e121828a98c30d2c62fc0bb0f92317642d877c98b701841a08c59848a0a8a03bc05d00ed21360308341048a0a923b5c76b1099315e00d8bf7805a09f220fc04517ed071604281c4883b107c069841c98ab1ae43ad4c53849e09443874c518a0e17f2627c2170bfd31360b183b89897025c2684c4983420742623c71b1871311607e823698871ca423785589883035c2fa4c3f982600ba61ec7270ea130ee2fe880f10c620c261cc73f0ea1214e42987008f431e84408c859102130de41388370fcd30d6406882190de2082619c0fb06c130c62ac880d103321bc40c47d590b21f52617c33d05f5148e25584ca8a3314640628522985b1c5429285449857005c01584609853091c18782fa984f15dc2b8811a984b017407b82dd00e10e561ca810d027d308e1a687b51843216c3e447eb90b61faa60fc0c501aa08ca60ec06308fe1cd423e419180ba03d40c8807298371fec60cc8450f21305e06580d1005d30563a3883b10b22192609c24904961c3a608c06309e211f20c5c0f503f6062c1184c0f8dca1bb419c8c0d89f60362605c10f0a8130260ff85ee847703d402e819700e508d611d80c10469301e4d083f1142d30163048c0389da1482600c0d3046d2ffe02e80f705ba01d25fec0fb06cd2fee13a863497db022421a8bec97f313ac2f8c063086611fa2f6c5f101aa17b25fbc05d01f201d25fac1ff0c122fce27685f297e30174275847e97df017407c807297db131427484b297d713ac23e4be984f609b40174be78b2e1d1c4108be590de217a5f1c24d05f5170e3a387c7109e219a2cfc7410b86167c270874c97c319345ed4bdf90de21b25eec5330a6a00ba5edc24d06760aaa5ecc69309792996281850714c9) (ReplayFast.packedGroup 6 0x14dc2d44149821606f20a1c149002e050a70bc7090c5d385619f8c2888cf10ec23f445f88be006c2334e138096131c708c43508c1383e2db85fe9c1b1bec2a24e0b8a62154a704c4570aa5381e13a83989c0b058c701c7390af938061ba8df49bff1ce41db45c38b860c226fec7090c6218bc028843708c137ee1ba83989bf312ac2d64df788ae18ca6fac73902c60eda6f9c5471be320544334def8c2a1a1a6f6c4ab0b4d37ae3d288669bd3185c3174de7906217f26f2c619005d166e2db859a9bc71e9c0ea4de18a4e377e41288110a8d377619e84209bb7141434984be827704ec2a94dd98c32185c0174dd78a62169a67dc7050b4d0d561aa8cfa9bab1b0435f80d91b9e374e28b860c9ba31b0406c4dcf845a089406c4dcd824a07523cec7e10f390bd617a86889b97209c2cd4dc98c2a18c26e3c85f06e21f841ef4dc586e20f7a03dc08100f6141425f4dc389da145c06c4dc18a4e167265fc33d07d632fa3d1c8090f451ff602c87fd0ff2319c64a8dbf80120a326dec08109c220da6ddc01704f9102e1ec840a9aef03f46bb4db983fe03f43c0477780ae155c4308c1b02b105de01c805701be36e40bb878b0eed36e60e7808e9b6f0c8c2034db58c361a1a6d9c3230f0a1fc42034db18bbe36be29b85a69b5b080408881bc9b5717bc6d4c7310eb5369e1cf81509b4b045c1bb81bc9b4715a40b941d9821607e40ec81bc9b4306f40e081190b4d0bbe17f824105dd34963118d248c93190c324870e9b3f0e8c6954d9d866e0d9a6cdc7330eb1366607d82309b2f10fc21e870e996701fc19483d9196533561d18cd50f220a2a6cacd2d08c1364e275847e9b231afc3ac4d8f8a4e165a6c6c4f908fd362e27b84849b13017c10380d89b0f08240b54d858d921d626c1c01500e9360630a862e9aff1acc3454d7d855a01d26bdc39d1a05343e02f8d0e9af3035c28d4d778c1208da6bac20b083535ce1728360834b0f640f781a49ae30cdc105878e981b082c6064d6f8c361a326b6c0f718f135ae35a80d89ad301442304d27840e017c69347ab8c6e11fa3bcc16d005611f210ec21d01221de43d54d67808601d26b2cd2d08c9356e27d8d5a9ac710cc23e43a7875e0e9c3874d61864218ec36c86a8981b0d146064d5d89ee35723c4c6150d191dee3c4877a9abf1e441484d5d8aee120a655ccab0439356e3ab8d429ab30e8463d4d5786e20f6a6aac57708f9354e275851a9aa31f8442f4d4f886635362b2847c9a9710cc2304d49805a118a6a3cc130501308e190863b0db2308c1464d458aae05626a1c3450da134fe69f841a9a8310cc2424d3f868a1d6269ec7310eb134ee084816a9a730d141a6c4f901b10bbe18f834d05dd34de34888409a6b077c04e4d338eae0d142114c15982a18aa076c0ed00e934c61eb841a899303cc26480a08f8301fc17f87c09a5f31ac03447c184821f02696c439086e1c3a689c06918d631ea685c7310bae1d62683c86d0e9934164338cf9906a17f2679c3d50cc630f2676c0fd0a3533ae405886699d311242a24ce5808631e265ec17b18f50eee0b6873907690ece1d9870707751df6030877c98db139c6364c7381ce31ca3e0c31f0f81024e03d8092995f01646744c7d80b231f2651c73f194532860208c78992703846824c6983ce31a2648c0591a250bb603f82ec987b0c8c1a74bd98102341a435c4e719f121a61968cf290c7016c657486189be324242ec73f194105de0f3817690b7018c685485983ce33b242bc1e719c9214e1938c92909f1d0c65e48498e7e30f2034c05500d1166e3a0859a8b2f1d042cb462b8e2618aa0d2c07d03490a2e02c828a85df01fc17741a780fa069a0d4c07d0351023e03d808e893b020424e447580b611d2147c059051d0a4e02c8292851b0164146429180b20a420acc05702b1054e02b815282ab015c0aa415780ae055a0a8c05702a1127e040849e812301ec04848478a0a2f621c7c717071d152e38a854a8a931c542a445478e2a151a178c07f05e1128604084a08e9b1cfc3a643db8e860f6a2cec7410b3916663a0859887bf1d0c1ef43dd8e860f722a2c7150a891d3e39f874e908b2164429481d90b2207241dc859107521064318860900f218c403479f90c61e7a3edc8570fb51e2642b8788906f216c67547f590b621023f4c7f50fd11f663fa87d88f4f1fd43d34835906e20d2413c837104d207e41b881e902b20dc40a480b906e202a3d2c8370f49202642788088fe71fcc424482d8fe620b2415c82b108d1f7e41587de9053211441447dd908a1f723d7c8450f5d1ece42e87b28e8f21ac3a3486790d21d1a430c8610e8d217e42f874690cb219c3a3485590ca1d1a380c8550e01336e070805519b534ae1ec81ef0652101a681c0591a0531ee083805718f5330e0308cc299a71d0466947518e7e1d42617c087185d0e5602683949853021c6144beb80c62faa602c0fd180912ce04484b2814b020c05240a1810602825f0c06117c10a8e03082a28557018415542a780c20a9a152c06105490aa603082a885f7021c17d4be3810e2f8a23fc06308fd05ae02f816a82e3017c0b8417380be05ca03cc05d00f1027e041809e813b020c04e40a38106028a0b7c05f02dd05b602f816c837f02140df41bd810a06f20e1c0850385120603184808907018c241447d80c6)) (q (ReplayFast.packedGroup 6 0x30f279fc4e109413c3626e8bd890d707dc43548638656218a430c05b10c13bf61028f0c9df7081477e4e3f868638fa699c20b1a6535de0ff8d768b4708142d1489b867a3bea076c69b113500fe01f80ec97c70cec5f14f3d886a154a79dc18d183d3ce60d985aa9e6f13ec19f80d89a9f13dc6a74f358e2e1d0c432430984c60c22799c37d07693bae0788eea9a6b03bc69a4f31848a0a9a797c17b0cb11ed614887b500d13cb638683b898b30b5c62c4f2b81e6028a794c2ff1a453c9e11f82b105153a861218ea09e4b178470c4f23809a051a562c7290e3e1c945624f218cde199433b8abc9c371cdc3098650811f049470d40338066023a2d1c1190b453c7e3c881569e3b08fc196828a830f0104084818702813c6e12382809e3314c42d44f17840a052278ac70f1a5a3c4e30f802e9e2310cc5f540dd865a0e7463e408f81ba023c0344f0f830a03840344d9b8842366c20d4f0d89e616942f94f0b8c4212a43434f09848a0aaa783c04b01393c1600d847c9d73190475c4ef58a4e151210ec5271de900e601c821c9da308fc7684e3d9c7a180a781c1c71cad3c0630285930bdd3bfe35886549dfb16940df4efb87c230a277cc1e701ce31fa77bc39b1c49306e60d84749deb203c2a24ef38a821c3a778c58504613bbe0fa8eed8aae054a5e7c49709322f3a775c31706c108760e7821c812300e406f80909dd318bc773c7090aa53b962c8858f1dc714bc2a94b0d891a2c32770c3a310ad32ae0bd8cab00d13b7e309862e9dbb038c15c8321106e31fc3b7800300d13b6e1218cae99370c9c64d4ed78076024a768c2af1d7d1fee3fd87f9183232540038152961b12245864e5d8c2618c267ac6130c652e4640087b68cb30cb467a46558cb21c0c32a4b439632079c58a4091839e024259ccb39172207345a14b39839e072459c4e098a5e382257cc71b0e992bbe255868695db1cbc7684ae98c821ab2573c1ed1cb91dee3bd8aef15ca072c576477b8ef62ba40e68af88ef7073c0e48ae6824f033405f817504723b5a048c0910ef6049a76cc52518853b5e02f805d16aa3b5c0c08aeb82fa2baa76bc05f16aa0174579caf302f22bba5aac185030605fc5aa4ed585261e440ac4ed3987233e667c88749da3018c03086b90cb13b3e18583609d9b184c32b4ecb85063b261fa82809d8f149462185fd103220ba762c01905453b0e34186850ca136de0f48db69d830adc1a74ebf864232ba68ac17f1a293af62b6818f02d93aee11f8eb9865e0a3275bc04500ed3ad630d868e9d67131c758c435096531c60f48c709d5f1ccc3ad45a38b460712756cc5305453aae168834e9d5316540d44cef83ee0cc46774ea783da041c0ac4ea580ae07d43c24ea388861c3a750c32705253a7e0f981589b63128c6d84e9d88ba01343194e9b8d86342a74cc7e7104e166274bc6b91d2b1cbc3ac4e938a5e3a4639c870e9d1f058c39c8e8d8a6e169c233857c9d1707f471d4e158c2a1e2470a86869d1312ac2674e118c6218bc0288e109d0f1a6c0468e8590ca20242614e838b6e165a423cceb108d3a0602580a49adf02240438d6e98ab1cbc62a4e7f811202142d54e7d8a0a341273dce3d0bfd1c0638088150a89233e34d88ce9cf3118c2a94e778d3a1d3a6f1c6b10dcd226e04480870d2e1e2444d4ba79bc61d1a5a4c30305fe2d225a2cb4506022e9a737c089010614442664b3d811202142e885aa919b021c4668b3d039607345b54b3d919a020c0438b1f03922cf2467c089010e1a644674e6b8a4e151a5afc089010a2d7a599c40116652e2e3ec881696bf14c42d64b338b622122466c083010e02145998b8b039e2d7a453c8a708022332436c86d0e9d2e36432876b8ed61b82467c789119d2cfe04480871afd2cd659f8b34916739bc4558023018e05ac0648083010a06240c688b308362e3444881a116692e3645388ab018e008c0b980c9083615bc2b484010eba2332459c023018e05cc73888b2967f39ac5b681cd167d2cd659a8b8c9ceb14842664e738b6e1662738c089010a345a737c023018e05ac0418085031206340f04e6d9be215125b0c6b30dd52cd65b081cf166939ae0e481cb164522b62db88ac9cd30cec12682a49ccf31ac0a84977866a091416b82a492df25dc225896e84a7094c12a870e9ccb208c41885fe9cc701fc18f87848a3f17d4060851e8fef137421684750fee1282730c6070be9397e270842d0c8211d272ec10718fd2e4e5cc81cb1725396e04084df106d396619681f71929395e10183eb03793956391874e9ca703ec728c1fd01b1393e22c8e190965393607d81ff01b1392e27c84829c930ccc1858e47848e0bea66bc1fd19ad12e629c8575087e1c3a25bc4b9096e2c92610cc210b31391627c87589c8703f40778b2a9c83159421f87590c8611fa71fc64d0555335e19b841a811f335c0474e3d906a219a71dc087067a036271cc105020e2c5a63fc05718fd38de028802e9c6b18743e1c7370e1d0d2e18f834b0f86332a719c0d7018a38c61528e2f803201d2716c6db069d38ae100811102e538a62b28e2789ee120a233c4f108cd32160f38c8502ad389610183eb067a106a711c3eb185d1e8e3d181d486d703c4050436386d6030c1b14e218a3a183270fc5250a8d386e2928e1a9c3b20d443a4e1b8ea2151c40888729c33) (ReplayFast.packedGroup 6 0x158e2b785630e1d426e0af8198a1331764306509789de146a84ac381005d424e276851aa1230d0c152508f89da1ba276ec0591db942361a182aaa117285c20089f8a1130ee484483b4950f16f45435089867a081c2104f939f26272a7b7c15d0765088e4ea8f6f14b506ae0d5812904460782843c7390a760e043874c3b98762922842c3cd2107199c4b350818cce253a83fc163076541f638683b4a0f723fc52d83cf13a938162c88e050b0d371e38b8dc6987741c461d507998f20b7a0a2c04f08c205141ba8d2ca0ef274c4b583cb11f90f164fc896b078a23f283ac5950fed41ce0b48e02a0e3290c2db8a4896070b5416882bf16050436086810f0e1d417e38d905e9ed307fc2fa422984523da2837c1fd084130ee5168a43187628da836c3cf201141ae1e689689f273e4c5244cb3848632ca834c05f019a10841d9500b8a7e16a2803c5d902d215f21dfcf8d077e274a7c6d00b1f193f4e39a86529f933f4c7e49006a0cf1c8c54a506581860304211506388661202830c2e719ca0b82561c6611585407e80f885ea0bf1c943938a009fcb14b47f2505d818a17da82dc4130d821d6a6eacdd50eb14166293852d14e5415e289850b01b141567a089cc90771c4c41d50538e6a1c3c789c61d1e2541467ec802e88a311442a9504f8a5e154c826c05108c600b4140504b8dfe16621e0c3c113a541261338273005d411e4ea83c313f521161b787271089313639c8c4ca08b14e471a49ef93de2722821c6b91d2e1b9c6b886e4a08317a43ac4fe58e5a053c7f2859898431c9429685c1184230e281fc36f0e5a211281ec6f50b3138f62828e3c950b16dc2de8a849fcb3f942ad503b89e617ba81cc063069940de0168540a06b209480a50339b2e1212818c62f00a209f2817c72d0ab540b606285f4a057035428d50298a722fa2813c3c711cd4096397875aa04714045154de79bce165a810c5390e1d407e4108598987711242808c3b1de9209641288111de940762248e6ca03711246164545889214042a284bd203320244095017892617f280ac5270b31404e00c802d08c1404602282e28f87184c3e14e738a4e39ca807c2770c693e367c689ba9e8f186413486328137026c7a3500da0160efe4fc83bf12d5402e1e683c312a940261e688daa00f0f044715005879a257273ac083011202f40658e74a0071494736500188fa19527ffc51509993f6e7ed85529ffb19dc33289e092a319dc33e89509ff714bc7bf4385818a17ba1c1c383070a00ba1e0cfd313f20f0447e4ff987061864387476780ae1d9a7fbc5bd19f22be27fac4ef0a413fce52483c313e13fc614f8fef8cae194c27c847c9fdb304c13e4fb78e823eda25fc505011a12fa78ac02f07063c527f5c73f1fd314047434fe7842e39ea7f2c81d10493f8e1ab82de9fc318643174fdf8a5a165a41dc26310752a0e2db8a829fbb0cd43734fdb8266163a7ecc7370c3e1c3a7ebc04701e20272547c5c10b6e2a3a7eac7350b1d3f4e1e183cf11cd3f4628085fc9f8b0df47494a8b8b822a2a41dc8550faa20ec1c78fc50c553f3e30c82690c613f361e788f69f971cd43874fc9879226ea7e3cef10c193f16223811d0aa53f0e29880511f8301342a94fbf86fa0fb27dec5271f7714945434fb98c1e18ba7dbc5271cd903be077809c9f6b155c5964fb38032330a7d8c5bd0e993ebe0dc84150b523eb6382875c9f570d7c3764de58c6a18c422d8de49f5333743764f5d906a207c40a87250a4a16f47ae4fa786fa3e9639b83b89f4709643184fa181a608c2736c7151cd93e7e288860c9f3b14443724f9b86be0d5c06c4f9980920292706c86710aa205441d8e0d0c553a8e2208ea29f2f1cdc3284f9581fe0d827c8c4fd0dd913060468867101613024f5c4610c6520fe51b89eb138920f641e883f0fb220547c8838e9f270f344b14f918dfe15227c7c0f3013d3e361e3894a9f17380c0b1859092b70f344ad4f5389d23d4a7c4c53f037616a26f8cdf10a953e1e1be8e349f0b16f473d4f838a5a21427c0c3450dd53dfe398870e9efb19f433389809ef704bc0174f3d811200bc09f8f3c9ef304b46864a838b7a2a0a09dc45902753dde388871313b93dd644e88a3918e0f0c4514f73840610826f3c8231bcd3dc61e689609edf0f344b64f6d879e23ba4f5c3c313d527be1e189ee9ed714e40174f69844603627b3c72f0cb5110e22184350c5d3d9612a82470c613d8e39b83b49ec3080408881be9bd737ac0eb4f5f8e461a7c3a64e838a4e3a0a7aec5450ab2121c2fe4f5b805e0e147acc53b0e1d37062938dc1186a15127abc53b02ce380a7aac05108c93d4e27a86ea9ea30c343754f4f888e13f42684f4d84f218ca7a5c7110e2a27627a4c1f901b13d1e22d84d0990b015c642487b91e211bc47c412780be0174093819910f53d164b283cd149d3d0e5278f41878627ca760c1f9046d371e3a18dc68f3b1e740ea4ba78e2a04945d34cab81c232aa720c56b1c81368e1048da2996707bc659403981be00e2755c3231d81345615e8d1496930c8c7554b4596922d12716c0eb1c59396602c8e588a3f13b428f477783ea1dda205c329081533561968cd498470aec6114ca181f23282586c49116193aa60f88ea89ca70cdc7294e6183fe39826d3c1f31b4d01ee349807a85db0ca41764c3d81ce))) (q (q (ReplayFast.packedGroup 6 0x6f2893c27d07de30ba892c2d9048a0a8a891cbdb197e193c3ac478181f201741058780a243021c19d80d884ab0bec12a86869a8b07d46a2511f81f21814849511d8c2a1a2288dc6b30dcd445e359868885eb186c17a48478d26211a441d1171105446633388baa22f0f3c44e511589361a1a669c1a119a5444e1b883dca2230e7c5d9510f8fc60f6a886c1250a95017e030805f0e16442e38183b8a21304e42c350a18d6637ba84cc64d212138b61928e2c881707bc2054a1d8e7e28727bbc7171eed31b61988c6c8fa3015c3e84e4f886a393a6d9c1e91b6535ce19c8d7298e70c8463947fb80ae1fea78ec39d1e393ee619187850ed22d227bac7bb0ee601a4002828c95cf01f45734eb3808630fa736c5d70c1939360278c2b02811b3e39786cf0eb5384e8218c549ba3013c2304dcf81fa32e2607c6bf1ba11e8629381210a8e1e8462445d5867239321c6c5d10c19087642a88110a8e39b41c684471f7221420d5c5b7109104be3448be30cb502861fb83f901420fcc6c08f7508ae0874050812f0a2239bc70b8fcf08a600bc0d585d50b1906ae376835f0dca0fcc115860d181e13ec0d585d31d6642822eac5110dda0d7c7d486e51cde373c2ea84f50c1a077c2664dcf9b9e426406c412f843a028470b8fcf07e6384c22b81330c5e1c242a9812f220e3dd40175107810602242675105810a02242d64d9388ce364c2654e139c26164283bd07701860d5c63c82e8a0ef0aac83b835f05c1440e39b829d02ce0ee2880c3cf139d39fe83490a49a33021404480c71a3239fa87fc15d077143f614c8f72a1c30d0c373500b8e0a1c1c08d4e138142185470984570c5d385e22d900e9c27087405083f31f9e1854317863108b642ec70984c5094a402c7ba8089219e06ac06c822906be385a805c3571ea71adc37440a187f208747e790e1217204cc05083f31eea3d4c5af802f2016174c30286ed06be303a87dc737053a3fba7bac56f1ee904ce30b84550c5d028610e90e121723f3c30a862f0c6211547a98b5f0a6202841f990bb0ade433c25790ed20d2154480581b10bea059408d40a1a1c208747a98b5f0c2a18bc22a863121723f3c7ba83c107e600bc09985812176402c0d884af1cc217d40f080c101413d4e30a863107e63d4a877cff31395434631a86310c2e11821e0cfc9078142e622e900ea16b0ecc16b863121631c2c38183b6a10b0a5412b507798f20b92813c29908413f8638d8fe0a043192c38750098c2a43426a5ce5d0c260a7478a82771a953fc610584209e9f41bc0cc4f158e6e195a70bc06f020108761fc821c9bcf1cdc5ee90b4954318641358630950f2a3c5438aa093d718644f54bf786fa3132412c7392041087610e88251dbe3974309845508ba0fdc1df894b04fa1cdc2c08ff0904b0fdc10e882508ae42e422b8e16904b087484290770b0a0874111908520ee16047c9873f13a626845168a3d0e2e1a6c28085458b7a341210ec21d07ee397476f80510c260efc5fb8dbb206209f439b829f08a6007c01283b9076a195c3298fef02d215cc35e8f15084108761fb821c899313244aa83c911b513261e89026843b13242a290e10a2213442668447210a41dc115860d0b0616c451b8a55147a14942558c431486087440d46f792b6270a2a2c22309923e4c8048a370a8a427424d84ab1486149c2db86f71e9e379a37bc8251d0515168048a371f263d2c4d08a2d21de0fcc34d854509361bda842d085216140261df86150b0e42c4318862f20620f3c804805104fa43e61228c4c9ee33dc44e450f786ea38d287ac6b721ca1baa879c6b70d1143c62e68e18a1df28dc2248a2c943b1d043a18a1ca19711542998552a18f1ac43444f53a18e39247a94f598e6a3d62675cbe321cd1bde85d90ca8a8b14042a284bd0dee33aa867c089219d43b68348e90a1d713b42fa50e9817a03241b050e78caa3f4c608498b8cfa199c4c5500b8362402a748c5371d2140067e99000a1ab035c86a50e586660ce434450e39c2237ba870c61507e643468688630a1bf0ccc17d4bf79dbe2fdc72e502b818240aa86ec20102d9427630a8631213a436e028862e99b3034c66c4bf780a22fdc23050d99be2435e19b8360a1ab03141b04f53a1763d4c86250318e1609248184f538d6a3d4c6f750d3840204440b550d18c2a384485d4dbb805236ea867c435005d433621a8f530965432e6f78615213e27ae00c802d13d5432606b82faa18f1854344868d0d6a431622184b28883110425950c387720ed4103816ca173154c099894aa0cf06642c75029a1724294814505d818241727a5c7171e953f86562906689930fdc2648fe10c6943060b18c4d1bfe41b61a082a4929741dc83688e307a2252a7f0c3f9099201247f0827ca17f13dc23f50bd8aae2b9a85dc6151bde1a34123909ea1730dd474843bb87760eca82ccd931b1a1ba27ddd0591f7629d284bc6ed212e1b9a85bc737216b41a438750b3a12a1c3a858c67d1295368e6d18198a15f271c856c3cd12bd42ae80289c4a1530ee4851c1150e1d37c606180c10841337638a8df089930fe426490a301e233741b050a78abe159c60950a58e723d62851c3f909921bb2850c6150d1a3d9484fc68d0d6e0bea84ec6150d1a337c318509586f20dec017506986fe42522b7c061019e41a2264c04b0991) (ReplayFast.packedGroup 6 0x1d5c30285f4a483485c1a28b2ea47f06346704e379a5a38da91ec06122e201a458d8031048a00dc0178d2d164908e60cb860703fe08e291dc1e303ce079458a8b17031e15a4088816ca4730eac58e5237831e2c5291ac019005a0944127856b08fa031403a4fb5981a3ed2919c24505b20a9290bc4e3242e2cb2918d22b165548be006828aa45b0f5c212522b891e121c572823b16493b167628074a45312245924fb385b63ecc03a522782c20eda912c17d18f5488e21591dd1649488602c8787195e201400884a09db701fc76d521f80fe020458f8b2909d238ea90ec2bb065e1904272869d051211a402180f90caa22f42448c79164a08ec0c78b19162a039c0f383a118f9486e07381eb24250abe15782ff10a5486602e80f91172303290bc4dd09ae2ca459580890f01484690b8b1f2422326a90bc4f70416017419e8e3b07d603d42d18b1903ce2c542bb8dad1c560ebc1fc917aa42b0e6c21152138db218ec15d8321241e002414692118f7e1fcc354520f864232bc76882431636226c58f4b4983fe13dc03188b9169236e406c8b2b01ea483624c8ae49693193458e82bb0c6e0d1419f86bd16462c7c64d8cad0f9a301459586df1691482e1628b1aa4131da41a75207840e481c2b48170a40f12440c78ae4a40b2ffc1588b1aa40715b423e52018ada2faa8ffc8b90dae1b645958b21066e216a8fec6410852139423a51fb87c20fe4617508f81b2303c8478d90a3f30d7c37691f781f20ba28fac64d09f2119c23f843f0d1923b647689c3079e28b22bac9f3080228422b5c56b0ac21c3a2b8c5710aea314a8f8d1f1055147ce8458a5a9953038465451f19e120ba28f7ca37126604944e951ed8af61c3a8f5d0691bfd47a63268e4aa3cf05ec0ab51e5803611fa082c1050fa1478e2ed8d90a3c3013c0a351df876e080c08d51dd808a01d28edc4e718d1476621a8464a3af1ac489a4aff85960b5457f427fa06209fa6efc5271bbe165a578c5f315e203628eac1170379474e87286b70dcd2d5634b871310812bce1f18df095d72d545758af2a3a3119421a84cca39f0e7c4734bd79c22117a589cb1309222f5a5e7c6130d721cbc5e786509d6b14bc7e54d19818e02f411b49998a0a180a461d1cb0e12441245cd1bf1172230a45fc5270242151a45cd1bf010e431c46588bf0cbe22e2467c457220d03b646780ed1331230e46588b90cda230a578c0cb1a31067e041808503c2021c0cf8af0979f032c01386b91a1611f25b5c089010e3ad25abc7070e16194259dc29d05cd130e04684c2919b12445e7419f810e23345b58b5702f621da0cec19d033e004a59cc1cd1675260659c8980a39b2c6c3148b249b0702f46c148ab87b222aa8e5c089010e1a328e4c36705cd471e3f09112a33b1cbc30d919ca38b0a741ad82e09dcf115c7738df6a38700ac29e91c18b5a45942d351bf810e02243c44f4d88ba3d328dec5e11a7946ee32d8c110d0d46e61d08cc4a36f17ec0f58220a36b129434350ada15a28f28d9c5a5181146c63b78068924317a46c84123926e048c49051af8d821b9a4f0c12513c146b61ab829905cd46ae2ea86e498bf03ac62f486d8e4e1cfc200886ca353186c34451a78c361b0c34451a5841617ba8d1c56518214686086802ea33f0ed41dc820721523a4c0b64f178b5a3c5c2d3519d8d8619426a4c0191a91466e02380a4a33309c43184e7f9cfe00ba2eac4fb0ba9465e39885eb0eb9465627d84f31b69464e39786c30ca53de629b8440986314c41be81bb1ef10f6e616852518610dce200837307b546461af82a5218f186c863518f8216043c2d4518d8a22132a8c5c6b11b6946261ce91869663073c0e48b30a30f0cb4148507d8e0a41f281ec2fd07ae0bea5c7ca57142610044fa4b6989d6120a5aec5b717be208481e874c968316a42594b378e2a21024c1c983039a07245a04983966e073c5c7498193022c9a339c673163926065b881cb16c919ce5ae81cb16d119a68c386690ce6260c33189808ce7197c33689868cd319a433986791575461e8c389850cde26328c3c67b0cea2afa8b8c03522e146163d787cea3070ae47ba5181804e118a8bec61522f904fe086813ea2ff1b1c17b8688a2fb43943c7517b84a60bea8bcc20307d636828bbc43908c545d61298c2ea2e7320c6d35171858a01a28b7c7af044145b606080d50a3945ae08a8172a2d306f48b1c01722c5459e1b983dca2cb08140de4e2d841205c2575c181041e2d545754c5f864a317c716434b84820bfc1a547c196422c6c3e08b1ea2c700ac2315161805a00ac1c38d2c998b079c662815098c301fc18f82ff18c1457e18f834ea2230e84888515d81f201e28adc0430c5e0a0a5f9c20917e54566126833b0545437608890dc847303d411c515789e210ec242515581fe0b6c03a515380160044657515189ce136c2fe514f89ce1aba8a6c5d10b51452e1038170a29327a41e189c2a28f44fc8348c4ca28b01441425143853e09f28a0c2751cb944fe30e84790cad43e61ba90f9218144f613a8fcf17f618c41cc8439009e04ac017513b8e621d642f0913989e612ca10ec525043944de39f886ca26b186c329513389a2148425284cea2631ad4344512f8fc20f72896c051219d44ae41888710bfa1b5c3a64daf8bc236ba643c1f9010a03f4643512983f2)) (q (ReplayFast.packedGroup 6 0x2c8c1cf8b23165a1d2c07081e3191a1fc42044cf3a2aa0e6c57280e1041e09140a58b2303c6193484c8977055a2c840cc8c8d11f21da43ef8cf2859b2c8c74582cd164e13947da51b7848a2c6a166c69d059a09441268688859b2c8c7458ae51f6a136c2708b2b165246dc58d8035059a0e7c68951cf8db20d3a8dbc43b01aa033445c8ae522aa125c592805117f2433c83486472363429423e5155841e052c5918199239d3ed6083807d03c60e7c3e84e8b81aa03040668ae501560cac1988325163e2c8c5908e8b040e080c1058b19162a38e4596817b1b062c6c01a82cd00d21dbc3c588591dde15545938d631f47125c5924d8398b2103c724477d80fa2b9c3be8555006e358c5924d6180aa0cbc31d8caf106e00148d84d3980c622e406c8e3b063a0d0419b8b1f163a2c841218d39051a1efc3f98d609a4707f41058b1923b62cb22b8c2971c5d0b1e03a8ae4803f093458f82451636009400f85710c9a0b1c7da8b268ae3093458f8245163615540168025003e343c5938557165a13ec6068757041615c473092430201343e27c848491bb22e46018b1f063a216c59388dd1837124457248dd849a0b6c8ac88dd1299300e18f832b16422cbc07f84ef19ed253607b82db066a0a9403a8045164a006c31b8b1504762c648c882db066a22e41cd817d092612245958b270c9a216c5f58647165e15542b2856b02ae2cb41d28793164620ac63648dd85b6107c07f83350752300c152915500862c6c8e6839919ea0b2c4a68985079e063c46e4c038032063c0384ae985922c6a39ec0fb1a1d10c60728185236d10be03083a90e1e34b408a8bdd0a810c1e165846d164608ec58c817d03ce017407c8307163a0e2c3dd87bf18321fcc0ab81510aaa155c71c8b2d040a486430284ed180617d45978d010da61d24574438b847e18f4147430784762c640be81e715922b2c1a08c1b05b62c8407388b90f022cb42ab81570f261e543b487df0ffe0f541e9873d0716199c23a8431085e19dc428830706a1306e1a080f904762c640f38d83083e01d43c08b2500322cb421482a50aae18dc60d815688db11b4630c48d1655264e003815088db0e7c11d8b1902fa079c2368b1d047e0ac4196828b19aa1eec58b8c190fde055c20485550aae1d2459682050c0a43aa236c39f04762c641fe825902961224592841f055a0b6c590879d08da1c2c8588399132626ec1318dc913e51e760738323073e09640be81e705fa0c6c69182eb0f9a1f243e78c830fb61fac3d78c7b07a6101c10d879d1b8911b6156839f02fa3e8c23689f30cde19c461e83d50fba1f3a236c0e7055a0e7c0f3829d08da2c7c5f183d71b6e1fbc3e78f21187911b602d82ff18c211b44ce5275873e2c52939cd6716353b969398bf0847708ec592819709262cac3058ee4a4e7006c03a527189262c926afcd5f02ad49be2498b2aa407125c23f8433164934e645c863d0c762c9c69c8b2e81d72cbc36d84db01d618dc18e80d70aaa480c58a805703e63b5458e833b163e398c41586ad0e96499a76ac1f300ae0e8c0048c95194e32b400682928013001c0048ed4a40711e4901526d80fe090c7688ebf16360ab415c8d6715c949ae18e8335066e2c74591824307463a9e14987911d4d49a659784e509ce2c9c933c565165949962908b2aa323079c0f48b1507562c8a163c07f0c9a2c9c02d80db018a030406180bd23222b9407c80f524aa2cac58c8b2109ae1b7c18f82ff058e2f94931c1eb24762cb28c8c64d24bd428e1d581731a63044c851457181ee2b9401a80fb163203fc59580db0186079c0bd8d31163a464426a84d70ae22ca459382a50556455c156839b0aaa01a463591e6a323036c07b8ae501f62c646988b1d02f6079c01a807f018a030c9318b2723220a9415582ad073601a4634876f06521e2c5918157074a0eb42aa9032a4c703dc57280ff091e2caa8c8c02d018a11fa2b8c4d509ae13645948b27165a15c48ab4d3183ce0c9c68a4ccb82ea05ec1a6c16b162908e618f82ff1a62332a0aac3410052045c0aa870f214a1cd41554155820600ac014814b040602142aa834100c21c0c32282a505560ab41cd9263163e08e40aa87930ed236347ab8c0d1ab6036c369919122be2c8211ccb1502fa05fc58c8ae5047203d41a6857ca4c7080c1d283eb0d023a4485281c4a4c31e2c930839b07562c540bf8156a4c32f8492fc491164d497626d8b2a8b470fac2d1820b067a106c1d283ad1b2e1c3c32390bea4b7345458e52598f7630641d08156a4af0034146525580ba03dc06c522587360eac9128b14a4a70f5c928c1c70379493e5f6860ca49b03fc91f8b2aa49707a41918836a49307a403f8329017631c43f781c71a56101c58b83d70379491e03f83291929175605684d709aa136426d8b2716522cb4597808922ae17545a48b209927063c57284d302c6324c59584d7164e49166b1923f892a2c92649c18f15ca02b405c84d302c605840ba87b5164e138c26e84e5165a2ca45978605192617d42f78b1d0e6616841d4867f0e1d1ed61cd8d6316d211f459286370e6e365c01b83a9163a0af43da4c93816e02e4269816302ba05841cd9245164648fc58c86050bea1d2420487ed0ee232b46494d0186420c9c5908d01163d490e2779242a48b058c0b084d309c613945968b2f2487) (ReplayFast.packedGroup 6 0x7c0ce8ae502fa2c540ba80c117de31e400d922924022c9a0cec185003f075c0f1840b0f16067459082db15ca007c8ed805504c22c8c59687730ee21ebc1658b1901c2088416684310bf22c545958201162e01f41b286e3165e3a2c2738c9486cb03540608520859707ec93a825c833b0b2c071c0e701c6029e58c823b15c9007e205878b033a075c0f18207040611cc58a8e39164e029c0a98b2f003e38fa165c40b0f16075c0f182cb0f9a1f3c3b887af04c22b9411d82d916322c6c110847106ca2c9a238c5f904762c640f180d5018211cc591864b165a17ec2388b2b0da61482325c209040a2c5471c8da688e3016c2718fb9110a11b491b43658bf2075c20587f5033a11c431b864d06ca2cbc0538b15040e08245918b2d0e96139c19286ac88e3035406982ab005a11fa165c347033a075c16584710c962c9c17482451c7e0bb4597464b983611c6205878b033a075c165823b05b22c6458d82ed165e11c458f8be1164e016c2398b230d062ca404084dd249511ce0f182070406082c58a8e391dda2cb2205c19d03ae0b2c0f1876f0f521f241308ae504760b6c16c8b1916422c6c07382210bf2102c5ed8b1f08e30c7c17f8d2088170b2c0eb82db164208ec58c80e705da2cbc31b864d0c962c9c1b28c3d22be2c8c58f82070406082c7618b15162e2cb4594855720e90d9606a80c10da61b7c93242ed864a473a130c1d70596098459082d7163600d41548f0f163212440fd8b27162a19340538b2e84c306740eb80d501a6038c24b9171164a124458d8b271e1219346b18b2f0ada029c58a419d83ae0a740ce8ae5092e2c9424c849104c22caa154c06901ca125c2488b2b164a09865fc8b2684bb07ec0fc8b1518f62c5a0cec1d7053a0e6c0f1823b05b60b640ce8b1916362c540538b2f04ba1e4c63d8157162e15541018e4b164611b4593425d83ae029c5978b2101ce2c6c14e829507360b2c3f8876904ba2c8c3ce8db71e522c7c1eb8be284bb2c8406a8419081e350c36983510f820bf4617422989062c9a0cec1d705b237ec14e839b04762c6416d8b2101ce2c6c16581e301aa081c10083a9076205a40b08b23162e078444088e311e22354819888511f20c8c593847308e232046d9825d04c206720ebc1d704522b947188161018201e2114c1d703f62c640c2822903ae07ec58c80e100aa08245968201162e081c59182cb03c6030406980690ede1dd43b88cb10ed20aa41519159047a091458f8b1b1e52491c1768b2109ce136417e8365165e1b8c59542a983ae0b2c0b088da8453075c06980cd018e00d401b8b1b164a091415282a30e6e0ea40b28e3683af075c1148b270552102a114ce31073608ec58c8229165e2c5416581e3246a253459080e7064a1b640be8f0502ae0d3c3b48792881738c41cd823b163208a45978b1503c61394205894d1642039c1928f050ff5102e0608e2e845308a484c430582fe2b92154cb150476093e0be8b188453030400c807503af2c5457281d705522c520ebc17f163207f459181ff165a07e458b80d303ae0a9415190990c6e0e6c5978c7b09ce0cc43c98fb51056038c20541d7963207f459181f91c722c5c16580d501a603340638ac9159608f41278245049a2c6c58f83ed07b22364114891503ae1e9c3a3830505da45cc3e242a995ca0b2c070817b05522cbc84c8245163600d4034876f0f160b340f18203003e38e40a942a995ca05ec07082cb03c61fac1548e670002000c01a87d116360c9419582cd1642360c58f4e6782f60b2c15480e103c63e5c03480071ccd3e5e8aa80550596078c07082a91a26317458b833104062c8a782ce31029615540698ec5164e155c596820b164642c42368b1b048a48cc84c8f969d8b03540608f0500e938c606080d31d890b2e06991b71c6244941654e31855a46dc7188b1501820584038804305970b2c58d4e31a41238c48db5209855a034c1518019018201d48db4e319c620a7c0a5894d23cf0b445904e31855a03040698e30a36f0b545725099a13246dc59351db8412082c0ff8b15059a2c628dbcc1b018247749145155830a2c640fd8c6d82fe2c523f5c4e509ce13845938571965a468c594440b98da2c82053c2ad014e07f4101820b16322c5c596857100fa05ec3be8ae4814f0ab40f18b230662029c11d82db16322c840be86d901ce0e7c1a787cd0f92320c3f58c7b08122c5c3a59154814f2c8c1568ae5081601f40008007014e2c5c0fc8b1902f601a4691c76f0f16369a205cae502fe2b945918331059a2c640fc81ff162e2cb4273840b006a2c6c16b8fb501c62c82205c1ff165a1d2c27381f91c722c5c19882ad00ae078c06a80c118ba038c0728b2116560e7c6d387930fe2102c6778b1f07ae093486f835b1a3915c6101820b162e2cb403e877d15ca3a2c2b88d23236d1df627382db16420c9436c80e724123a922b8c20b165a139c1018b1700fa38e40f180d501a62b940708e8b217a1df459342a98736030406982a322b20aa41228b1f163601fc1958cf31a4615c45724cf3873e2c8a3fdc7fb190a01fc0058b1f08ea18dc73442cd95ca0b54591839f059a2cbc57280e103c633cc58d80351a2601a458b876f040a1e2c59691e70aaa155c8f48b2699e70b345978ae519e6497a8aac20516590b3657280e1059a2c5c1028e8b05aa)))) (q (q (q (ReplayFast.packedGroup 6 0x34bc0a84155962a00ac3268d0f0a76055408d482d87020cb4015833106522cbc58f864d0d021fee8528d0e8f8b0f5c3e0839b065a02d408183ab162a1f14572823b163205f40a8878d0f2e1fec27c84f7165e2cb41958ea9163e0fac58b47fb865a00ac0118201165e193423f47dd803a008c07c8c988f8b1f0419683ab070200ac011801f09322cac32184eb163e0fac08d853b08f91f0624d832d063a00a41558e3f1b691ece2468b268f3b2c9c2778c608ecb1914810432d963a0cb41938b23163e0f8458e83211642007c011831d0eca4954572832d164600743258b2b064e2c7c1978b2f00561a0420d8ddd070242943618d0f07151d9658e832d16460c7400f876508420c9c58f832d07c22c8a3b2c32f0d922cba325c32f165e007c2778d008c87300c1938b1c8b8f1d64381868688e70cbc2ab86411d4d11c602b805924722c52218c4db09ca13845958b271652022442d41d780ca075c080440b82f6079c08180031c72494466d438b891e2c9a1b2c4db06623252166c4f9003e0ce445c9254856b0c8407381e7047e0a3463382b5165a13647528edb0597020458f868316510ad66a79270801f2c7411f8b271d721eec3df8c6718321ffc00782b5165a155c91b42b5963a2c9c11f8eb90f76306465684e5065e05d402c823b1632099459580e5031e48ec58a8c950742264a007c4e5065e19040ba805904762c6423a800b001e0ad459682651656039491d8784856b05d4777923685670ce465c42b1831a3292154c2db0ca90a3e03f82ff17c9099627680f90c0a14841308b2700ba007c45c80d904ca2cbc31c828f164233dc1ab8b1d0caa0afc4b3428f84ca13b407c86050a420d1c373426580ba13b407c801f11720364302852104762c6491d8261164e0d0c19f8c0f163a2c7c2fa80b10c7a326c2aa856924b22c52130c26108662c949378261087610cc267911e84c313dc6a64201803e0c741929255164103361d18f1f230d02c615a82bb16362ffc590407398ce3a8200fc1e3003e2c740398b2b01ca0984572823b163202c459682090416081458a8b23162e38e419683a300fa03343e884ff198903360588b2d04c22b940668b2701aa03040ba8c7900363532058c26115ca01cc59580c1016205d463c804524e102c60398b2b04c22b9411d8b190bf61364072801f163a01640f180b1162a081c1008b23162e0cb403e8764816301cc59584d904c22b9411d8b1901ca0334593801f163a0354132820316460cb41d180b10c6e120c2338555165202046424265803e2c741308ae504ca0c845908bff163608fc58b8073165608ec58c85fb09b2033459381e301aa0e846ac82b10f261e54633882d051e18dc24184670aaa2ca42ca85c684cb2c5c03e8e3900e62cac26c80e5003e2c740f183a10fa10986039825d89322caa058c01f163a01cc59580e50162078c19680cd164e0e8c76a8c7d0aaa0ab476240b180e62cac07280cd164e007c58e80d5010201f40588b29162e10ec1008203162a2c8c76a855508f9039607280e9014d03366308073803e2c7415f826104ba2c840668ae5003e2c7406a80c117fe2c6c78e823f1646081c58a83a105160a3c1c5832f0c6e0aa45938b2f0036120c37180730a4109860668ae504762c6400f8b1d03c603543dd8c190fba1fbc1328b1502fa09846ac83a1165a2c5c0a881570406040c2aa855716460ecc593832d080e120c5f5840907a60f5c016843d0e960e241c38649165d099600f8b1d040e2c8c1968201162e0334572825d16422ffc58d823f0f761fbc3db87b303c60304069818f17de31e41ce8c8b239a00640188407163e40f4132425d819a2b9411d8b1901ce007c58e82bb03c6035406082b30a4217e4165817504ba0b341b28b2304421eb43ed839d2312198c1ea436582ea17e411d8b1901ce007c58e820704062c5471c91b8859b05d411d8b1901ce078c8b787ba8597035406082b322da007c58e8321057603345728bef18f233948e68635003600c458d823f05520a343db87b304ca0bfc58f84cf0d061a1459790010db22aea154c6370c7a0aa2159c6d304b90aa65f88b2684bb007c58e80cd15ca0aec154825d068e0b82154c23b1632039c00f8b1d0642078c0608ce502ea0d3c3e68c83195a063c58a83a1245e0542130c20b0c962c8a12ec01f163a0c8415d80cd15ca078c060841f00f201d46b38b2502ea006c58d823f09122c9c5f5818f17e2155458a863724b20a32066c01f163a0b0406680e1163207ec0fc81fd162a2c5c59183a322aa097466a8793183200146338773055218dc8c3419d8dc61482066d25f22aa0b2c5948081003e2c74160819d165a09840f180d5019a031c6b08b2f059a125c1598069164a2c6c01880051ac610cc5fc87350ac218dc321870f195e3afc1c183271642392458f42cd8102007c58e876f0ee21e2c72c8b23040e080c58a8d59162d0b2e7d18c1108ce1314815857f0c362f5a130c01f163a0b0406a80c1015a1fac597819d165a138c26f8b271652125c2338b25098a1ac428e419d803e2c740f18209041607fc58a8b231e5e2c6200fc01f033a2c6411d81fb18da2b920ebc49709222c94593864d17f1067600f81d703c6083c0ce8ae505b605f45908b1501ce081c100820916462c5c596807d04c22cac26c85fb0dbe3ee430688b484c3) (ReplayFast.packedGroup 6 0x85416e8909001e2c6a2bcc2bb16420af49028ae48857044458b842b03e207945968b1909ee13b49188b268857005c21584f109d22c9c59580c5091e2b940c78c788857044458b807d02aa134c1548b1d00b21e1c402846916522cbc269807d02aa01643c388050f0a20ac6f7842b0b2a2cb427b84ed164e2cac320842d0d52140c24e442b89a600ac00b84a1093e10ac25a8463164911a626984f909f613d45938b2d0af22ca20d3c2a9163a01640888b1700fa05540f781a7065a11a426984f909f613d43c38b27165a2ca440285798b2a2f62234c1a7065a044458b81ef05522c7403e811502260554011801f08d218dc3248b270af61fec58f85790d062cb459484e30b2a48823fdc15504860f6464d87cf8f6e1f1664e82f08af7007c15d82c11642495457245798d021a0c38785ad0af111a6011801d003e03640d3832d02222c5c1548b1d022a044c015878308d21f3c59444698056069c23485c9164e0cb40888b1700fa05540f782a9163a016408981150046007400f80d90f061e1c402842d00b2007c25085930af21c3c34087c48af31d4c2bc85f688d3069c1968111162e01f40aa81ef05522c7402c802b02260454011801d003e03643c18787100a11a43cc8103165a1fec59485951d520f6458f86810e1e12842168b270af6343a3fdcb170f9f016434187c599662c7a3c1c783165a138c26f8b271652343c33f91ec8f07007c2e48b2709ae2cac3c184dd16511e0e3c185170cfe1acc38785790be917262bb8d0e88d3069c1968111162e07bc1548b1d00b201f408a811302aa00ac05d85c9165a11a426b84d5164e2ca42bb864922ad11a60158113022a069c0888b1703de01f40aa82a9163a016419680bb0046007400f84d301b2172459687cf0f762cac3c780f916422b9415c834f0da611a459384dd16521e0c31b8c9b0d062c7a3c1c6d10cfe1d4c38745c989c62c9c234c6491b190cb600e8023003e036c07280d909de2caa0d3c111162e07bc1548b1d02aa040c00e8023003e2cbc19680db01ca036459584eb09da2c9c59686410e96069c421914e834f039459584ed165a13a45948595015a1e6441481a70b92071c2fc82191e762c62196cb2f02222c5c0f782a9163a016403e8155065a11a43c28c9518ce1fe43e285550ada2c9c320847500221e0a3e2c111162e01f40aa81ef05522c7402c84690f0a20ac01587c5165a1fec3208481164d1fee3a58155229d1f161548b1d00b2044458b807d02aa07bc234878518ce00ac6c58b270c820e7406e8f2705760af458d8b210c9f2ffc57244698226044427384e509c22cb45938b29184e455a196cb2f05522c7402c81110056007c19687350e5e1cdc0b8846909b613945958beb164d11a631b8b2f162e07bc03e81550f0a02ec41587af0d5e1d2c596919502ea07bc00e8023003e03642fa85f9045e088458c432d822a044c30d870e8657044c088802b09ce136c2728b2d16562c9c6138bea8553045408982a907621c3c30d832b164e0aa41d58b2302ce0ec40888b17022a0074011801f065a036c07280d9165613a427784ed165216bc5978b2d0ec216543a58aa915110cb601482a506562c9c02d8111162e0aa41d58b2303de044c08a83b10e1e0e6c03e8155065a2cbc2348b2b09ae1e143f88d2b0d022c7a234c111162e0aa41cd83ab16460cac5938029054a0cb4597815d02ce0074011801f1b9e13bc58c80d901f22b940c2887a865b0ab402d81ef00fa055400e80230052007c27287850fe21da42468b2b065a036472180ff16322c846908db705fa34ac1eb82fb163d0cb659581ef02aa13b463a8b2c8657044458b82a907562c8c0f78113022a0ec43878167073601f40aa802b0c8e343c8ab8485165e2ca426984eb09ee2cac59685af0ec203942ca874b11a631ba154c115022600a415582a9164e0c1e323864f0e1d0aa608a811300520aac1518111162e05543b28c1b165e139402d8469055a01f411d82a916322c840f280e70f0a1da4176415580460c7400e801f06562cbc014832d060e0aac36280d902aa2c9c321c48d096f2cac07c8c1a860f0cac5978155164e0cb40818023003e0e6c1c083070c6e191436186c50eca429408a853f162a17dc596877716521a0c58f848d0c862caa183c38107360cac5978155164e0cb405c831d0056005c00e802300520a943e28b21063e0c8c58f8b230d021a0c1d583ad0e1e2ca458a8bdd023210b458b849115ca08ec16c8b1916363724912878d10020c1c232849d096e2caa3e2c01f05b62b9424c88dd16550cae0aa8b27065a0c74014869d064a2c841958db5054a1f0616d8c1a86570cc45918155065a0c74014801f06560aac8ce842286570cac58f8685064a2c841988b230d3a055419680ab063a00a41cd838107560eb43878b1502322c5c32882a512ee0ab416d8b1b15ca00d40bf8d1282ab0cb40aa8b290f8a2cbc19887c116451f1601580291c7e193433f83810ff51f06011831d003a007c0aa8b2909e20364196802b002e00a4195832504022c7c59086851ca61f0415582a30c9e0d6417d8f5b07de428c0cc83c08f83055459484f106562c7c342802b070246c20aac32d016a02ac18e81030052126c3e0839b070220b459183ab0f8a2c540aa8b2f06560c9458f8b211c922c6c6da82a5129a0ab4572817f006a)) (q (ReplayFast.packedGroup 6 0x30641548d45165a13ec32180d8851f402c5ab86510e12046a0a9c2b102a60aa4591415382262c5402b815306961abc58e85cb162e07b40aa807d051e1e14415864d165e18dc00f8648851f0a3c1a586af163a0a6c00e8023003e036c07280d90e7b13ac59545cb822e0464183430582260e8458a428f8562044c58a828f060916be19b833d16422c7c07182b91db50a3e1478ae502a60d2c158839b02262c5402b80290c9a330c8ac82a3165e2c8458f83410db2038c1698b2303e6398c3b4915e851f0ac40898b1519e6044c58a823b1632079c0a9834b05620e6c02b8155003e16bc15685cb0fba2cac07286af163a193416c82db165e2c6c59086d704c20a3c62f8b1f00fa448c58b46af82262c541d082b08b9718dc061833705360cf45908b1d163e038c93645af85620e6c0898b15002e00a403a80c305460c120a9c2b102262c54679815315ca134c015801d0046007c2d780d9068a49a45978beb24b916be07c826116561364596415382262c542d7817f02a516be26982b10736008c014801f0b5e030c16982c1164233dc58e45af855a0a8c1608b1c82a702b405b84d3069618dc0898b1502aa040c015847d0aaa054c60c8f75163a165632684858fd62cba215cb231c762c7a1d7c113162a0074011801f075d0d2e015834b08fd0ebe6b880ff164633dc1d18b1c86970ac41cd8113162a00a406b82ab060b0e8458e42b1856213dc5968113162a134c0fa84eb16560394081815509e22ca404087d102ea031400b8c7906090ac60898b1502aa00ac00b801f08fa11fc2aa863706962cac1588ae504761f7407c8b1900ea31e40f382ad053605d46af8b1c85630ac4590802b08fa14ec2aa847f02262c540818565165a07d40ac8c1902fe038c31b8113162a05548c18b1d060e193408b8b2f162e139c573434b805611f493380e5005611fc31b847d0a7615540898b1502aa040c0fa84d9194e01f40048b17163a045c18342b182262c54081802b05620cd419b8333163a2c8c58f847d08fe155431b8e9f058f1e4475042b18046007c42d9255241a2caa154c11324e907be27b84f1165a165459441a78f361fc46cf4113834e044c597833916420d0c58e82b7068a2c8c19f8b1f1af6069c0898b2f06862c740888b17068a2c8c19f8b1f07b2090c0aa87ce8227069c0898b21066e0ccc19a8b23163e2c740f787b7055218dc1ce8ea0855307bc3db81a702262c8419a8b1d066e2c8c1998b1f05522c9c1ce88628553069c06b8d1e83df044458b81a702262c8419b8b2306662c7c1ec8335163a090c0aa87c48227069c06b8115022600ac01482a9163a07bc59382b1060e12140b382a6856307bc59382a9163a069c06b802b053611fa0f7c2b115ca0b3c02a8111162e038c0f7807d02aa13943c2876901c60bb2158c111162e069c1548b1d06822c8c19d8b1f07b2044c1f680c3002e35f4071834b16360b644ab42a9834e030c00b82a9055a0ae416342a981c607bc0d380d702222c5c03e815500560aa459684e705622b941958b270f56038c76d8b1f067a0374591432b81c619047688b1b091a487459542b183de01640888b1700fa055464a87f90f0a319c00f82b1164e190475c8c7d002200141cd847518ba15540ba81708563069c06b801f056215b43bc42b18056057c23e42a980560aa426d84e516561e0c59342a981c607bc1548b2303de044458b807d034e035c0158d55164e190406e42a981c6484a0f7c1a701ae030c0888b17003a008c00f80b703e207940f78b2d16322c8c606823b1ca60d045978ae516422c7415c82a9164e123c1588b2a8553007c69c41a782222c5c015842b0b962c9c0d381f11aaa2cb20d3c023003a007c21580d906562c6472183af165e1cf459084db0b5e036c0d38b2305522c740888b1700fa1d54907432b875e2cbc19586ae8f0715dc5f547558b962c9c215802b0f551abe0888b1703ca10ac2e58b2700561eac1548b1d00b2044458b807d02aa008c00e801f0856036406d87851056172c59383af165e069c5918649a3fe1aa22e5c3af165e16bc011801d003e10ac06c80db034e2c8c1548b1d00b2044458b807d02aa040c32084e510862c640f280bb0f0a20b463e87fd195e1e644158b2d0736004423a86af0b821d2491681a8875f16bc011801d003e10ac06c80db034e2c8c1548b1d00b2044458b807d022a044c0aa802b0b9621ec5948649075e1e0c387868108462c7c1cd81670486340c3db8cad193a200464a82f103461fea1d7c01f034e0ebc5914649803e044c08a81a7164621ec59485cb0c6e19243aa8b2690f719fc1d7870e8eab16bc011801d003e10ac06c80db034e2c8c1548b1d02222c5c0aa810309ba1d54596882d03ca2c64421d22b1c8520b603e8c7d0736481a3aac05900fa07c463e80bb07361e6421283d71d51172e011801d003e10ac06c80db034e2c8c1548b1d00b2044458b807d022a044c0aa802b0e921d543ab870f165a07c433f8b2909be165405d8787105220142e585550ff7186c2508d0f085a2c9a2d7c02308560aa42bd8b1c875f1d541d78422885710ac1548b1d0222045400f80e5065a2cac27684e90b5e15e43fd8ae501c20ac458c47fb962e039459584e9165213b4596859509d62cbc11d81e10caa08ec58c80e716422c740728b2b09d62c9c320893b12fa) (ReplayFast.packedGroup 6 0x340c15682b900e22b92119c153164e055432082bb0521053e05d8b1d02a62c9c0898b1500ae055419c8333165e2c7c320807f050e3a8205dc00b165a02ec19d8b1f00fe055419a8b2101c6044c58a805706822c8c0f98787100a0a3c41b87a90f0a1fc406b8103003e08cc58c81a703e615542f785f70bf21d24110814f08110a3e0088b1702a62c9c2c985a51e1a2ca2119c0bb06762c7c03f8155066a2c840718113162a015c1a08b2303e61e1c40280d700162cb40088b1702a62c9c11985550c0e0a3c60482b19652164c786423384762b9405d83351642038c0898b1506822c8c0f9833b163e01fc1a180d70186002c5968011162e054c59381550206007c63f81750466181c24781b1165636ac5fa40bb82a62c9c24680ba855313ec3ab8e60851f13cc8d940bb80162cb40a98b27003a008c00f8b2b09da0d2a053c01d0046007c06d80e501b213b4595400b82a62c9c01480a7163a02ec1a0800b07360a8c14780e30f822c82147c011162e16c405d800b073600a40538b1d06820aac08c81170eca06bc58f807f0c6e044c58a81f502a62c9c2ab805702aa040c00e8c7f0f0e12343ff8b2b10c22ca40be8c87163106be74a8cbe8017029c58e80bb0682044c58a81f502a62c9c2ab8011162e046408b8155020600a46a287950ffe06bc653807f0102002c58f8b2908ea18dc1558685075a1c3a0d7c153164e0cb40d740bb814e2c740a98b27003a008c00f8b23055202ec06d80e501c62cac59082b3066a06be5978639051d02ee5918153164e040c0898b15055235143ca87ff1906029c58e81f50aae004458b811700ae05540148ca7248e002c58f8475067618dc0d282ab165e0edc6ff87330e962342053c305014e2c840a98b2701762cbc32081af02262c540fa855702aa040c1478009194d06be0a98b2702262c540818333066e2c7c59183a3058e351205dc0a71642044c58a81f502a62c9c2ab8011162e0554081801f06720cb40d28c7f194e02ec0ba839b07462c6459180fb083606bc11840bb814e2c8419c832d02262c540fa8153164e155c0aa8103034d029e0898b1503ea054c593855702aa040c07180a715ca08ec58c80bb165e06940d3c17d18fd069603f82ca8177038c0898b1503ea054c593855702aa190415d8066814f038c0898b1502aa07d468a40678ffa454c23a401182a62c9c0898b1500ae055403e81ed01762c742348b210562038c31b8067165a155c27190bd0f0e05d43ff8475002210a46578b25055a0ae475b8ae480cf0694591802308d22c840d3801d003e0cac06c8067165e02ec58e811302a62c9c58a8757014e135c90b8e4315ca2c6490a8856814f019c59781a516461d5c01184691642069c00e801f01c60cac06c8113162a07b403e819b00ae0554081802b002e1dfc3cb80a7073610941eb83830352046c2c9853b20b9029e2348b2101c6029a0d2c469164202ec58e8113162a0e8c0d2446980ce2cbc05d8b1d02262c540f681550046007c19c832d0656495468a8ae48657019c59781530f390ac60898b1501762c741d08b21034e02ec58e8153164e044c58a801d0046007c0d28b230562134c26b921701b2390c572885716310ac659081a51646038c0338b2f02262c540f6807d02a62c9c0aa8103003e329c2aa8557165a356c92186ec834b069c0718067165e02ec58e8113162a07b403e8153164e015c0aa801d0046007c158877f0f0a21a40d288010fe215542ab8b1f165a11a406c8683165210b4250859320ba1d2420442b182a62c9c0898b15003a008c00f84d309ae036459580f91c862b947708b18834f038c0338b2f01762c740898b1503da054c5938103003e0d1419f8b23163e0e8c1ec81a7034a06a427184d70b262cb459586cb0c0a32da033c0bb163a044c58a81ed00fa054c59381550c82139415884731642038c195806715ca0e8c2d78b2288e70ac406b8153164e02ec58e864102262c540f68103003e0ccc19b8b1f1646090c93583d9074611cc2aa886300ce2cb43db80e50f2e2cac78081a88563054c59380bb163a19040898b1505620e8414742b182262c5405d8b1d0742019e0a98b2709ca044c58a81ed02aa01f402b878518ce02ec58e864102061f4463e8293057608fc5908b1b00ce193a147c153164e044c58a8103003a008c00f80db01ca036459584ed09d22cb43bb8b288177054c5938113162a040c00e80230052007c14780bb01b603940718b2b16420cd467b82b30f1e0aac2748b2f165a0e6c59486390eed02ee1588113162a02ec19d8341066a2c7c5918b21073e069205dc07d02262c540f6815500ae066c14782b1017630640a98b27020600a400f82ab07360e042468ca71a8a046c5958555165a14fc27685cb8c0a17ba25bc757076d0ac60a98b27003a008c00f84d309ca138c26b8b2f165a2cac1a18dcf0f1e036407c81d715c9029e0898b1503da01f40aa81030fa21d8c0be80a6851f066c0898153051e12dc59582b10682054c593801d0046007c277834a896f054c3d941a582a62c9c0898b1500fa07b40818155194e155c59687d102ea015c3bf8797034a0f640e38db31a362c62158cb230336054c5938113003a008c00f828f06860ac426984d7069712dc06c42b18226054c0cd828f06860cb458a81ed00fa2c9c02b815502060074011801f0176))) (q (q (ReplayFast.packedGroup 6 0x1f2c3e488010fea20dc35681eb03ca1d245968b1717e63bf415840cd81c6069459180cd05b211b458d40cd96460e7c11d8b1903ce052c1568b1d076618f445280dd08d603320d2c23b1632079c0048b2b01f2038c1a382ad00ba007c90f81a5163a0b84325863d074248749208c7c834b007c02e80f9243e0ab445c823b16320d043c080d9165a13bc3be8b2e80130ab411d8b1900122c740d28b1503ce05f43d986df01c608ec58c820f04421eb43d88c830ed2457c61e835105da2c7c59182fd165e09345f08e23244a2c5a107c23b163217ec1308b2c834b063c0d287b2835f317c59740098016007c0048b15091a3af459340b381c60d3a004c7b304762c640f3832100b21b7c07182ad001221bc26a84d90ae100260408b2909e210ec03e8b1700fe2c7c059823b1632079c19080e31172017400591a31822119c60e85550ac218dc75980091daa2c6c1cd8b23056a06ba0ebc0e30441069e11d926316310696005801f033f15b40b64159803e054c67b415587ae36da032cb1f1642067c59181d7034e2c840cf8b23030a4644107839b01c60154032800b003e0564924829d02aa23ac47c83d9162e06f40e3821b0f5a1ec43ed8769034a0f520ebcb23163e021458b8fbf1155067e18f807f030a4644107839b01c6019400583ab075a0e940cf8b1503321d8c0eb923d10f20a7444641d789a60e6c00f876f0ee61e2c3d7815102ae088420585550bf216ec20885f5165906c614e8b21030a083c03281b103ae2c8c1d5819911f1075e14e8b21036222f4043829505320b3c0c29191041e01540328323034e0bec47c82fd0332324c64041b1810e0a5414c82cf030a0e6c0cf8b230646069c17d82fd1a421f343ed866707a9069e0c291910736038c00583d706fa36dc3f687f10ee2323491e83b11629067e16781852322083c1cd80e300ca002c1d583ad074a2c540cc8c8d0ed21f7c1ea81a5163e067c91e876f0ee61e2c3d78c7b19523c0c58b41a581c6198c8af415996420b3c107839b01c60154032800b003e492446d8155992606620a9c0ff04b9053e5fc8b248227185431940e195ca497c57280e316420cd458e82c106722cbc31d8333163e326c3dd88290fde0cdc59180e11632044c0c6800b003e05b40b585550aee0e6c596874b19de21ac64883d70b2601ca089cb1501c62c8419a8b1d05820ce4597863b066e2c8c0728b2b015205fc0668555092e3c4459240bb8176122c59340bb866a0a8c1d5801f129a22e457280b990b60972056c3371865029e8fd8e5680e7071458b406781fe0aca02bcae5015a02dc05c80671172007c02b83390f1d019e030925a80af2c645728b210022134c00f80d900ae075c58e4057815a02dc05c8d1480230d0c1a28b1d1dc22c8a005c153164e004458b81170232002c27284e309ba135c5978b2d16522cac33f870f0ea6181477e400b80222c5c0898b1502aa040c00e8023003e002c596805700e6019c59781a509f603640538b2b1c86344407c8b1916422b940bd8ef8814f01cc0058b2d00ce2cbc0d280a700ae044c58a8155020602ec58c81e7034d019e0058b2d00e6029c02b8011162e054c5938113162a05540818017003a008c00f814f164234445958067055a056458c81e7091e2b9492a80f709e601c45948175010231fa0acc07300162cb400e8011162e053c5908d11165602ee0a9922b164d019e039800b165a00740088b17029e2c846888b2b02a62c9c05d8b1d0c82029c02b8113162a055403381e724562c620a7c153164e02ec58e864100162cb403980a700ae044c58a8155003a008c15d806703ce06c458c407380ae02ec58e8153164e044c58a8155029e01cc1198b2f0c823b545918337067a2c8458f82bb091a326c59587bf0ffe397c8fe8b2917da2c92039c0d700ae02ec58e800b165a054c5938113162a040c05480e501c62cac59083af06720ccc0ac8b2f163e1e4c32080728467015c05d8b1d02262c540aa8103068a0cfc5918b1f03e60e8c684414f80ae02ec58e800b165a004458b8113162a055408185a5165202040a78233165e0d1459181f319e108ce0088b1700162cb42d28b290b26015c05d8b1d02a62c9c32087f6829f035c02b800b165a044c58a8103015203940718b2b16420ebc0ac878d10020a3a02bc0bb163a002c5968153164e007c2aa805701ca038c0538b2b1642035c30283af06720ccc2f78b2f163e19047508b91051d015e0a98b2702262c542aa800b165a004458b801d0046015c0f38b19029e06c66dc9230829f181c06180d7181206c4760405782262c5405d8b1d0742053c5918113162a15540058b2d02aa040c02b8b2f034a0aa412787d0829f054c5938113162a155405d8b1d00162cb41d1814f00ae2cbc0d284fb0c7a055405d8b1d004615ec63e4057829e02ec58e800b165a004458b8153164e044c58a805702aa040c00e8641046632543e88c7d195a05d415d8293164208fc6888b1b1656123c6128ae48467054c59380bb163a190434e800b165a004458b801d0046007c03f8081117a2c7c59484f30b4a036482e86851ecd053e05d8b1d00162cb40088b1702a62c9c00f80d7029e01fc0408b1f16520cfc2d28b2f0bee1a143208f671179053e0a78b21018602ec58e8113162a015c0aa8103002e32543e88cad02ea08cc597833f163e) (ReplayFast.packedGroup 6 0x2c00f819f01722c9c005801f192615b40b9414d8736002c00f8175029a0d320aac18d02d903967148b2c819b033419d8b1f06862cbc00780e300122b9416986d901ca0bbc58d40e5848a002457280cd019201840058497164a0144070c02f0866497a066c0cd01722c9a066c0b11656018400f84eb1172036205cc009183502c6004920c801f003c59040a986663b3a03ccccb1631003e0048ae5003e22e40078079163a01840ac80a9164e18e4597806704b902a60048ae509321cf203cc00f1172007c31d863d165e2c9c19c9038801f003c0048ae500c6497a007c00915ca0b540078b2f1172002400f80a901622c7432a807919fe036458f80e1066e01fc64d8b23195a00245728497164a353c3f58e59165902c60048ae50162497a059c17502d502c60048ae5066a22e400f80b88157314c15240a980122b9403c925f0012480c572407991720024572801f01ae124405c8b26801f22e40048ae5003e019c19c8b2b01b213e41c54009801e2c9c004807901522caa03cc00f0f6501668518b22801f01e40078b2f00b203e459584f9015611fa03cc00f165e0b34590805901f22cac45c805d001618dc3268b1d06420aec03c87cd195a0a3411e823f1636010c01780ab886649c203cc00f165e0b34590864d163a0aec190805901f22cac36f80b280b3003c59782cd164213e400488b904762c6402e801f01b20c741a1833f068a2c7458f8b230576090c02c8637051a32b43e68f2924e5016611d8b19001e2cbc1a28b2303d20cfc58f807f059a2c841a18b1d0576016418e80e3001201e459586df187a1f343e48cad106e340c26a84d907462ca45968b1508761722007c00f0c722c9c31d8b1d0c6e002405580c3246a0a92055c009001e18dc31c8b270c762c7403a8e3323c901e607c8ee4801f01e4595800f164e0024054c41f245101e63d9800f8012003c06284eb16564774938400f801e479c00788b9003e03dc67b80b11639003e45c801f001e2c7403c8b2101ee33da03cc009001e2c7491a823b163202a459680ab164607a403c8b2b09b6033203cc00901f201e40ba8264819b1b641a3869d00122cac3748899112e317a055c6d9068e1a7400488b904762c641a0878105462cac374919108e2136c05540a98db20d1c45c82010d3a002411d8b1900ba007c27381eb01522c8c1a080d9054603e42388b2b0dd202ae44c8c5e8153139c3a58c3d0d5a1fd43e4400f9172080411d8b19001e2cb40f580ab1646033459080e30db202a461e40cd801e2cb40558b230e9622e4100805d003e03dc67f8b1f19361efc3f9914e8157139c45c823b1632007c90d8b21066e4952007c8b9040208ec58c801f001e02dc0f481e516462c5c8ff9210801f22e4100800f1642038c36c80b30153016445c805d00161f343e48cad1b7a0a3475d8b29047a2c6c21d8043005d003e45c820100ba007c07b8cff24aa2c7c19b8b23073a326c3dd87ef0f6e200407b80090016007c3dc8407162e0f5c0e285930b4a2ca427092230941002645c805d003e0ab40048b2105ba03dc16d8b1b163a033405580a901ca2cac0338b2f0c763aec3dd87ef001e13ac42d833706ae1484591839d08121d2c3028b2c801f0ab40048b2105ba2c6c16d8b1d003e22e402e80cd01ca2cac0338b2f0c763aec3dd87ef015202ac07b800b001e33fc92a8b1f066e2c8c1ce87b9080e102458b83d70e96071459685a50d15003e59382ad00122c8416e8b1b05b62c7400f88b900ba03340728b2b00ce2cbc31d8ebb0f7e1ffc00584e909da2ca45968e5f10c2155458a800f02d903360048b2105b62c7402e80cd0c960cbc5958b2f059a1eca066c8b9003e0024590805d019a2cbc03382cd0f662caa066c8b9003e002459080cd24aa134c16d8b1d00b20b7458d82ad04762c6431d8ebb195a05549318c9482ab2c7431d869d010222f459484f10ca903360048b2105b62c74156823b16320c7419c833706662cbc5918b1f0c7607a43f58eda80130ab445c805d003e038c0048b2b01f2033427580d9063a055459781a505b22c7402c863b034e09841768b2d0f9a1da42738cad1b7e1e120d2c155165e1b6445c805d00122cac07c801f019a13ac06c80e3055a2c6c0d28b1d22420bbc58f41a58db20c74071823b163218ec11f828d184632b417f87cd163e30f419e8b2282ab22e402e8009165603e400f80cd09d603641a3834305c208ec58c88b900ba002459580f9003e033427580d9068a2c8c0f48343163a0cfc58f8243063a0ab40058ce502ea0e74645828b18e62c5c3dd81c70fde03760aa81bc819b002459580f901c60ab445c823b16320174005801f164e037406681a5165e13bc06c8343067e0d1458e8b1f164601fc1218c9b03d23afc3dd84dd09c61ebc5948b2d043e071c77d8c8b162d06960668b2700122cac156823b16321b64192922917de05d41328b2d03d602cc8c281d6819b00245958b2701ba17e4066817517de48a206ec0f91172017400f863d0c722c7459783431971033659380cd162a002459580f9055a22e402e801f034a037403f8081117a2c7c59484e901b2448419f8654834b138c1328b2c81bb08ec58c80dd16460c8c02d80f901c6492c3e480b305da1b4c7fa8b2e81bb016c07c80e3117208ec58c805d003e487c6938b2f0c721b6419284e50166)) (q (ReplayFast.packedGroup 6 0x141698b20800b003c061801f01fe10c45958b2f09ae19345934001801e02fc05e800915ca002c0008005163a001c156800d074a0eb416782c916422c6c12280b301762c92006c2ad00122b9462d8ae8800f004458a800915ca05fc003800c8063090411c400d8002001458e800d001e036c0048ae500aa31740188037006a0384592400d801601fc03e8b1f162e0934053400580122b940088b1502fe15e4000800d000a001e0078011162a079c58c8e4303ea2cb40048ae5092a2c949158d4f164d00160038b210af2004458a800f01b603140048ae500aa325462e8edd195a00142aa828d08de18dc114400d80222c5400780db00122b9403f807d015e2c7c58b8ef70f79001e0088b15001e036c0048ae501f62c640f38d148003004458a800f01b600245728b2303e6000459080fb163205ec0038b1d05821962003c011162a0024572800f00022c8407d8b1902f601cc59180db18b22c6c01a800d18d201a40038d22801b00245728c5915d10006039800915ca000416282b901722c6c1228b1c8003003c06d800915ca01540088b15164607cc0008c95195a320c41b87a90ede01cc0628079164a02c458e83a318fa03740668637001a123c74f8b270aaa3502058c07300222c5459181f300122b9402a800f01b6000441b876f00f22c940588031006a038658d8245001e02fc05e800915ca002c07040b180222c5459181f300122b9402a800f01b60004647407980122b9401b8078800301cc5918011162a003c05f800915ca002c03f80810002001c58f8b2901622c6c123912d164a02e403c876f0f1605fc6d340dd87460a2a05cc00f0186002457282ad05720a8c58e4079801e036c0048ae50016007c24a80691c8601e2058cb2300122b940088b1502fe0024572800700222c540f9800f01b60e7c071407380222c5459181f3001e036c05f800915ca002c1cd8073163a02e403f8081000e2c7c594824d01ba2c948968b1b01622cac72180ff16322c840bd80e382a231ac8b840dd801e002457280dd164203fc24a8b2a81bb02e403e8b17000e0e6c0088b1503e6003c0048ae50016007c2498e43163205ec0a88cc70f26071c3f880dc819b004458a81f3001e036c0048ae500aa002c00f8b2b1c8603fc58c8b21197a36cc58b9253195102e60088b1503e60024572839b00b21d8c59040b3848a38da039c01105120eca02cc00f0012054c572401180220024572925f0016007c00780c500122b940aa8d6300b2493408040598016007c0b6817502e6003c06d80c5017e002457280ff0f6a2c845f58b691a020c8c30e873700b22c72007c00b003e02e4593800f00e613dc59681eb03ea2c6458a80b302a901ce0598073165602e45938009248a2b92059c00f01722c9c0088b1503ea499a008c0b90ada2c9a007c07316560024572923f01662c7c04380731656004405c8b2700c6003c0668b1d0642002457280e300aa007c219814d192a020459484f11c760364591833f029e03ac608414f81722c9c0408b2909e217c20a6c0b3163e021c0398b2b01722c9c031800f003e053423f8e3b01b211f4591833f01d50536656800915ca015400780e30022033458e832101722c9c2788b2901021dfc3cb82b901ae02cc58f801f029a2c8c0a78749084637741cd83d707d60a2c58b800d03de06a20a7c00f019a2c7419080e300122b9402a801101722c9c2788b2901021e1c3f98073165613e459786db0d55053600780cd163a0c84071800915ca015405c8b2709e22ca427b8b2d1cb61f240398b2b09f22cbc36d8eaa816701cc595801101722c9c00780cd163a0c840048ae50572038c02a807f1db618dc24a8b25086636340d74073802202e45938063001e033458e832100122b9415c80e3003e13ac03988b901b20cfc58f80b31db618dc24b814e816701cc05c8b2700c613ac00f88b901b20d140cf407381722c9c275806300122b9400780cd163a0ae4071801f0166067c71d8b1f00e618dc5fc8b25006e05644018771195a01a40a68d0282b302e459384eb00e618dc23f842716d205645948b2f003e02cc008800b1e7e12742c984b51aa6068c59681eb03e22c6458b81db037d068e2bb8609168501ce0ac8b29165e02e459384eb003e018c059819f1c762c7c0668b1d04860044007832100122b9415c800b19361edc3df8c9d10021fcc17886a907ae1b4c28e84b5093e164c0d1807281670564594808101722c9c275801100c6003c0668b1d0642002457282b901c6007c0d28edb016610aa0d2c00f019a2c7419080e302b22ca4040800915ca015400880b9164e0ae400f863717f22da459280370ada317458a817502f6329458c40b38022003c0668b1d0642002457282b901c60154005801f195e31f4002839b074631740598b14833f2c8c275801f03e607dc0f48b15165a2c646ae8577180a182462a85f482b302e459384670c6e033405c8b27001e05645918011163a0c840718c110aaa3b542b68b1482b302e4593843b09d60044031800f019a2c74071801f1c762c7c5f584670c6e49b42b691a3162a07d4596401182b22c5426980b9164e018c007800915ca007c3f58b2f033e2cb426c84df16562ca4644846700221af468e8b18833f1fac5978159162a02e4593800f01c600246a78565164a124c59580571692392a0acc0b9164e) (q (ReplayFast.packedGroup 6 0x447226cc42b096a127226bc54b17160a3a26ac3cd12ad134e5c5838e898314dc2f08f250e621d747bf849f8406475224ec3f108e511d687885cd22521832239c6150c62384470a442b88561a5c1fc83f508e611d4242c92d024a28c223ac697139911ce34b83f5139a1a5c3498a4d07e2284452783f91e820f344968a3112ca112488688170fb20a3c3338259238a292a238c5691b5a3862236c57514a111ae07c82de88570fd421544698bc246f479287311b5a1b0c74644318d6646f2215c5810d2e293c4e686971f990926385806308c6433c1248630885317a47224427822e070a212c52d0b821562211c4011091107e82f872d1415102e5438aae881304b409b802e880f1c947d843e3894e470a1a7c73f069d0d2e1a58c54833b03fc0ce41e5875607920f7c33503dd0f6607b8fb2800f03fc00343af8c36464a1d6c61f22fd0e9639a913e87471d247f043a18e6224821cec69910750516615814487171c543804351870242a21a7c71710890d3638b903e86131a64184434b95da410a19dc739200d0cce2f38fae865f0dfc7ec432d8ce23df2195c9ef148502be2d280ae8443013461f41e783ce05f41104327809610d42638462864b1c14796432387c6333a190c51915c50c7e2de8ed28277115c099862f0e1218642a9813b1ef50c7642f87e122cd0c4615289770c3218c2177c5bd05dd0c162f28d9083ff1a4c73e409d83fe027217fc29f04ad0bc638a8df285df100465142ed8342407a16dc69510a90b5610181c085a7012c69a42cd9a963b7a165c5311f86351a0e8c12503a10b2622f846500961332163c9d1058b27dc1e18a588583411c52d42bb894e114c267419d89de067215cc37d022e44a215aca39024a24d2159c92d0d2224c2158c6c31b690aa63468687067e1b42149d1ab0dd901fe03f8cb4852336ec791428f86e20e3a146c3b707720d04055428b86820aaa144c37520510a1e2f08e8e84cb14dc6f642618c1e1bcc73b868884bb00d43848df8849f3494346424386b61b9a11fc5b31a0900c630a803502263a240248311006108f639785db04771b343ac4239988e080643887e31046412c1ee41f583ea08044b842339b2e11f2114c0190052050210fc3411ae9086e0618fa0841f079c6554201889225ba0fbc04f1ac907d6226896e83e7012c6b241f18e8621020f7c2db054907ae69f875c83cb081c1a0841a83b713a425941d78c6219a2087c10f1ed507161ba90f720a106fe0238f8e8363365c24041af8a7e14f45f441a98d6636a20d3ca630d3626b20d2c5b71cca16620d1ca871571067e15f8afe82f73c840ac86710cce2aea0accf21157e18947908ac282af00b417d833f1e1505562558d7e82a7188c01a4151832a32820a7c029002e0a0203bc04300ed05366e480511b010406359875a81d70d5c8d740e58d6e35aa071c4590aa503861ba81350731037637a86f11be503361f7842081770dd462640b986ea184c8148e5c816f1a4c80e40b58b662a62059ca9f150a2ab2058c5530b1902be102903a814f029c5bf817f15f9029e0c2817d15ed027660f85f480f31c1438683b680e72b345678dea80d337bc8bb868680cb01840594059864e3b6a02bc69b0981015634d808d0b8500de10585f4806b12ac3464031813a03cc291401f8996133c008c0f30139003e3858703076900361388e5c80170d14728400991ce23fc20088ea800f0ce43718366800b1b4427a868c800712946da40018006002457280591642000492f4003801246da000c00106462c8c18f8b1f064a2cbc1908b1d016a004458a800f01b6031405e800915ca002c3268be1074a0eb4819817f0aaa48f4930876e8003004458a800f01b600245728001016e001400180371c85001602a8b2100122b9415c80051639000e000800900aa003c080800716522c640068b2700222c54572801f163a000c3b7878b18ee304423385550c6e495c42c400780222c5400484e109be001a001cb19003e2c740088b1500122b940bd8055001e040459080350002003459380db00d201e40018b2517f23c4431b85552306306442c401f806a00040068b27003e2c6c1228e3f0909007e0088b1500122b940bd8055164200d400780db0186007c8b8876f0eea32c43b48057163e3ca40188b2280af1dd43b4876f0fea0154590803500020034593800f17b62f8431b8b2f0db230f459190650e921a9a002c055164200040048ae5000a482a02ac001016e004458a800f01b6002457280ff165600de01b925a806b000405b8011162a003c06d80c5018602f40048ae5073600d458e805501f62c640bd857b0f790156000839b006a2c7402a84d9165a13f40068b27001e02fc00481010aca175202ac011162a003c0048ae51656390c07f8b1910ae2c8201ac39b001a2c9c05b8011162a003c06d800915ca00d458d80371656390c07f8b19164205ec162917101c63234032876f1c721da43c581570aaa01548f48b2e80ab003c01b8b2b01fe2c847218b19001a2c9c36c84e7187a2cb42d18b22806f003459384d909b62cb4597864d1c5100d60068b27001e001401a82d7053a00dc58c8e4309b2039201bc00915ca06c40324035801e030c0068b27048a1654152400d80222c54007800909ae13942718b2b1c86001e597805716590016122800f0186002457282ad054a) (ReplayFast.packedGroup 6 0x220447788eb0342149c09285471be6203440b8bdf10421f843d387d90b3a16642cf91131892373414785c5080612ec01d80df0125004e1fc83f1002643c46d685cd0a6e0fd42c183c112961ce47018e8d09e20a74124401d803a048c090811f13b1007648388d7024a2392009c01d00261ce41fa84e6803b004c39c87350e321c0c1f883f908d203cc1fa82fd1e960b0439f83bf10be1f8400e8ca30b6238640cd803d013e26fc42789ba813f0f0c88989e4807b217c3f083e32226301a00ec3f507e20b048458b8f0cbe4664236401387e20fe407983f5002600747a5846913aa28643a18a39056a215466e87d5088e0a3c12c86290c6a294200ec01307e20fe423483f50b0241ea009c537003a16a41fc80f307ea027c009873f0b62292449989d30e2e21044188581189e23f2009c5370b5216c41fc80f307ea0bf46038f4b0e7e215440887d5108221c44188a491266274c46488c523de28dc73d85fd189e08646f9828f01ba152c109852b0a52328c3a6803d0802100c1b2915100261f6c12d83d4813f1cfc29b801d0b52178c2ef85b107f203cc88283f50e221c6c04f81f51082215441888710faa204457c869d0bfa0ae489584fd0dca28d44e88931024a152c147844704b218a431a8a4c85731c4439f83f1108221c457c869d11521c6c8958319142907d604f871b0e221cfc29b801d0b52178c2ef85b101e644141fa81f5113a2104438912b15f2274434e831883eb027c29b801d0b520f3c38d87110e7e16c40798841106221c489585fd15f213f434e86e50b0223ea04fc3f107f203cc1fa8a0f13960f3c47a858112561c4439f8a2f10aa04943ea88110a960a3c223862904b218d4522401d81e607d41f883f90572027c2d8885d07fa178c8ea8dad07ea00744df8401076e26ea00ec2b903ea027c2d880f30e220fc41fc873f108221c457c869d10ba0ff438d85e3037a00ac00b801d23aa177c6d68537220a0b0c1e1912b23d60c644fb42c387fa283c20083b713e10ae61fc83f108d228640fa871107e20fe404f85e323aa36b40cd846901e60fd43a1885f0fc2275488983fd07860edc4fd41f587f20fc42348a5b07e20fe404f85e323aa36b40cd80f307ea0bf4603873f13a61c5c42f87e1109e444c4fc83fd076d027e29b809f07f20fc46d68e8d0afa37b40fa4249893e0eca0fac3f907e236b40cd846901e60fd430d856b06da475415c80d30182080c81583b30c9a0a7427586e52352252c11183691f263ddc175830f0b021cfc0fa824910be1f841ef89568493092436b902284931cfc124874b1a0909265df82c3175907d622f824903ea124c5e082c3175d09265ea8ba10bf62f4a04fc5370b4e0fe41f88dad0afa10ec23480f307ea0d5406081b704ca3a3430d856b070e00641298c13013e092486391a902260c6c34e8f77068e0b0426c90ef058e1cfc2828b8c87c726f44f189c106b3354442743558a6e169c1fc83f11b5a15f48ea870f0c36119a18bc3f509ce20fa186cb3710621c54224850119ba180c0e78e848577247c46a83cf126503ce18b82bb061a178c2ef85cd09c214dc07943539a523adc8ae84d0862f0c5c2158a2c862f0fc41fc8471061a178c1a984c10e7210ac29b835506b2475468b84ab0cce28a2079c3f907e20f8c88284ab2382007400b84650a463a2418b80f309ca14821aac30d0aca0fc41fc847106a6130439c842b0a6e44141fa83550c36421c8e084ab0ded0d5614e856f07660ee46f88c0d0e16196a18cc3550dcd0aee18683f107f211c42f1835309821ce429b856f09f21c2c8ea837f0702345c15d912d0c610aee3858353085614dc88283f50c660c64138827920d20aec2b6c9c312b628b227cc7c306b10c36186835309d714dc2d383f907e238646d68e030876018c88284eb0f86397413c906889d714dc2d383f907e238646d684671c050c361a987390a6e0fe41f88e191b5a169c70184eb076610ac746864d06190ef67a289cc861b12ac8d4830d0dce13e2183c3070779156628886ec89f3289c3488a2a89d70d4c1fc83f11c3236b426087391ee6080c1a091d50771130629b85e1237a3c9426085a709ea36b47208e0286a70fc427583f50ab2274c1fa842b0ab2270c6d889bb13aa1c9c17e83f109f2100444e8fc90b06272c7c6856d0b62178c1a986771da63e444e8456d87ea10ac13289c28ab30fd42ac83c08ac318548cc455987e210ac29b91050b06228c2ac8a2d14b627e48458a491b621c9c2b085b10bc63b4c27e850714b20d5437645618856099451645599146160c2158537078627a41e689551bda10ac4f48db10a6e44142f1867706a613944fb44f993ca13e44df4557a3320efa27cc3c3180d13c618383b889cb1bb4373851501c9138627284e089d7178479287310eba080c0f544e587ea1394273c581078113961fa858112960fc41fa83f907c636c427287390a6e44142bf847109ce018414c829d1d1a17842f1835906a60364834806b1f860ba2273c5810e7214dc1dc870b070213048e0856f1e7a038c7e1804105c9139639c853706fe314c23883b889c30fd4215858111d913668a48a2c827f0fe41fa8f4d027d0d661dc83b7204e0a321a9c35306b22bc2215c42b09b216046c0842b09b2117409983f107ea0fe423483c10a6e44142b7861521d913765ed82ab0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e021827d05fa01dc1cd8bff01ea00fc246848502ee2e0206dc24505b200fc021807501f2030c919843b04fa0a0c25d830700ba0a8c03b80bd0e6e19141d4839b01ea051c0cd852901b6065406f40db808601d407c80db01ea01dc0ca810685a311c4168867712d5041e0ba8b5b16e6161c08385f9198914a612282d90086004c13e40df83c212344c080df1265051e12282d9008601d407c80c3246610ec25d82a3017a1cdc322814700ba34b471b870f06aa04642944147808601d407c827d018202f402e906907f247540a3852996ca12345b343a98752058c270842e8877091402182d9054601d4061843b246505de5ca8b4b032a05da03ec07d0ecd0f4e2d084f30881079e07381e705a21eb43ed83d28a47068461040cd818e0332290c7130e2a29ea27ccbdd0aa513c64128e7e89d727b451e83c712bd139e39b84e586ea0eda270c70f09bf14fc29e802e89ab27cc52783c712c9130648b8923078e24ca25dc0430506184c8ad417782ee2dd224fc75b0bed121636f847185a225a221dc2451c3633f41fa828288572e0c0bb8b4c8853035425944038e7e1d0c51143e997b61a221f1c53f02350f7e0438f3687bb080c1f491d487ab29742268a6686db2a2c55943658c42188c20442a380ea030c151435580ba01048d04129825207821a3c5110dda1334078832886831c1c38586528653133478384ca86330c64535869b13650c6634c8697134d0c1e72e83130dd90b0e39985d10eb90ae603782de848312ac6da41d18466196a079c3811a190376311825680ff1acc3ac401d824e0852009c00d003a292403f8013001a290a03fc0dd0ac2003403f8a3701e625ac1e5858111f903760068a4f01ba07263308a54827f199452a407f81e600341fc83f505fa01fc60381a1126501fe2938543180e24cc46291ef039239ac8898dc5101a205c19488210f4e1f642cc81d1051e16d42dc8219048201fa08fcb8b1cd503ce1fa800d13a5037600683f513a6007400683f90026037439a83f505fa301c5218371034203cc8f78a3703920f741fe811f1bc2405208fc5b120e21d7452d40f3801a0bf460380dd0026290c0d0801d14921cd408f8a5b027e0ae43588a590d221a4c5278a2d1c12160407942b9a35236d4175849b1b8a30dc2cd413f85fa301c3a187171b8e217c1758b5d0d3a46a208fc00d05fa301c06e80131486068439a831907fa444c3f386c30eb236d42d8849b1b950376006809387f224ca006c01307f20fd406e8093023e0b0c49483cd122e0ae4006892d07860aec4918581124e11347db84d7027e0aca161c0130126047c06e830705850c66361875a860f0dc433b86670cfa19c418c834103420c1a1a0ca41001a258218cc9670ac2292a183c8b9060e224c10889691cba384c12c831312da0e3c37387d30d3a2d72183c00d149a0d2c1ad8a510dda1b9c2db84fd0d3a17f45ae882e85870074333867d0ce2291c4b1800d148907263f288111cd506963988433085211fa09fc2592389047e1f8809309aa199c509800d0ce22842079c613027d024e07983f5003a037400983f1023e26fc4e589c9042e31243d388391c1e024a08fc3f511c60fd41f889bf0b02004c1fa89c9003a03cc06e81a107ea272c4e28e6b101a2084739809381262752079c3f507f2247a06ec3f907ea037448f80f30392047c00e801307ea03744e589c9138a024c4ea8e730b6e208c81a8831202d024e1fa88a1113a024c16140f3823e0fd400e80dd01e6004c18389cb139227140d08527034a27543338677139e0d2c4e840f581ea359a183c0dd07ea2282093c1c3023200ac09342c387ea254470986670cfa253a093c739084e07047b080d5040a41cc101830708fd047e08e83f100260fe41fa801d01ba047c33889cc824700548c0411f8b0208d4093852f0aa6432c22e84e7237e0c6206ec0dd023a004c1fc83f507e2048c161852f0aa61604865845d0682220c18c8923023e239a1a0c891023e221a18cc52f20d23a4c3e18dd9042a070406a8205062f11fc83942c38586048c30a919920090b0e1fc8123024a0f3448b800d0573199c497412387f2048c2a186710909048e1fc81230b0219c447b811f1259048e3388a3081e70fc41fc83f501e503761f883f507f20374079c925137e049408f8a0d0b0223aa06ec677003a004c1fc83f5057203cc1cd8125139627244e8852702460b0420085b701b9048e0d081a907fa048c2d88e970cce273a15cc39b062d0ad60fe81ea84b7108419b8f8084930d14210423985d646a20a3c02b0036051a10ac70b0e12059c08d42118ce225920fac6c71b69048e74c916681e70f0c48f40df922e19e449840dd834208e200ec583003901e603c8341064900f606490690079027e61591e0807b1ce463291ea803b15fc00983f907ea0fc417e803d057615fc04f801d1eda049483d83cf0e62175c3ae88f311d60ff47358371034244bc406409f93aa274c39885d70eb2199c36189ce803b15fc5218a37003a296c6038e6b0e62175c3ae81a1101a0ff48e3403d87ea0fe41f882fd007a274c4a580938cce273c338800d139900f615d873f1e9600f45218a37003a301c46288fd0342149c45f87a11be6203440b8211042a20843f087a70fb216742cc91131b9a0a3c26f840309763b5a01ec2bb0e7e3d2c38d83cf11e6) (ReplayFast.packedGroup 6 0x1eee1518c4c8f73360410847b58a2a143406c45738cce295a1a0c34104223b7c72e80510c261cdc45c87b90b0d08de06280d5046d0d061088edf1cba014430988b90f6a16041a082110ae63b7c72e8051202611846fe83a508f23e1c1508e051fe23804006c00d04f91ee609987b79fde0a7c3c847b58b2204cc29786848ae722e476f8e5d00a2114c31e86130e6e1f0c84380650ae60ee2378c73308321bc23d7c6710f5d1ece36f85170dd91ec688088f88f5f199c52547ad91721eb2178c12505e11eb6359859685c71b7c17147ab8f2e0ca2108c6670ce2084452547a9805a006c140436d86da2a723d3c2550d151e860cc91dd0aa51e7670591691e311e6e2988f168f331aec23d86508f2f030481647958d621b923c9c5310e1d1e462f286848f1f05841d9440f882e0362206c40d081e03623c6c37d076a0ee42068d888efb04f43be477182c206343b8478b8bea08142d647719ba603620f9c4cb03e61332108c77104210b2628882c923191e162ac8d991f3d084633e82108ae71c242b98f14844308842a946d780a240421a0c29d0e6e22e40b18c4d0dae41fc7d3834100da1ae435e82e520de01340cc47718ee21e0e14e873723ad1e0610580d88eff042c0e147718ce21dc23bec131005d1de639b829d0eee1b640e24777870243fa36ac5bd0e221b523bac6931c791dce26f81c48dab44ac36a88408ee319dc52646dd86a2430a36ac6dd0daa3fda269c525024a134c2a346d984e6038229cc10f1f95080629c86d8835710040d585b7034208023b7c4b10d0d1da62db8ca286b306841ac4767a2b2439a3b1c6c50d8e0362039c08d00e51d5e1018f188eab01d40cc45778d5a0e621f5c1010eb215dc1f5459b8d86186c158872f0b351d2e29786d88e7b04e46fd471ba2da183238cc60d22da07aa380c0c318011bde06280d504611bd677882368bd317a406c46f18bba1d7211dc7310bd208ea367c4170d9d13e61728d6d05c1074617282e1008a35b2078c7090e1a0742051c0f10145008601084f887bf00841ef41078042041a270c02109c1137e01084de89e30084278436580420d92168c02105a10886010822088130084204403d804200f2149c021052504ee010813a8dbf00847cd424f8042093a05cc021017106be01081ae821f008408746db80423c4a36cc02120a51b5e01091468d9b008485941c580420712072c02101c91abe0108c888d5b008471b46ab804244b2033c02100cd002e010800a8d5300848f546a78042423a342c021216d19e60108dd88cb300847ad464f804245f2326c021190d192e010913c8c9300848674647804243b2144c021051119160108dd48c87008484a46418042415a31ec02120d118a60109048870700841c146258042379230fc02119fd18760108dc28c07008460645fb804235c22f8c02117d1036601080d8805f008401745e580422f722bdc57b0d19178e1be84111be9177e2e88dec82ab1acc255815515de0954381833d020117563598ce70eb21c1438187330b52389488b45c999f610ea2e2c6b30ba210ec23e8ce70e0a1ccc88b8e252299170e6d085aa8b7343a437345b5848e445a2d7c7070e160de42d1c101185e445a097c61b025d167e288859d8d661b922cdcc11025d15de19e82550aee45d21f5cd7f07d6445a2cbd11b0b2e1b922ccc0210d661b9488d8b3f0b8e1a1c6b887030201165e01087331d5e35c43ac45959dea30d42cb457b8aee1c3a2bcc029206d15de382844107a636122bac61b0d861a3a2b8c6111f0512ee2b88705097515c625586150d1a0f9c6fc456f812a13322a5c3e70b5914fe22e8e9d0aa514ae0528e81008e154a294c0a51d02012408944bb80420fcc8df8615097600c2273c4ab006a45e42d544bb806a116c17c83e509c1121670885a688fb174438487030b4e19fc21d44718042349217ac6c305e910ee2e88758885f008413390490c4213821f5c62122710da63618e9484df201425040d18e822f9a067c3eb038102fe698816c80c7149417840618e1a154a02fc74110a901768888b86804303441b48021017e033c030805d05ce0d9c13888b704de227403188a3085e017c78a88ba84df0da4030805d004202fc067843b04de472221dc021019e02fc030805d05be0fd41b3442f8042197446043698042033c05f806100ba224c1b48b0281a3018402e82e5033e224a010c8c72232008403180610c36195a010c0d100c20084381842f11761ac4800442f8cce231a215c44d0a4a0e2a1d4caef0e1237b21cdc39b0cd619d455e439b930a19844c443078d0e1a3419f917a85b3115c77442d19ff23d6a151c619048a18c2141c419232d05de2088100828f19bc5104107810a3d2206dce5d08c901d602e8043048a0b6403a82a3017a030c062923301b6191c083843320d213c423e40db848a010c16c82a300ea030c91980db028e0fbc021807509ce46746f841078086041a0a3c05d0086091416c8075087602f415180c32466191406d837509e21cdc270842f020f18bc76540dfa21a049426940db80ba010c12282d9054601d405e80c3246610ec32282830976037c13e83f101b5037e22a8de681b7091416c803f17fe010c03a80f9018648cc21d827d050612ec183805d054601dc05e87370c8a0ea407a80db01be0bf41cd810705a210aa083c2d1172d)) (q (ReplayFast.packedGroup 6 0x1eb404f40db8b0e0036006819f0ae60842006c211033e027c00680db11720a0c1d083b121721b7c09980d90c7a1bb474980f9096e18b4174419f8422003406d85810fa1036e29788b90c260cba006c211086e00340b187710fa1003606d809f0ee20b341088733033e1efc45c82110c5a0a241bf800c833f0e8431787090e16185c30c847f0bad036e04f8771059a084406d88b90c6a18c430c87eb034a058c0b38eb70cf2067c0278dfb2101069631886190e161c2431a81a50baf380c2eb87ee8ee3036c04f82111172184c1a5908712a21f1472e46638e160a321e7c3cf0ee2198c47c40db81b610dc10844b78e6622e414183a10c5e403c36f870b0c2e19e4373905902ce12dc7ab47efa1821642006c0510019036e06d809f0f5a0b321d8c4170d823aba06dc2111172184c06d852f065f0cbc056c62f08aa02b206dc2110c26421c45c83b1053a0e942878cf501b6011417247dd8cfa25a21d8c8b9013e0d2c1e683b08fa709d46fd855117f51e6633b87988f1b16147ed440d8c260a742068ecc813f19dc04f440d8fe243ea04fc09f0422360420686150f1a1cdc14e8ecd086643ea04fc09f0ee11ede3f8850e8f33199c4ef44378e7222e430a8dc91b021fdc8cc8fcf0a1e1aac356843706fa0c1a3c6c40d0422027c2b9c5730f0b19dc3b8c66714a515ce309829d074a421c45c8e5d0a1f3f3c13b802e881b19f420644fb8b820f6a206c09f076319dc4b443418c2e18643be42d18e061c2c384828d021205b406982070fbd0b3633e86770cce261a148c7770be106d676f8210815b184c22e8790813f0844056856104220b4404f80ad036a16143e841b5836a22e455085e502660a42056c09f0422028416880ad0dda1b94166835f0ee20ec42b983408763035427d8fc6868306d409988b91f9e00bc376835f1f520d0406c42cd85a208440568fa90dda22e404f8133036a18f41b08c330c1a15fc2c2905d0a621f0c3e841b5802e117411087dc815b084404f813305a2028445c84fd0a22145c28780ad1f9e42e42b985e50c7a00bc16683b1088e372431691d301b20fec0b281b50236102483d873f0e2223b415d8e870cce26721d8cfcf026622e485c802f0c7a143c28b862f00421c0c08483b7081a0fea166c8b90523184c34240ad85a2144410880a109fa027c09988b9015a262c39f8291088e18bc31a82210e1218646dd877d0aa5088609988b90c5e1c243818220815b04cc45c87371dbe397430980510afe1eda04fc211015a158410882d1015a028445c82cd0ee21f4c04f86ed0dca0d7c4bb83b10d6a4024072840d0f0a0eca1d8c7d3015a0844168809f0dda0284166897706be1b943b888b90e721ad43c69008813f084405082d1015a0b343b887d304ee15cc7e788b90a2e143c3fc86e70f32360480480e51856027c1be840d0fb61fbc0b083b120c11fbe1d980750ff51e66287851711721e640b187ef18f246b406c47f98a1e084413b8573117225dc16e86df0fde1fe4317809f0f0a1fee188858c8ff31c2c381867902ca0ee23f7c1690f311f4e6e482108f0b05842c647719f9e22e47ce8559068e385c1af84f50fa63724072827506830fec0b2840d21690b3639b8edf0c260a74166845306823fba24ec583129502b616880ad0422071424e4311844e06620e2c55906263722056c211015a0714016801b21a209f41f7900885231c4433e8667128e24647438972838b08443fe80ad84220b440508785038a22e47ce8559068e163419c8dc90d6a12ac1888bff0ee202b41cb82908ee305842fb8770815b0ecc0568198838b22e476f8e5d00a21fbc0158437038a315a3f7c6130fde1ac47ce47858422028416888b90ff2058c0b381690f0a1ffc01687fa8fff084416880a10ff2058c0b381690f0a1ff630a87ee8f0b33843c247fb8036185c868828904f91fe610882d111720d046e487f90fee1f123fccdc90e7240c43df47998a22143c6fe86051c0611fc5fc8de886831e5430983410e721e6445c85110a2e37f43f780d908f20cea3fbc615210d1fd673490910d111fce35a8eb08fdb059c14647eb854a42447ee47df8c320a9400747b1a0de0eca35ec8b90f9a057433c43418e6e1af4150865285a3084416887df068215ce7e788b906ea09d45fd86310732185c3be8dd0868315cc1a086670f6115ce1a0857306821f7c10887ed05a2160438886670e7e28ec5238a290b7a14043f58d048fe310cc31747ed84220d0416887df014215cc39f87ec8fdf18bc6b486308fdb0844333892f1466291c514830d0fd71a6c2b0899c8fcf153438747e5a05631123efc3410f811f3638587cc8fbb22e431a863108ba19e23e9c8b90f951f463e987d08fb722e433c86ad0c5d1f4e1e890828fa319f43e7c66711bd1f3638187be8f9700bc33c87c988a618ba3e2c5f10c2e0a22312c63508a618921cad0310c610b4616883410422028445c85910b1e04cc22b852f05b21ce431a862f1b2601341ca867902ce3d5c1468739076e082c45c803d07721ed416b86ec85a3084416887bd0b0d1f0633e90828f7f0ee41db82a320d91ef645c87b98266115c16c862f0c321022168c58104220d0439c88b90f72114c22d863d0f7a3f3c626802f053237d429d87bf1c0a3fc430a82d08f7f2fe46c686e48f7b22e410887b908a6116c31e83412182) (ReplayFast.packedGroup 6 0x18ec31c8bb2892717cc5e1849317912206310815782ae2202441c2a901ae2232368c0c3018a1b42340c4710d02032444148b78c42228a45ac33906cd195639f8d0689332c4c24c848d16210b9e32a800705cd22c6333867114ed1116258844480672c145a78b93006511b6236867123e5223e22f85191162222e445888f14f522c62478bc4915b19c4330888b115922be0468b4e915b2d3c53689b5011a250219ac2e9066a0b92455c7031145229e01584b109be4702414c68d10521a1a447c449089a29aa445c44b089a297a43dc1130c920c1a437c71110de215440886710cee21ea444c06f212d21fe10b8a4890fb2cd437d48458e12472c2f240a7883a2d7c05345f3891a12245e24185830a211223dc67708f50dde2268a24830b19dc338890c814f22cc06580c7046a17cc0c2817f014e229c45788ad1161061643e888b111e21fc43b81ab111105fe0bf818502fa2bd20bfcb7d02fe2bea1b6c3770c86055c1b647a7971e1984236447f88fe363423380d70f4d22a6863861b23161ac467541b5921e06d447448a3a13e1a1a450c649213e01a244ec02b110d226606980c106cd225e59a88d48df71bec499489381a6030417d90c70d120aac6b982de9123034c1b382e8906f120c86488368f3712c43cd466d8e621b24820436d8e16220432140b381660db43368a9319a22a9a3b1c7630ca90db6059866d06d9223617d8004910f12c48e042ed943a33745398a81126e29d41768a1a910b472c27848838c42209460b86d0910312a4346487b94f239ac551486f90de1a543498691134521be43789b10d3629a2437c6970d322692435ca7f1f6e2aaa205c6950d322afa0d1ca870346102c2d98a9a833f067c53c4863936619bc4db477b9ade072a24ac77b057a19ca247ca6514de140455a448b8ace1c3a243c48f090e122c24a8bc8891f2f14582848f1785072e30d8200800326043bd848b1306000443181cb16c508067ac8201005d21a62338d8d1bdd218e5b7848b16e1218630d8eb490bb132c42dc467065d0b4630982d08ecf1ac48c58767218d121e5838487161109be1378786907720ec4858503120520de608883690b330447258dee90af44c42594845922619bc4874843997626e241dc5010a0e241241cc1130c921e2241bce4b0d1d20b641280871e3611c43ee90e290573c6c4124005800a1a22414c33f05f52096344868b011211c2410c04f086d205e0278464900300ac00d81408467365c60b8232816b02d43378a91154a170456040b5952e2aac2e08ac6816702d405947ffa29638b43ae40b3951a2adc2e080b2816b2a1405a80b28ffb1b7c37647fb8cf218f474942c388220b0a3fcc73308751a1671a86db0d091fc61a1875a825b233c7738df7025a04dc33c406180c20e623f7c1a11b811f9e36f86ea8c971cbc1e7870e88c309d43258635002a009c73784608c97192c13a87df8e1618c23eec5330be218923edc4550c851f4e2338dae8bd317ac2f44335866a0aaa29cc6fb11a90d066fb88cf06823b9a09dc13b0a711c7e196839a883f1c7c20f44258e4a10921e7c707079d033e10180ce8fa3144426847c9979e0d2a299c6170f911486388852088a314cc22847c5848e449a3dfc77114a91ede1ba90c0897f1a6c25f413b919e04ea327d1bf0c9d1eb639a870b0f5a190a1e7c70d079e45323d9c44d0896240229ac70d0a6a14cc3148398819b032406647ad88f2196a3ccc3750e6e0a741dc8167208a18a23c2c70d08a20de43be80e30c850ad615a875c86d714cc3be4315862a0daa176c52d0b820bb21b6ca8306d91c762f58d3c8d7b47c417346738ce62cc459c8b888d771c7435e465f8f0a1aec32f81b48f0b00344f9865f0d77003435d89f48ee327d41e189ce8e430ba417390e11e111bee1e489228d7f08bc06c462b8df618aa35ec71f0e4227fa090c08d02411aee1e488f88a73144422b855909a2327c31a43d588920f520eac19b03a911ee23d89f6879f17441e7447b879223ea1eed05d0c190f3e1ee875c865f23345868b0b09262c3a148d10f10e108860da89f282430484000421189be06dc2d641b5879223da0d2c0c32125067e2248a6881b71b6c29c40ad8d7611ec32a409f848a0a92006c21101b60cbc3e9800d033e06d41e7400d842202b406d800d013e22e40d2813304ee09a42f287330a1e18f4204858504410696056821101b6003472e809f0f0a1ccc45c90b9034a1afc0998fcf0c7a1f6c2f284090443057438783b7023618b420c84111c163f6c0e040ad81b6084445c86bd052202b41ba826d04f617943e182cc815b0a4406d821111720b343098221154202b2148c6bd01b6027c399821111720d2c099877111720a4413687ea8ee322e404f80db042204cc1d8834b0d7a1ccc1108aa104f20fe42f284090c7a1f6c387815d0c5a1f7c08d8e0b083210440e042218d7a08448188dbb01b6027c39982210c5a1f9a35ec0db042218d422e8e5d0d7a18c21e7c3cf0f31036e197809f01b61afc0da87848d7f1bc439988b90c330ec48f187b301b106960d286bf07621ccc45c863123f21c2c06c85d78832489a2cbc3510f6d06d604f832f04221ccc14e800d086606d22b9d11d0f1212de36484b2886f04340a0432f833e0cba08ac115076d10ce3098ecd08663fba197c6770fb9069645c8596833f))) (q (q (ReplayFast.packedGroup 6 0x256311868080bb073c46a40539aca025422f400980a6002423b405380a6017205ac7df073101ae22e87da80a73724035800907ea0fbc22f80530732220440b406b8012014c2a8839880bb00245fd817a80a70fd41f7870b06f2223406190e50c720fa4170403ba1a621f201cc3dd18f100ce29a8552801301ac2fc83ef083a0fd41fb8d6f0c3602cc0048033072e099c1398391025e072c608846d007612d40ab84a50c5211942498513002216340ba805d00a62d3c5bb876303c6089c01c8b9880bb0a6c03a80d902b60c42029c3ef083a01ac059800900660e441338d6f04e6072c1fa812f18220fdc236861b072e00ec0ab84650926144c2c681750c5217e41c4805305ba1d8c113815b09122e6c5de805d03ce2e1a029c3ef083a01ac059800900660e441338d6f04e6072c1fa812f18220fdc236861b072e00ec0ab846505ce124a01dc46d1822107422f849322da13a428e8c6301f216340cc8dad02e645ac302802b168100ce059800907de01ac30d8d6f07ea0fdc01983990e1a1c1c1bc837b060e00ec1b684a50956109c05a806d00a62fb40b58227045e223a0b5cda30c1902d623680b502de0a6c0fa804505d222645fe818502d62baa0fac61b17c635bc20e80531772325c1ec8b4508f6218a0b7c46d0c3610740b78327008a0b7c44c90e517fa05ac0cfcaeb112d05be236861b1ade18dc20e82ad00a62ec464b816f05f60cfc89a40b588da186c6b7841d088e014c64b84d10c162cd429c893f089a24da01dc3ef07ea186c01983990e1a1c1c183837901660024035841d07ee0ab422f803b08da02d430d8d6f17c61a243628e3f092645b428e806723ed02d61f783f50c361c3438383070b06304432b403b88be0de430d8d6f083a02d4236858d00762f8c3448e3f09263cac23d830310c500ee1bd83790c6e2ec401d801b033e0bec06180d70a3a11d4259419f97562ee40b782af01462eea01dcbb10c6e02943d6868302dd00ce059800907de186c6b783f507ee00cc0ab8817007604ac09a802f075a0a5c1b3817e8077186c437803b0536051e1b382e8807721bc23c848c80670fdc1f7806b0166002423683930bf210741fa845f006604ac09a80a5028e2d3c0cf8297175600ec1568193031206545cc8b85160a0b7c107889902922e4a0cfc0a50c3635bc01788a7033e2f8c3468689095a11043b2419f8c6e0ab45d8816f21be05fe0ca82de82df0c0c4298bb8828f02cc445814708960dda019c0b30012117c1fa83f707de11b41c9861b083a08a440080b50b1a1cd4019870f17c61a3434486c51ef100ce30d8d6f055a1cd4100870f06aa011c29b82df0efe226487290df17fa34ec181817f006502d644580b5028f19dc0cf40b58f66112c1e440b384ea3722004c06b1ade16141f783f507ee02cc2bf85350aa60024133812f0d56458c25581850df6051c23d8aa5143e281454880b503423f920a3ca1d0e2619c40a3866f10c62b1c5048aab08160d62097c61b03ea391c3464009816635bc29a855300d615fc1f785850c3610741fa83f707321c1c1bc837b0f0a0c1c0b78e810c923044022812f05d21b1c44c8bfd1b4a2bac004889681670fbc035858507ea0e4c1cb813d01660a5c27c448d86ce21bc16f40b38c3635bc2f280b30d122f8c17d90df018641e2059c76509f10256232870302ad01ae0358095016611de13a817a842312ac6f6821121d61eaa059c39104e6099c1f783f50ef6186c41484ab0b0e17b460883ef04ea39d41398267072e107401084c508da02cc5e6848d179502ce05981a2812b0fd403582750a3209cc13383ef083a0254110846d09260ace23f84770c4220da110c46322c619243108882812b09d41c8827304ce0e5c1f78d6f0ef6186c2c3802122c6192434681f5185101ae1fb83f5044239d4430839906da01ac3c283ef0e0e1c3438583070956109c6e4809480d7325c022806b22650256255846d1cea1074029844700960acc59a8095125a19c4337886a85671c045fe82e8812b2cd41594053894a014c04a8891111f036487282e890df325c65084d090c337240bd88bb07de39741c9841d07ea2184236886e86cf3f5c1b380ff09a121be30d87351cba07dc2c8856b032a04bc243819d05d121861c988608d0311c4340808710490886437839906f60de438587070e1a0fbc1fa83070442161c2a98649008a0cd4608812f0d8e154c2c78649008a0ba45fe8899107705cc0cc4479a1ca0b7a110c3ef07ea21bc1cc870b0e0e1c34183837b06f2146420e83f708f211dc44690e50442164441d846d111d20ee26e887b00da0b7a110c5190aa622fc324845d044111e672e83ef07ee0fd428c886f07321c341bc837b0e161c1c183846d0442117c2c8847900da014c05182e888f30fbc1fa870b0e0e1c341838089083a190c23c8492844310742a985811d02192411a8045117a05fc41d8b79173a2d4411081cf11ad08863388220917b160445e48bf8aa6160432482350012011457588bda1a6361c0b580d51c9d21be43788bb8b0e04e42c7488f88be124a23bc46708fe10fc23b82a890df21bc6e4817a90df22ec1c9811d07de10741fa87351cba186c430870f0a6e2874437888e91770fbc8f988bb0cce2e3a45dce5d08d918ee0bc8b8487930f244f4430397722eac1818b4e8c7322d484682e08be7) (ReplayFast.packedGroup 6 0xd640c083550e0622dc88b84ad1c8e034c2e58c2f0ebd0d66288858686ab06040ed88aa864f17142c34311839606540044303a27212cc3af80d51b350ae659f85d5095e179c36f82b901b106561f786b3060600640148379104a0e645f1819505c90c0e1f786b306060e6409a8195025620945f18fe305f50c0e383870b0b450b9e06380cd239605b485842e186ea0ed46fd83ef199a086a16ec733082e3302169c26709be221c31442af868a0cf4344429b89c20a548448256852f11c4107870f005a302a10dc3b90423061c16f420f88e200bc75186870d1a1b2c17d401d803a421a106cb5f0a62227401785810b0a08448b14201852a13e20fbc73303eb11c4387919f052a17920f3c61b2375072e00681ca83c71ccc1ba86f10ba21fe459e847d0b8613843418267210906160be818483b31cbc361861b1d2a40940d58d0b0bba196c20d8c11067a15d20e5c3ef001205ec0dac72f0d86186c32981ab97c6469a022ce0b1a92458c23180450c520cd20cfc6b322361b9486f802d03b506162e8847d0a6222742d4864b030a062e0a481d922da0e320c2ce0b0f3a352423180d311320aac36b41838d661cc421883ea83031acc1f5417d8ba211f42ef84e71f5905e60bc86950d3229320bcc99f0d22266a0afc2eb03360972081c73f0e822aba073c4671bae42fc25c8e26812323f443f893280df38347db8aa480bb185412b883880971814305820d0c8100ee20589b70d2226ca004c03b00120174025846107de002401d804b07ee0fd402e8091192e01b403780e708da10740bc845f192e1ebc456818314d624fc45789b281cf144426891d906510246004803b009605e4048873b07de0fdc1fa805d08da1074081818108be05f407380da8207392c5b486e481cf0e4c0fb40918076160c025405981ca1f9a025c3ef07ee0fd4004805d012202d4236804b0076107415688a902de036c13382730722014c8838493002214542678e89095200bc0818bff00ea1b9c07286830cfe078c20e8587032e14ec36685670f5e28dc02c893f143e28145608aa503562ac202cc44d17762f1c5dc8bc317322ec433080e709c60162081c58702be14ec84d811b0e02193206dc3990e1a1c1c385837906f6055c8e58307005e129403688930dbe0b7c5ed90f30555024601d8195072e036c0488fcf066902461f783f5001201741cb8103007604d409583930096107402991070122161a06dc05d072e00ec09a812b0726012c8a082e5052e161c39a81f7220e036a081c8a91b921e9a025c103001200ec0c2804b0732061401d818f00ba161c1f783f5001205e40b7841d020602d4236845f0e1a1c1c2be911f092506161fa83ef083a002402e8103016a117c454846d02de0602081c05d00760e5c09a90d1032a040a0b7c46708fe05ae01688b682070fbc02e81790f4e117c01d813502560e5c1c9841d0b0e02440128334812311c42b5818080bb00ec2c288b9007604e42c0817902d60fbc1fb805d02de0e6413380a707ea325c05a845908a212d42a18175083a14d43148103032e1e9c10885ed0f5e068c5bd8b9f01222d4a0b7c70b23961e120b5c3ef001200ec09c805d014e11442c083f507ee05e439d816b0a6a1e141cc870f0c5205bc0c2818d05a6046c7ff8ec0830b06640ad872106ae0d7c3da832882df131433f86e482d722cc68c8198824706dc08d40a7a20e00ca02ec009007604e405a858107ea0fdc1f7805d024635248b185350b0a22a439d85770e160e44450830702d60114053819882d708dc73091291e323ac2053c89302e5017609c803300c202f406388b30b0a1bd40cc804b97fe222201dc16b0012061405a80a700ba0fd41fb803b0a22012c64b804523a1012e0048185016a029c01d85111cde0fbc1fa817902d601741fb804b04361bdc16984cd086a119400c827305560e6416f870b11261b7a025c7a7083a3e7c2c685690bb217340e0819f0096119421c815682d701740048185014e1164228817907ea0fdc01d857f1cde144439d85350c861c3c372867f068d00ee1f78009030a02d402e8179083a0fdc11a816f0e4205ac64f87a7007606d43308671122102d613a80b482d70e641bc8334814f01740bc800902de029c22f901304ea0cd2053c05d001205e40b5812302de352419a916307221ab4053857f0e7505ae13a90b90395029e1fb83ef001201740b780a71a92458c1fa805d02f200241f7833504e61aac23888a2807700ec0b5405d97f601720c0c181160a12445e14181892e1224583405d87de0fdc1fa800902f206140f3859100ba14442688c9710b901763d3841d0302325c456818316ee01740da818b0c75060e44588b10cce0f520c0c7a7083a060445681f516ee2c140c181b483eb197c445418181463cac05286eb090e006c6c6405d969e2ddc5cc818100b9079e0978185830a013c1cb817900120fdc0e585510339072e7e79076833b200440b4185872e00240c2804123f231e20c2c39707ee06141148179066906161cb800902f204f40c2857f0e7647e427c8c79066a153c629418587ee04f4004839723f204c40bc83ef09f231e45ed80a705d22094127819d10b505f613a827308be119421a834682f30fbc1fa88a9001105be0228bef1f5631e20b5c16b030205f45ac416b96da05e45be412f80c2154c13382731089)) (q (ReplayFast.packedGroup 6 0x43e00483f5016637ec1338273025e0fa4110401b87ea043c0c1801a82b324cc5168a49061a28da087c01b02b205ec39882750c2a2fec087846482b3006c03481590392293a0acc61517f646fc23441218cc229f2048c7050e0618cc78b90130c91006e1fa801a808b1acc23681008037006c0228135012204840f191088243024400d8045025604e409a81210d662cfc1938825010e11c45ed82f705721a1a090c0910036011409c85870ba2062c2d4870502b1024600d8045027204ac09a809102421ccc0c0817a8243006c0228135027204ac048817b064e0652048cbfb0242404c0e54045808a006c36c821f03c602cc0488586843f0fd402287330302046a048c6d90e660dd4048821f0f2502461ba809083ef0f740174045808a046c0c2c3f50b5e0c9c1cc4045830a07dc298889d16be01120fbc18507ea02442d7818502f502461fa839904ce09cc0fb80910af6087e38486211cf107de38287030aa6458c32481d18d1a1a1c3658e46830b2fec8df806b1c0d05662e88158814b05145fd40618aa218ca00dc01b0726018400d80a5079e1622090cbfb0ae610d43c440a580360de438383f50122018438580690d12121c052812080c3006c1ba83790e0e0e441c98061051607420acc2350e31006e2c6801b07ea01a4298889d16be02cc0ac811d233604c409e862903ee11c40c2911717b6087a0c2c319030a01ca0acc0b3003614c444e83991c1609cc231401b87ea006c16f822910020d54230806902b10b7e00d8397003604c409e8069119611c41fa811b0d66445c16f8686823702cc0bd4033904a12dc346401b87ea01a41cc8f990242006c03488cb07ea0e64133827504e61ccc0199163041d006e1fa8399091a09d4034801b08fe1ffc465811a891b3e64034812082370e64139826707ea14d408d820e8037123400d4121824223f215aca3d1c3e28da145c2ab05161fc20cfc5990302067c3819116846b181c15a4121934224cc5168121146d01ce11a807280371c14381801b0aa61a3423184ad1d61123638287030036154c8b18d490c920bec365868683f7177420d41719c5a05c40fd871a891307040fc82050e3501ce03989a088c337445fd409185f630bc06980d70d96127c3b04073926628b404880728037006c3818461090e171c34484290ebd121e00d80190d961b2417d84b30d1911fe0e08203040a1d72214cc2f067a106c016842888f31a6c34a8a6e80d30fd40344475895a1b24343446d9aea1d62235c3410b1911a60358ffa88cf34b4779410f809e18548df90131856043c43d44658e620e643868469060e19b475844618ea644e434341cb8c920bec3658dee80d302cc0e580690d622dac1a58783001111661af8328887f04ac21f44518dbe1562225c1990fca1bb221fc73906ea1b647008163019a3fc4278810f005e10fc2be4445819a137c12a4441884e0b5c2ac859088730b9c0ab4325864a046c16ac2d50765109e139826706ea1ce444283b9076a18840b380cd0c51102e013815702ba1ddc80583b30e062bcc1018e2301ca1a221f5c2d70ab2161a1f4c46322c6192445b42e386ea380405d816305c60a64095853b02360fbc7b943dd89be11121ecc18d07650f561fb827304ce230c26f82551ede0b4a1ddce490dcd0c0e16b86e6808f0dd41fb8dfb0606001c11487390776022433f84f11042011c268430386061b921ddc4cd0996011c6b240079942001a12dc25b1bfe05a40b38141002a47e4072425b84b63fc48fa9072875b1a2c0edc1db0dc90b861ba83f70772338c170435782a20b92188cbe3104a054400342e99bf604c409e847106ea0fdc1f78531113a1df414a825705ee09541dd83b3041236b478c4069801a01a2029c0530d06119426540538dd63f5c02984d0804f009c232910682af11c40ab802e85c71b641ba8e010176033414a847109e1001e00382e8853741742fb86030f1d064e0c9860c84232f8c61790df04220eca0c3c8c308e20a6c3828f17096212bc017829504ae0bdc12a83b3030e058417142559ee63fc42d4424f805e12c41274087904a021c238876f005d06963598b3f033b04043ac86e50bf6446a034c3ef03960024359819d0dca09cc1338069167e069412a85e506220ddc1cb87311b52154c8ba8bed1afd0c460c1818106aa1c0c45b84ad222e391c61780d30b96339a12ac1cb00d2067400486b30dca0954181c5110b2109560d28267001206041d68354834b0e5c00481550b8a10c42d786b30dca09cc59f83f70baa0b4c71683e30b4a35fc0d28254833b01a40e580090d660fbc2d7839907ee067409e8131104a2f8c27c42df97c61acc16f835721be00b418142df8dd6328416f421f8d662cfc09e813108e21a1c41283ef0f361754257877d0bce0bdc36f80d908d61baa0cec6b306221cc46d4871d03061d6410f841b1fc606744374311900208a41888355033a21bc19a43558d660d540c086eb0e06437c88b43118b8a162a034c1cb00122cfc35983d506220fbc09c85350b5e0fdc1cc826704e61b942a983d906ee2fb403443d984e62cfc0aa916305a50f560e583c980121acc38e83a1167e1b7c88d43118622072c1f783278012099c19343ad8e0622dc0cf911686ef1acc288850d06da445c3818101234a1d621b6ce47185e034c1b3c5ef19cd0c9e35986e5064e) (q (ReplayFast.packedGroup 6 0x942e280410d66011c7e1858a808f053c415404187321714136827b21761acc2ea80871c5a02bc1f14039a09a382a013c4ab1c2900961cc8007002a00042c683631e62382c75b8b0308f625aa00ac085004a005404180bd018e22cc153823100e22bac43c849510ed007623c89a70d2626da000c0010b1d006600386b3003a053c3d4802700720ddc00c882c80731bac64f8e4909a20144412401d8d6609b430a911d003a11d41b6402783020d5438185b48003000400383990f52185c4408475218a3852000c0010b1900761aa800986ee445c87a8e468003001c1cc80010e121c0c30a86230aa6053c2bb4001800e0e64004801d0502053c02180510092070c2a98705036208d400084c0803b0e6413d85f10042179422b870f033e05c4244900a8013001c1cc824704da445c334400787de0fdc0048027003a01a4465800706ea1cd414e8fa502ce02ec1fa879900720b8439a829d04363e940b482dd04760d2c06c8bfd01fe39b42c84039827a1d2a013c007003a00241ba8dfb04ce09cc3bd400980d2002400e80070166009c52c866f149d009e74b8c550bd603ac20d401d800e0074013800906ea1cdc14e8fa51ec6058406684210ef2035c1a280f0803b00742c74027804e001a00ec007003a0dd439b829d076a010402380390db21ddc02982e1019a099c26f868480a71b0c3fc40478082001c00e873706ea0a741da8fa5040e00e436c8777008e0b8406684210c521b6c1a28d970cb5011e003801d053a0dd47d28737076a010401c87770c361b0c1d38f67087a1502020c58500730074003873706ea0a7430d86dc804f0fd42cd40238d8646a41b4902505e607ea00ec3f5000e0764004400787de0fdc06d800900461ce400e803907ea001c17180a50882011a011c023072e008c00e80070072036c00483f506ea3724020812b026a009c0ab8471005a0a5412b835900a5010600e858c80470074003803901b600241fa8dfb016a099c139858d07d6102a00ec01d027a04c4011858101b6002439c837500d2232c0fa401d8046036c004873906ea01a46fd80911dc6099c00e88cb0aed008e06d800907ea001c0118131027a04e421c82670401008e00380410072036c004837507ea37ec053826704e62114011820d0956163c6fc88a3009e36b4885402381b600246fd826704e6211400383f506ea008c02e88b902ad0176686815d038207e43aa83248047036c0048dfb04ce09cc00383f500720dd421c858f0046144437286b5009e0c940b28450809f0b5c2ac404184ea0d0201cc0db00120dd41fa805d05c61ce408d809500720a640978709008209cc093404181b600241fa800700ba046c39c82e3012a00e4097870905320dd4093804f0082051a093c2290e72050408483b70842082c1599072812b0dd47498131027a025208dc0090e720dd46fd809104ce09cc44287090d02085408d81c080bb036c1fa806902aa060c02e852100760474201812680bb036c0aa8183000e00241ba83f504ea2fec30a845b0b1a04bc095805d025e05bc44c817e82df37740c483b282ab036c00484771bf5046e0b291de81b70fd406d800702aa046a0acc7330bad05561ba82dd0e661acc59f810108321ed437240db82360f240b78587000e046c0aa811b02b204e400380db0d66099c1bb86e482df0564003811b1cde14440b781930bba176c36f8b6082df16140c241598b1e046c2cf800682931a544d0412790aa204415a40ed9f7a1522052c27506822fec30a91bf08a6116c21b839900e71c2c321845b0c6501be6ce875e800f0fdc1f7800680371c0c38282af04a9001e00d800907ea001c039809100d201bc29b8403016605ec18c815902de43c419d8148812300247388dfb04e6099c39c8375084e10bc14c8167088a37fa037c01b000e1604037407380e603b4095801b00120fd400380a501221b64093826702f6021c35b8e471172093a093c07301da04ac00d8009000e029404886d906ea061c0bd40ed803600240038073014a0244076817a821f0d1437340ed801237ec13386d906ea230c16984df1a1a05740768703216243f43bb40ed8012230c6fd86d905a60dd413384df1a1a06dc0ae83f5114612bc36f80ed053201d406c86ed0a2e112a076c00907aa0ecc35b889b0d11024636c837504ea381c095811301223652052c01b0272043a039c58d000e006c037c06f026204f45af800905a60ba2037c01b021d00e6004839705c1001e0528397003600241fa80390e7201bc03980a502f60b8c400822906ea0b8410883ad000e08a4400821102421c2414c825a814b006c0048dfb04e6099c01c812706ea221410a88b908e101ce037801b001200e439c837504ea0e641708295053210fc00d800900721ce4037827506ea02941cc406f8036002401c858107ea0dd4034810f0afe3a4c08e919b026204f423880ed00e500e600d83f5016600e4037811d00d2148418c888b05d9048642b88a280df006c00483f51bf601a4059803904b20c642908a1d149e222c037812083171c4c60a40398036043c1cb801b00120fd40c5816f021e04f409c813105ce11c410088a10b1e00e418886ed03de0cba01cc35705ca064401c418b8036043c0c1c13d001204e409882e708e20fd40c18267025e223406190e520c1060e00483f509f204be14a82991119) (ReplayFast.packedGroup 6 0xa740f3402385ea008a0aac9c7078627b20a7c61b0ecd051e39f8854827b14c444e41398b021e32098c00721f104be2aa841e824f1c9436a411b8e82407a07ac72505dd01f60f6807c81e31c9418f40e385d60c22070c6c32049028e0518f2b0dd9036e59e85d10c89033634e91148197259c1e689ce819346fc08987f7015d02fe70584090b1d02f630a868d0fe6447205ad06b13a102ce860894a81071c0c38583b50166057404140b38e12198a057c45d08aa1fea053c55f0c19027e3e68630812b45b40de40918d664472043c20501b101fe113822f01c901e6127864909be152a038c38307f5010e2558aef05521b44277832880730a7c17f8fa520fa05846ee40338d62186c37391d31f2a1e5200cc0070736001c1964015807225aa000c3f707de005401980190002010c00a80bb000e1edc734806b84a2445a034c51503e5010e1fa801500d20fd4000801500d6010c00380710e661714165858680e3000400c801500d637ec2e2910880d7006400a804300d601c4000873306ea001c1d88159012201fa038c0010e660dd48f19033000e0ec404f83b90f52053c2c2818f0a823d54609832f06ee0602035c00106ea00643998dfb010e01e2021c00100320dd43998015000e0ec4021809f00d5010e00a800100320ec4003804305460a92021c00106ea37ec3998078802b0fd40008071003200540d580ba802b0fd403880010e66006404a8043002a014c2c34015800e04e416580151c15010e04a8397012a029c03a80710002006436187331d5e1d640f281990c0e010a053c3af00e102560388001003237ec070812b014e025414f88b90ee5025600080191bf60dd404a40a7917200640008dfb02720dd4070812b07ea1ccc14b409583123e92038c0710002001c00c87b721f202ec12881d680e3001c0388668810f37ec09c8733000e021c0f2875b212215e4629408786ea001c272828d0af241b2038c07100020dd400c81590e66001c043884d04da027c13d84e52122032406b815d0ec217c433c849f0a7a1c3a043c001003201c40038dfb01c204ac318808384a219e406482a480f306241dc407180021ccc1ba8019077206240038669000200641ba83f51bf61ccc035c77704da09ec8df820e80330fbc00c4033800e01e200cc3f5003206ac0194069800e01a2019c0330032186c3618fd280330004003801900d6091442690911d5d01ae000807100321ccc003806b0452021a038c007003200cc000873306ea3a4c2978251012a020a00cc001006600641d083b105062cfc35980d9223603fc3724019814e0e5c00380a70cd200cc0008733003201c2053c0a70b2200cc05780b18d66342a057c0070cd20004019873306ea0ee430a8562814f0fd4019852f00020dd4749800700d6092c053828101c6413a053c0330a5e00041ba8e930c5a154a03cc3f500d100ce019858c80e3185441081128067163c00083750e6600cc2a7870f0c3600cc003813100021bc40b6854f0e660dd4146403387de00ca034c6b90b720d2a019c03300d2469a019c58f07ea01c4003807900d61ea40a7870900d2000401980a7006a1502019c0710e120004399837500661e4c2c6403380d601e400380710e1201a40a787a9006501e6038806b00021ccc38486f1017e09b43848375000e1b7403c82a4814f1bc4399854d220e0d4c42e80a58c0a190420b875c80671a242438032812302442f7836101961a9a038c0710b1902560038094812303041c2407180e200043998553012237ea04ac765212102460038c1300a23b22043d091010741b43ad407180020dd4399870f00d618b4058406b9bf60002034c3f507de0004399837517c601a438486dc80d31ccc8ba917b0d963aba000c3ef0001011e26483c4807300e452c4045825604d40174043846e3022020c6cb0d920362012c049062900061fb802500021cc402281a9066e446a01cc349134100960128001000e186c3618fd30d8645648d4402d85d6126c3c440198c2a46fc2348d8080030fd4000401596be184c0358792800306d41fa8000801300245008729140d0026395872d1529000600480010b5e05ea004c00107221f7a000c0070e3e00041cb8dc8800300041cc800900d200540bd8007029e1acc00c85d5008e179c021817303321c046bb8c330dd50056003814f002a00b402085311c16470426286ed1f5233645ff8c33107500b60168007007101a6012839904da185488b91d305f500960038025059a0172012c00712d6001c1664009801200542e28009004a0056003866880130e64000826d002a01a42888e6f068e00242e881af071a128c03885a880d31614041806880e308bc7d48106801318540044069800e161413d826d0d6618541aa911d00561f140348ce70186034c87a8d6702e618240cc401587320004038801481072cf42e881af08fa1212038c0070b0a185470a80711c2a0d8c79880831b022c0c26380f51ace03040e084c1057e19ca041c5851c2a18547084015800216141cc86151c2a0054038c17d1c2100561cc8e150936001c00085851b02111c166801480d3391c4f582fa80bb19ac52a40418d66446c37290d519b203fc86b8366805b1acc0c08703222e1a1c2148ce709e644e42f7802d01a60bea012c6b31f3a067a00ac97f12f2246c3f789588003001c00a80010732))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa051c207003603dc00f90b902763f3c42c81330b0a00bc51e89a114aa23b4237869b0166028483d82bb01461cfc04683fb15a2215440e842514863e242e985cf0c0a1ff207bc207041603ba079c18707f503be09f8a58814b02941c640438c2a010a073c2910e9d03763a085b303fd03267e7861503da032206ac7330d66040404887591bde1064208917509e616842f740b39f9e02ca01fc03f1cb9033e7e78e170f9503267e78dc90fee42ec3558d80807f09dc01f40058c2a001200dc00d003502b62d98a3e8157418c265403f853a0e9431e91030a1d007e39b8edf003e033a00dca4913a6080400d80c9015a0ab401f85e11296296474b8286807f006c10080c90e6602b41568a5907620c141a58483129626848568a5504be11bc2c38733055a14c410680ab007e2e8c0c48ba9057a036407b8b00819303244e940cf8e6e3b7c72e843300a2450a064c0ad00360ab407982070142252c4d0822312661cfc06487390a6e058c2c08a37024615b4067828d06fa0fea064c01b040e0ab411189a107961c5c05690ad019215b406a8a55007b1cdc76f8e5d0866078c01e40d58e2e268411190ad019215b446488c51296059c51b853108ae06042a940ad93a6080400d80ad040e0ab452c834b1296290c52a80d50762178c399810281ab42b42d9852d1886206c4118fdf09364282056c9d301e6081c050801b055a02b42c3894b0446290c499907123de28dc61d80311bbe033c50b849b06fa2fdc3c4824d2181012602480ee819f3b7c72e845b03c61eec13e40ad80360ab4073820700361c5c15681a30bda163c4d08223215a03242b68457025a3b7c06a8c5714aa12042378b110c2a00ac15e8bb6806304946f081728037274c067801b12d603cc01880dd0a6e178405687d31f15037607980310b0d02ce39981010122104461740318862081c29887330c2a056406e87930a7e21641c0837d0c7a067c0fb401b8e2e033c10081c1003626344a48985131e028439f891b006225e407e87390a6e048c4ba813706fa3fe43e180b2826f18540d641238d360c3207ec979131e07044c2871712f603247ae897510ea07bc203403184022634067803101cf16044a5403183822614050898f129225ec064897508ae00c2064c69b017f14040db401b819e081c00d858701e63f3c6e486150fee360413b8e910c8e1aac1be816a803f0a74219401b819e081c00d87390a62185406487f71f8a0c1c258850e8037033c103801f0e2e080409b80a1217204cc7e7802f017e111c09c8c310806006c2d88dd70936039c4d58a611fd224e2073c403134216f44a2805714e1006e05085311f9e42e4099802f02ba18f4204812307c630c43e180e71b9204f485d801b095e16941d9829900ea036424c80fd033104e64d0907b11da3fac15d41378e2e2b1c0ab8a96803f14c422b858f1e8e382c09c80bf026e007a0abc48f003a06da067c9d3019e25aa081c6b301221d642af917a819f033c10380f31f9e0ec408185910b0e178c17d809082073f3c39990b90266179431e86150e1d03ce1008a58819f25ac1008157040e296452d8fcf0206033c10d81a6819f3f3c2db80cf01e640246e4861506fa09dc278858681e716dc0678fcf1c2e14cc10a802e819f3f3c05090b9026617942048211005e03cc0ae8dc90f0636043fb8869017a17b406783b300ea066411b8ced0931040e5218717020621044188fcf0b6e3f44516821b9c2e14cc0178211042b1fdc2c342118a66102416c4157840229640e08a4f01420aec83d8a430b6e268408182110d3623b40ab859084231c5c7f388fc82af185422b8df70b1e3d1c13b87f702ad083e0268634840319ec100420d8a623f0c7f64201801a08044b5401f894e007a105c737081908060068200840f070452742018382293c09f81fb8e6e184c72e829d0b2e195a0fac71713a500fe15b82cf17462c04734803f174a0c045a341ef8d3a06ae30a8aee82cf16f47ae81ab1d8e21d440d881d0a1213fc2038751101e20cc3528e1f0bfe049463840658b7a17f470e8f5e807b36ec032402b848a1fd200bc0170056059c29d803d0d5107b61be81ec827b14c430a8793027a14fc31e41ed8c5e18c402884f083cf0a148a28fc083cb0a942bc80aa83c7114c22d863c83bf063c25941d785420eac7a741098e6e04220e5c3f112b1072607286e483830704006867512d5070e3b6880c818b0314252850b0651055e7e2815681bb0dfc14a8c1304a603720e0c00d03921e0c0e040ad853a02b41418e970d720ec436f85e90dd203e459d41c1801a19bc52c41bd801a232a0dbc73f0a89004602480108363134c4a241af8a4a1ca41c541ad89560c1a0d5c5250b7a310a0c3c733030d067e21a8306832b057416a80f2830314c41b280359bda2bbc01a8df90f2e08141ef41778e6605dc0c041099f4a042486140d5807e359c07c84d0807b00f406a40a58de21ccc05240d588423fc406a831682ff05fc06c41938eee00ba0c8d09112ee1baa0b0c7371f4a0ed432d81610491063e14d8f9e831310643c7418788223cca0c2c0fb020d0166112822d03be133404484a500b1060e25581ad0b5505fe02091b482e7068473941718a221ac47a890c682df25941e888f682db003482a41698de21ccc02087591d5e176c2074165889e15220acc7330d86) (ReplayFast.packedGroup 6 0x51200dc26d00fe0a2200cc375000e0e64136827b00fe13c200ac0190009003e0078004801b0014000800d000a0dd400f801b0f860054309837504da0fbc01c4015800a003439b801b002a007c1ba80451a5a0e5c31a401f800a0dd400680150212006c14f86130e6e1f0c086836b003e0fdc1078140803f0fdc4104015800a000400f800506ea006c1cc827b04da0fbc00686130e6e00541a8823302c1005600f800d0e6e006c00283750732184c1f7826d00ea075c00a803c803f006c006800506ea184c39b870f073209ec13685e50b19003600283f7001a00141cb800d000a006c00f80070042009c09a90d0804f0b4472686328043001c39e82d100c1007e002801b001a11ac09587dc801b006c002801f001a0fbc0008021004e1614239402786ea0e6413683ef07ea001c28881910056015c3ee8705004e0652015c511231a1f440248c9f004e031444081df0dd5008600f800d003600142c283ef08e6006c0028375001a001c000839904da09ec1fa83ef0a661f7404b87050e06010c0158194801b163400f800506ea006c1cc827b04da0fbc00083f5000e0084865862d08ae00fc3f5800d21ba0ecc86c810f1ee500361ba800707320fbc00687eb1f3201dc0278f190c0e25ac24a8932809f474c6148120807f01dc1b1803f0fea2c0a01fc00d009d00f62bb862e803f001400d80010b1e161c1ba839904f609b41f780070bca432c059815d0be1003e00381c102de293a002c00f07f20294002858303820014052801f077a00f4309800f007e3b7c0e2858517ae462a01fc01f000a0294064803d001e02d401f80ef0a4a026c37886cf00a608f407080d90e8208bc04186410132183426684d10b62126c22385948137007c064803d016a00fc077852504461cfc04181c1014a007c1de8613001e18bc2238e5d04f22a8439287370a66078c04d84e102ba03841db85c11dea0ff40e14083816e15b201ec005014a160c00f80a50196003c0e083bd019211bc394803f01de1494006866b007a24cc4a98447024a443440688190aba052c04f825909ae072a01fc0050b0a029201ecaa1014618d4317906d04f2020a002c00f07f2003c0098587007a003c0028e5d1dbe184c135827901b5001601e800f1542007c002800f007e0ec4399803d12960a94051845508ba025a01fc03d001e2a8401f40c9a15e28f201fc00f007a00fc00f894b026610246e48279005e05741f880b3819202ca002c005001e2a8401e4005801e004c00240f38b6207fa077d0ab146d03867b88a42800b161c01e800f000a184c7a680e10c5d03b638881f481c3184c06dc4550f21028e31786170145032e0658a54800b003c009800f003e00f405280050b0d02d605a8a5881931c040c682a50f61025e31e809680af114c0f1845b012d001601f8057026600bc31e840902ba0a3404f873307e20c3c00280b383321e8403a8df1076500163808004814b007c4a5407f8e12185c03f40a38c5e18d438182790325026e550802f04f2189204bc02f02ba1ddc83683b680ff1ce431e87ed005d015e13c845d0c6900fe3848f4d0bc900f600f81c10779007e006800f0ac2081a00dc1c1001a293a00ac1150e1d003e006801b001e00f439986f100ae005406d8176802b00fc00d801f1342015c2b6869b001e00f42c28a370b0628f4115801514b201fc3fc838d0d3a13f480d876b102501fe01f801b003e290c3a08585146e015c2b689a10d36160c51e856d0a4a407202bc01b001e00f400f85830b0a025c103403d807e006c24e800f040e00fc00d801f014226841118a3d14b21cfc34a803d0b0a15b47a58a3710ce205480d403d807e007c103800f014200f44d08a590d2a088c51e87250e7e1ee47a58a37043a3ff200fc03f1295003e01f801b093a006c00f86f10e66081c01f800f0f920ec48f1894b01b2161428b822f071a0794079400f803e003c1fd841101c1003e01f801b040e007c4a5800f126626842b6808d14b2005451e83630a06015c7958b69169611bc33d898880af14a45a6400f8e660fec3dc84110586061c7578343001d007e01f801b1296160c02b801f040d015e00d803f1296160c01f801b040e252c51e89331342015c04d807f09fa14442b6869b0b0a28dc224901b2032130a03fca3d1342028c2c2856d146e1a6c292807f0445028e51e8223074624cc7cf85850b6228dc051874d0d3a1bac66c90d5035617da051c52510e221cc407881d0a8e3b644f0409b9342296434a8a3d04460e8c39f85851e9628dc10e89d280af006c305801b007e252c02b822f044e1bb486a90d719ee0f6202bca590cf6013a007c1e5001e0e541da404f931219944c6403f840e013c01f820701de0324027c2070036026c02b801f009d015e39986f10c31013e103809b0146006c050858d009e28dc02b899113b6275c4f185250d3601fe39f901c80af3d2c51b80a11bfa01fc4d58a9b14c224e439f869b08920234092886700ae2e9c40a849b033616b4076407f946e01fc0508f4b1b920964052873f0df206c2052cac5043a1a6c516407f958a28dc7e789b5134e11bc22483db0b62210c6e490091b023e2413b8078809f0d1c7ce8dc900fe1ad4255804f031d026e10381fb01dd025e11580a507e61ccc0b486151102025c289809b189618f4233870f023204a2055d15716d2)) (q (ReplayFast.packedGroup 6 0x12ac12080350d3a1c14386853103e613f402740b78b7a02dc4188c50816f02e439f8823016e334c55240bd817602e42de80bd08020014283804f0bfa1a74418882319a606ac50140bd8a0e03c205dc0b90da617e424780f1080200144fe40b98e7e049a05bc7131a6d022e045821903a501962838064816700143b840b1800a13aa053c005058102660028ff2812b00147a140098d76002200ac005002901fe002900c80071b140014079800a0caa037c69b0985019e24d8846808301fc6e4400f800a43ba005c5d106d2002c1c685d1001e17148b6818302f9003e59e807900160e340108583001e019c3828733229a38ac0204067967a002c1c680210b06003c03385d10eba026406c80f9000a106c7c4883a8083066407c804080cf174427484ef0b91003e005838d00f213bc2e8800b071a463c00785d502fa019c04a806f0002050a04ac0951e3101be000806700f2003c005838d02fa06fc2e885d5231e16147108f2322da03fc2e1868300dd019e03c83ef00160e3459e833300ce1b2c1618151014d01e62e8847d0ff210ec3af8705229a3894344400f801e1c140ee914c801f17443ae800f040606cc00281ea801f17443ae83f300f2001400740798ba216ac21d800b071a13bc2e284ab1c4101be18d83fa801700142e2800b016e17443af875d0e0a45340fc8b3d0081002e05b81fd00de2cf42e8807900160d1427a841b1e7208c40008197014f1af4021407988761c148a68e2508761c0c344406f8ba203ec037807907e2335a03cc0fb0ba21d743af87050672169c27a807880df22d40374079967a1744083800b1f5a4532039c51915a501c61b781ae80b3436c31840518b0a0082012c561004901262b08042807f001426c401980321564038804901f6006430a851121ea46fc61980070c5e385c372805908a6072405983fb03fa07e401f40498c2a006428891bf1f3e0124028800706b618bc70b86e506be114c2ce81c90c06028410280b307f600fe341803e80a3012430a80190a2243d477580490032144430a90f500a20d84038c1c50031014600c8511099a12ac7cf87d100a200e482e405180920d7400c845308b6185428891bf0162029c050807300e101262ac8019829a0062013c69b10a900961fa80428033006430a8dc91bc602d4012868d1c2a3d941f280490e1e446c0134049908a37f2012c0190dce46fc376851701ca18548e9862f004a2f5c86680490ead006600c86151b9218bc0128bd71136445c88e80bd06463c640028d32803318548df868d1bde1ad43718dc90616014436f8019213901466e486150d1a0c2c87280c106c2462c6f786151b921a347248007016a18543178dc900a2111c7b286b3237e00140108585185620fc16087bf009a01e41d1846f09f60caa053c60d014e122a05bc22f004102d62c1802080ff0eec88e4069897601a425588c304ba054c345807f03721adc07287b50add02ce22c86ec80d312ac1f883f307ce345c2d6853100d20d64194406987ce16b4298870507ca01a2057c581004101ce1bd85f100e502a600289f8814b05d4010402b8e4a16f4292873f0e2a3e1403181b710ce195465181e901d2207c26d8331020a156a010c02b0041028e00282c6813f1c4c34c80d08137435466c861e8133174421d83450eb9025e3c585ec811312ac20080890d3a0ea434585b105d62124664837281131c9c200874f10e21f8c1b9815f109d020e33282c680ff06ec12740778e4e10043b440758b6e3a0c066865480c3001426a40578e2e07c2015c0070055014e002883e809f16f467c8406809b00140aa8a3c809313b43c040478b2617b2022c0051f19010e00283be807f0e0c1f64025807e00f404486ed0dca3ea427a867f0c5e18c4758843500a200943418313008e43c402283d30ba60a4c36f8049008607842a88e1080931e5401386cc808f16940c2860c808b0c4c30685a9186609a426f404387f609fc1f6403f807a13a430a8d811b9200fc75880450a2e2f5c8e985311e321abc0dc80430afe011c8638026808f1a0c1dd40459b023724028843509d23ac401f861501122f5c676851b0a623c6407c8043008a0914355810b0222011c26e81991fa9011e3239066808b00146c0843509d218546e48eb117ae14c401f8f190086307477f803d0e763724022826904da0efa022c6151b0237242748eb117ae14c401f8f1900861cd428d80ff01f233b400686ab0b02042c08886bd16062bac3e788e080871c3c60981170d5500fe27480890c2a00fc021851b01f236046e4805109d23ac404484350c2a00fc01e804321d6191c0068bd70c9e0f4c2b390a70cb2159436680450aae195c00686bd0419011630a8ead09ba46644544043a3a6187201fc4e91b023ac42e9902a807b339c35984f31b021b943738eb10bce193a01cc00500020efa015c005008d009e002873a8037006c2cc4021800a0f0200fc0050f7d006e34181da80330064003824701520fbc7a982fa8033030c1f78e46802b00541e240178a4a02da00ac0070781003e06180c1083500360618d78800b06f400a800d000a02e4006800506ea0054822800f1c0202ec14f804507de00041cc807503ad00560068005002a005c0988dc8802f00140068015002e0064003804d0035005e002800d002a00641f780010e7218d400b8625015e) (ReplayFast.packedGroup 6 0x3fc08140698e2e21543ea838f04b201a208ac0b10995019600280d900ca040c1c480a702060394089c6950e2e0e240a387d5015e0dbc082838f04b2098c0228e5d02231994086406581b2040c03280bc816f044403f4065815e02dc34a80b500ca1d0406f82f080cb0e2400780af016e0494043811100ca00ec0cd849b022601fc01f4113811a1e8c25f410f8e2e21543ea838f06de0392081c3ef01d103fe1c480a280ab33a401e402d90ca37244048259097e00b402a404181461a4c01f4039808200fa003c007007101d63a08867104e01d205dc0bb0e1d03ae34f810c80eb183c379807481bf149c05b40d781a20d3c07240cd889a011202ec2eb00ba21b2063c10d0cc20112056c103015a0332014c0b1105202cc01d802922c90306040803a8177164c2a0404b8b52012a059c5ad009502c6255804a814306ec02540878a6e012a02cc69700b1009e38b8026810b0214043409b806602c204ac7430639022600680a080d3044c2238cdc8083001c04a40398066022200ec0df0165006e34c80d8801b01042ce800500720fc488d800d082a1b8c3af80c7033a1c1c06080d3010e0fb404d801d0176006c382806900020be40f382e480d3003420a80c7003a446c371819d0ebe1c1405d85e70b322fb40a88552801b007407580d70d82416c20987310ebe17bc034800c81d7446c2cc80ff0d5d01060208045021e198408640c9800203a2035c37106de032201cc039021e2f6c075806b055504462f0804a821f2cfc1a5401d80a200540d24017803a005a02ec01d00b9013e00e804e81530074054410d803a2952085c01d091d042600e8402812700740494107803a47ca082c01d23dd040e00e8a8e8203007446240fd803a285a07dc01d149103e600e8a5881ef007451640f1803a24f2077c01d123903a600e89d281cb00744fc40e1803a26a206dc01d135d036600e89a081ab00744dc40d1803a296a066c01d1571032e00e8996819300744f340c5803a265205ec01d126502ce00e8944812b00744ba4091803a26aa044c01d12d5020e00e814901450206298804a80ff0994025403b8b4e012a00fcf190095005e1fc83890042001402283f300fe100c0538a1713f20dc43938017007622a400f403b8b0a014c308842b0b06013200bc3890042011401d8017014501fe1c4807f07e601143308071003d005e0028389014e16142c18053009a005c226803f1f6e27e40258089142d0196792804a80c31404682404580c2001c0324037806e0132005c00b0095007600e86770146020400e8dc90cce0114059861523161ac418190e6808b011400ec0070cfa19dc00e8968810319c40b6800700c101e615184dc80e3076474d815880bb1a7434f805c8097012c03c4059889e18ac0b2404b800e00cc4b0402f873e40ba00ec005000e053c0404015802a024400a801d0ce200044e6401d81761ccc39780010032020c00f4015800200543978667003d00560388dc9017601c400c8015007209c400e800b0e623eec3978a55016e00047a587031b02384422381d107e600bc09285491022017c03c402f8cca250a00ac015017601c48df800b0e0600040178dc91b02016404a86890f121d4c365804b249d02561878cde8097089c117817e805f02ec03891bf012a1d4c36486cb005e0324306402f80e202ec005802f017a1e22017c0bb012a1b2c03891bf0ac21c0c3418dc90a6601640e8864105f2012c0ad802e812b02ec038800b1bde025405ecbed1b010256398809500e237bc24d87030d1202ec3978a55016e002c062833d017a1d7a062c0711bde12948df80bb018a032611386be818b01c46f7849b0176002c3978a55016e183405ec5b11db2206c4118d8f148501c605d80c50d663e74398872f018a1c0c359868722ae1ccc88b8bdb017a295405b888b08be11bc5da8add17a218fc3308070818b1cbc0bd4071940a01c454840c38002028a05ec7310002013205dc7310b0d024600089d281031f04019896a807b014c003803312b9006e05d90a108861acc04880191b02115c89d80d500360244850803d1c4a0cf478c80811ae902ee30a862f2142110c35980910c2a46fc05c87310352001438e913b067a106c22d82f90cb102e600c8586816f0004029407d9856404c1c3402b80fa00aa058c07d1901027600c87bd0b1d02561c4804c8117049408f838e80bb46a452a4033812a0f1c019867b14b100ce04a83c70116274c1fa82ad006602541e3805c812b19f405440178e7e005a045c2ad00fd0106359804080970f9c1f0804a810f13b40434081812242841f0803c80fb2324002807d114a227c1e38007112901f646480050786229203dc001001d01960b6809513b9016e1388042809f417c0978a9a806f001c05840358b7a1cfc01a81ff006a12d4282804f0d461a842fc85550da61d2403285ed0a3e164c03d82170432084c02d80370bea2b6c102820908022b5c03e8ad480b713cc27b8ae115be020402d842d04dd01ee2aa87490bf201942f68593006a12d4369851f0dde141402786a30d421c942de81c70c022b644188833105e3da404e879f100e20745ef84f309ee05d403d8c3908462b8456f840500b610b42508803100a320c3c3808b18f6156a032c035096a14142fc85bd0da60c8201ac0bb00ca02f405c87490aaa17e452a861b016e))) (q (q (ReplayFast.packedGroup 6 0x13c0848045071201ac00b80a7009a03f4007875110e22d5401f846f021a007c00ac7130d321da400a40038012002c0038045004603f41f880d90d3203a40138081014e1cfc057804d00421c4c2c2800f0b7a00a41ce8611021a000c030803e80530114389800b000e029c39f802301fa0fc406c8699000a03a442a86fd0dfe035a013c009015e002c003804d014e1704296802301fa0fc406c8005009e011405e80e506de098c34c873f0e26219442a809f0caa046c42887c70faa126c34e860f071e1a3c0e680e280470024057800b000e0134053800507ae041c01185230179008e002800b07ae041c0048007014e0084022858500371cfc00480af009a003c3a888710fc62d54074803f2226066c00d401d8016029a00dc009010202c40594003800602bc04080b1012e004e05880c0801b034c6204009801a03e4002801b0026016401e8389020a002400e80d10e7e03640728063022600da00ec0d90e2e0014072836f003a0b6c3ea838f04c601a4022401d80021d0405882b102210026004874300c9002602c800501ca0e2400d8105007a1c5c009874710ce1fa440a801d0012151a00ec0d107e203f402e8372801300f42928527001200da00dc00507e6004c006805501fa0074083871701f203940688727003603ac89b401d80aa0034162801d003f0fe406c401d85fa06d4088401b8e4e1d0c42f91370fc21a7411c8372802b02c430d8db50d1a1a7417580e6801b007400c8045000e03a400d80fd001a034439f80151e96004c420885f10e21f840028107008603946ab872705d644dc34e801f04c2062a00fc019008a098c12180d8803b02a400980071e9600f400680d1003603f407d80a5003a00dc39f884110e2100403b80950846021c0cd85b10095006e00680d10e7e00f400a801307e2009c8018036802b001c01e801501b201240664015800e03a417e800d01a21cfc01e84471e96004c00d81050e8e1f6400a80fd004e018c01b4015802a0a3a00dc01b0079007607a802a803711340448044802b096413186350089004e0098033002a009402286970071005601980d90d3600e2009c02901d2007c00d802307ae0054002810700260074022800f00a60fe422680bd221a00c4047880d01ca01345ef8b3300fd00a61fa801a803f0054068401380460f5c00f8015003a011434c801301c2035444082c9093602c42938045089a0f5c34c87451152043430887231b820e2c0d0837101d20fdc0774013803a011400f802302e2004c1fa810d01d20dc40298611089a1d140d7804c8047007c00e8023003605c4063401b803a006c0224023802a0074022869900ca038406a80cb01b6113401380910a4a30b42de880d000a2f7c40c80c5005e1d4200fc01d004605e200ac0150115007602b80050052009c020801f0052009c01d800d083a041c02c806b008200644548615110221a408686310c5e00f412c90bb00f217cc223801d0936395443888231d06026202cc00701d1007e30a801e80af004c0144041808201561fb80e880830fe41c48089010500ee00a80f88053005405c80f8802302c46f786150d1a0cfc3198115099e391c1f98010804700541fa80a2802b1a5400a80d8803f021c0144015802a0fd4074401587121a440248044801302dc000c00101d20024045806d0a0a005405780550082015c425801f0dc21994337869d021a011439786130ca230446f7401f8082000402a80090e8601b438b885f0fc23cd44048015015e022c002804d01ba1dd40ff80810b6216fc2dd810101ca00ec00f849b0336376c8898dc706020ffc04d4015800200fc0008f4b0012022c02a83d70e86002c30a8dc900a6016c224806703a1002e045866f0089002600680010146000403d80150012010c02a804507ae01c432e810c8013000400a8f77008a01ec005800500aa1d0c02080e906e2008c009810d001215c4026401580f618540058021000a01541eb85831b021614000801522c230ac03e80ba80ab000402a800b001e022c02c8055001603f4020800100ca0fcc0398867102a202c3d2806d004e003406c804d017a023425f849b00ea020403781d5016501d602981051c3d01be433883500e9015602a80bd07e603f202ac00500ca03f401380590082015403980c90116028406c88671016215407b803701ca01bc016852d069a189c02240a18a0a03da039c00101d9015600080e90002003c02c87170082219c40a806d00a2037c02a405981fa000407487410016000400783f3017a019406c806500da0fcc0508045011a1d0400586f9001a03e402c8505010214ac03940a180da02343a0800b07e60194006852901f21414039407580ea2662045c00d018501d6433880b023a02042a9844702163a1425e81cf093603c4079803a80db000401f406587e203f2020c00d00020102013c3f3016a009a02cc38901b2041401e8263089e0e3c41e87d7102a0162013c00501ca040c1c480af020a040c1b78065001a00141c480af0042010c06c80a70e7e01d401f80270faa0e3c12c8263008a27ac72e86350c620cd4385870300da365203ac065001a040c1c480a70e4e1cfc05e800f01b2010c057805306de1c5c05080750d3201146e48259011501d6293873f00ea2142050c103000a021c45c80b101660284067804504c6006c087406580ca) (ReplayFast.packedGroup 3 0x1a5c00480af006e1c4c006c0bf01f5000e001800b008a1c4c00480af001a004c01b80d101b21a640114013800a002c1f8800701d200240578017001a02b40238003020e10745e5801d015630448c5400d8012002c00d83f10102005c00a80af0162004c0598797001a0214194401b80b20e2400b800b008a001405380fd020e006a00ec01700160e2400480af0126029c026800f01fa00d407c401780a2002200ac05507e6005c00e83f90712002c00480af000a013407e80d9001e041c00a402380be2074212401d8712007200ac04506e21c9400a80c6803f03d4072400380060154004800307e6002c0028107015e)) (q (ReplayFast.packedGroup 2 0x1c5c06c8009015e00dc00184b50d360004068800500320032002c0d9002602f425a800101a21a6c0748717001202bc01b83f301fa001400f800a802703e425a800101a203a438b80090026014407d40138e7e1a6c0168002801f000c00480af0139002e00480210b0a003a001c0450016034400180f7002e) (q (ReplayFast.packedGroup 1 0xa000c0070012000406c800501f21a54074871700a21d0400480af006e03ec283823e8003000c004800101ee115c00840058002003c07b400181d2) (ReplayFast.packedGroup 0 0x1004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30583 : (runProg 6 (evenMask 217) (s30583,get4 s30583 0) p30583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h94 h96 h100 h108 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30583 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z5479 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3997 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z913,(R Z5788 u124 124),Z913,Z913⟩,(R Z1815 u100 100),(R u117 Z2758 117)⟩,⟨⟨Z386,Z4849,Z386,Z386⟩,⟨Z1079,Z6799,Z1079,Z1079⟩,(R u36 Z2041 36),(R u57 Z2948 57)⟩,⟨⟨(R u28 Z558 28),Z5178,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1277 121),Z7241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2272 108),Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z783 u32 32),(R Z5584 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z1603 u96 96),(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z296,(R (R Z4264 u32 32) u96 96),Z296,Z296⟩,⟨Z961,(R Z5821 u124 124),Z961,Z961⟩,(R Z1897 u53 53),Z2833⟩,⟨⟨Z453,(R Z4950 u124 124),Z453,Z453⟩,⟨(R u7 Z1135 7),Z6890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2081 u100 100),(R u57 Z3022 57)⟩,⟨⟨Z609,(R (R (R Z5245 u32 32) u96 96) u124 124),Z609,Z609⟩,⟨(R u28 Z1349 28),Z7467,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2332,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R (R Z5626 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1703 65),Z2632⟩,⟨⟨(R u71 Z320 71),(R (R Z4458 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u52 Z980 52),(R Z5862 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,(R Z1949 u46 46),Z2860⟩,⟨⟨Z488,(R Z5049 u124 124),Z488,Z488⟩,⟨(R u71 Z1172 71),Z6938,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2131,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z649,(R Z5338 u124 124),Z649,Z649⟩,⟨(R u28 Z1397 28),Z7726,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2413,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,(R Z5723 u124 124),Z881,Z881⟩,(R Z1760 u100 100),(R u52 (R u36 Z2669 36) 52)⟩,⟨⟨(R u7 Z339 7),(R Z4766 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6653,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u7 Z1993 7),(R Z2902 u64 64)⟩,⟨⟨Z525,(R (R Z5119 u32 32) u96 96),Z525,Z525⟩,⟨(R Z1229 u96 96),Z7059,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u108 Z2217 108),(R Z3263 u125 125)⟩,⟨⟨(R Z700 u110 110),(R Z5410 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u94 Z1475 94),Z2439,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z5506 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1578 u32 32),Z2489⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4020,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,Z5795,Z917,Z917⟩,(R u52 (R u36 Z1821 36) 52),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1101 u30 30),Z6851,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u36 Z2048 36),(R u121 Z2961 121)⟩,⟨⟨(R u108 Z576 108),(R Z5185 u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1288,Z7294,Z1288,Z1288⟩,(R u108 (R Z2290 u100 100) 108),Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R Z5603 u32 32) u96 96),Z795,Z795⟩,(R u1 Z1663 1),(R u52 Z2576 52)⟩,⟨⟨(R u7 Z304 7),(R (R Z4370 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z968,Z5831,Z968,Z968⟩,(R u117 Z1903 117),(R Z2848 u53 53)⟩,⟨⟨Z467,(R (R Z4983 u32 32) u96 96),Z467,Z467⟩,⟨(R u7 Z1143 7),Z6895,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2091 57),(R u57 Z3032 57)⟩,⟨⟨Z625,(R Z5275 u124 124),Z625,Z625⟩,⟨Z1381,Z7515,Z1381,Z1381⟩,(R (R Z2344 u110 110) u125 125),Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u36 Z1723 36),Z2656⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z984 28),Z6029,(R u28 Z984 28),(R u28 Z984 28)⟩,Z1963,(R u117 Z2865 117)⟩,⟨⟨Z492,(R Z5071 u124 124),Z492,Z492⟩,⟨Z1195,Z6983,Z1195,Z1195⟩,(R Z2161 u46 46),Z3211⟩,⟨⟨Z653,(R (R Z5344 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1404 28),Z7777,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2425,Z3545⟩⟩,⟨⟨⟨Z162,Z3878,Z162,Z162⟩,⟨Z894,Z5740,Z894,Z894⟩,Z1765,(R u52 Z2675 52)⟩,⟨⟨(R u7 Z343 7),Z4807,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6716,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u71 Z2007 71),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z538,(R (R Z5124 u32 32) u96 96),Z538,Z538⟩,⟨(R Z1233 u96 96),Z7069,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u108 Z2222 108),Z3326⟩,⟨⟨(R u7 Z713 7),(R (R Z5432 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1485,Z2444,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z759,(R (R Z5515 u32 32) u96 96),Z759,Z759⟩,Z1592,(R u57 Z2509 57)⟩,⟨⟨Z269,(R (R Z4072 u32 32) u96 96),Z269,Z269⟩,⟨Z942,(R Z5805 u124 124),Z942,Z942⟩,(R u52 (R u36 Z1828 36) 52),(R u62 Z2783 62)⟩,⟨⟨(R u65 Z424 65),(R Z4896 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1108,Z6866,Z1108,Z1108⟩,Z2070,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z583,(R Z5206 u124 124),Z583,Z583⟩,⟨(R u94 Z1319 94),Z7300,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3427⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z805 u96 96),(R (R Z5611 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u1 Z1675 1),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z309 7),Z4420,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z972 28),(R Z5841 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u117 Z1914 117),(R u117 Z2852 117)⟩,⟨⟨Z476,(R (R Z4988 u32 32) u96 96),Z476,Z476⟩,⟨(R u7 Z1149 7),Z6919,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2115 121),(R u121 Z3056 121)⟩,⟨⟨Z632,Z5300,Z632,Z632⟩,⟨Z1387,Z7597,Z1387,Z1387⟩,Z2401,Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R (R Z5642 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1743,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z329 71),Z4619,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 (R u28 Z988 28) 52),Z6073,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R (R Z1976 u110 110) u118 118),Z2876⟩,⟨⟨Z514,Z5085,Z514,Z514⟩,⟨(R Z1208 u32 32),Z7004,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u108 Z2177 108),(R Z3234 u64 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5349 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1414 28),Z7802,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2430,Z3550⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z903,(R Z5752 u124 124),Z903,Z903⟩,Z1779,(R u52 (R u36 Z2680 36) 52)⟩,⟨⟨(R u71 Z363 71),(R (R Z4829 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1049 u53 53),Z6736,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u71 Z2016 71),(R u57 Z2938 57)⟩,⟨⟨Z544,Z5142,Z544,Z544⟩,⟨(R u57 Z1242 57),Z7075,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2226,Z3353⟩,⟨⟨(R u7 Z720 7),(R (R Z5436 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 (R u94 Z1535 94) 126),Z2450,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R (R Z5520 u32 32) u96 96),Z773,Z773⟩,Z1598,(R u121 Z2542 121)⟩,⟨⟨Z289,Z4179,Z289,Z289⟩,⟨Z948,Z5815,Z948,Z948⟩,(R u52 (R u36 Z1837 36) 52),(R u62 Z2790 62)⟩,⟨⟨(R u65 Z431 65),Z4916,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1119 94),Z6886,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2077 u100 100),Z3018⟩,⟨⟨(R Z593 u92 92),(R (R Z5236 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z7453,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z2318 u46 46),Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z809 u96 96),(R (R Z5616 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u65 Z1695 65),(R u52 Z2619 52)⟩,⟨⟨(R u7 Z316 7),(R (R Z4448 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z976,(R Z5852 u124 124),Z976,Z976⟩,Z1928,Z2856⟩,⟨⟨Z482,(R Z5027 u124 124),Z482,Z482⟩,⟨(R u71 Z1165 71),Z6925,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2123 121),(R u121 Z3060 121)⟩,⟨⟨Z641,(R Z5312 u124 124),Z641,Z641⟩,⟨(R Z1391 u92 92),Z7652,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2405,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R (R (R Z5650 u32 32) u96 96) u124 124),Z864,Z864⟩,Z1756,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z333 71),Z4754,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z999,Z6329,Z999,Z999⟩,(R u7 Z1986 7),(R u52 Z2885 52)⟩,⟨⟨Z519,(R Z5113 u124 124),Z519,Z519⟩,⟨Z1220,Z7044,Z1220,Z1220⟩,(R Z2210 u44 44),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z679,(R Z5380 u124 124),Z679,Z679⟩,Z1461,Z2434,Z3570⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3980,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z909,Z5776,Z909,Z909⟩,Z1805,(R u52 Z2684 52)⟩,⟨⟨(R u71 Z367 71),(R (R Z4833 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u117 Z1067 117),Z6764,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2022 71),(R u57 Z2944 57)⟩,⟨⟨(R u28 Z549 28),(R Z5155 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1270 121),Z7140,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2234,Z3373⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u126 (R u94 Z1546 94) 126),Z2454,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5486 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3998 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z914,Z5790,Z914,Z914⟩,(R Z1816 u100 100),(R u117 Z2761 117)⟩,⟨⟨Z387,Z4852,Z387,Z387⟩,⟨Z1082,Z6807,Z1082,Z1082⟩,(R u36 Z2042 36),(R u121 Z2955 121)⟩,⟨⟨(R u28 Z560 28),Z5180,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1279 121),Z7243,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2275 108),Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R Z5586 u124 124),Z785,Z785⟩,(R Z1604 u96 96),(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z297,(R (R Z4318 u32 32) u96 96),Z297,Z297⟩,⟨Z964,Z5825,Z964,Z964⟩,Z1899,Z2834⟩,⟨⟨Z456,(R (R Z4953 u32 32) u96 96),Z456,Z456⟩,⟨(R u7 Z1137 7),Z6892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2082 u100 100),(R u57 Z3029 57)⟩,⟨⟨Z615,Z5262,Z615,Z615⟩,⟨Z1358,Z7494,Z1358,Z1358⟩,Z2334,Z3455⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1704 65),Z2651⟩,⟨⟨(R u71 Z321 71),(R (R Z4460 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z981 28),(R Z5866 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z1950 u46 46),(R u117 Z2862 117)⟩,⟨⟨Z489,(R Z5054 u124 124),Z489,Z489⟩,⟨(R u71 Z1174 71),Z6939,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z650,(R (R Z5341 u32 32) u96 96),Z650,Z650⟩,⟨(R u28 Z1398 28),Z7769,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2415,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z5730 u124 124),Z882,Z882⟩,(R Z1761 u100 100),(R u52 Z2671 52)⟩,⟨⟨(R u7 Z340 7),(R (R Z4786 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1019 u116 116),Z6677,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u7 Z1995 7),Z2914⟩,⟨⟨Z529,(R (R Z5120 u32 32) u96 96),Z529,Z529⟩,⟨(R Z1230 u96 96),Z7060,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u108 Z2219 108),Z3318⟩,⟨⟨Z705,(R Z5417 u124 124),Z705,Z705⟩,(R u94 Z1476 94),Z2440,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z5508 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1579,(R u108 Z2498 108)⟩,⟨⟨Z262,Z4024,Z262,Z262⟩,⟨Z938,Z5796,Z938,Z938⟩,(R u36 Z1822 36),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1103,Z6856,Z1103,Z1103⟩,Z2058,(R u121 Z2962 121)⟩,⟨⟨Z577,Z5186,Z577,Z577⟩,⟨(R u28 Z1290 28),Z7295,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R u108 Z2291 108) u124 124),Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,(R (R Z5605 u32 32) u96 96),Z797,Z797⟩,(R u1 Z1666 1),Z2585⟩,⟨⟨(R u7 Z305 7),(R (R Z4372 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z969,(R Z5835 u124 124),Z969,Z969⟩,(R u117 Z1905 117),(R Z2849 u53 53)⟩,⟨⟨Z469,(R (R Z4984 u32 32) u96 96),Z469,Z469⟩,⟨(R u7 Z1145 7),Z6896,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2093 57),(R u57 Z3033 57)⟩,⟨⟨Z626,(R Z5283 u124 124),Z626,Z626⟩,⟨Z1384,Z7531,Z1384,Z1384⟩,(R (R Z2345 u110 110) u125 125),Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R (R Z5638 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u36 Z1724 36),Z2657⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u52 (R u28 Z985 28) 52),Z6031,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R (R Z1971 u110 110) u118 118),(R u117 Z2866 117)⟩,⟨⟨Z493,(R (R Z5075 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1203 u32 32),Z6985,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2162 u44 44) u46 46),Z3231⟩,⟨⟨Z654,(R (R Z5345 u32 32) u96 96),Z654,Z654⟩,⟨(R u28 Z1408 28),Z7779,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2427,Z3546⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,⟨Z897,(R Z5741 u124 124),Z897,Z897⟩,(R u36 Z1770 36),(R u52 (R u36 Z2676 36) 52)⟩,⟨⟨(R u7 Z344 7),(R (R Z4813 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,Z6731,Z1023,Z1023⟩,(R u71 Z2010 71),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z540,(R (R (R Z5125 u32 32) u96 96) u124 124),Z540,Z540⟩,⟨(R Z1234 u96 96),Z7070,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u108 Z2223 108),Z3335⟩,⟨⟨(R u7 Z714 7),(R (R Z5433 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1487,Z2446,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z762,(R (R Z5516 u32 32) u96 96),Z762,Z762⟩,Z1594,(R u121 Z2535 121)⟩,⟨⟨Z270,(R (R Z4138 u32 32) u96 96),Z270,Z270⟩,⟨Z943,Z5806,Z943,Z943⟩,(R u52 (R u36 Z1830 36) 52),(R u62 Z2786 62)⟩,⟨⟨(R u65 Z427 65),(R Z4901 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1113 94),Z6875,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2071,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u108 Z585 108),(R (R Z5209 u32 32) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u94 Z1320 94),Z7362,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2295,Z3428⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,(R (R Z5612 u32 32) u96 96),Z806,Z806⟩,(R u65 Z1689 65),(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u7 Z310 7),(R (R Z4440 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z973,Z5842,Z973,Z973⟩,Z1919,(R u117 Z2853 117)⟩,⟨⟨Z479,(R (R (R Z4989 u32 32) u96 96) u124 124),Z479,Z479⟩,⟨(R u71 Z1158 71),Z6920,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2117 121),(R u121 Z3057 121)⟩,⟨⟨Z635,(R Z5301 u124 124),Z635,Z635⟩,⟨(R Z1388 u92 92),Z7598,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2402,Z3489⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,⟨(R u65 Z854 65),(R (R Z5644 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1744,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z330 71),Z4645,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u52 Z989 52),Z6083,(R u52 Z989 52),(R u52 Z989 52)⟩,Z1977,Z2878⟩,⟨⟨Z515,(R Z5086 u124 124),Z515,Z515⟩,⟨Z1209,Z7006,Z1209,Z1209⟩,(R (R Z2187 u110 110) u122 122),Z3254⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5350 u32 32) u96 96) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u28 Z1415 28) u32 32),Z7811,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2431,Z3563⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3883,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z904,(R Z5759 u124 124),Z904,Z904⟩,Z1782,(R u52 Z2681 52)⟩,⟨⟨(R u71 Z364 71),(R (R Z4830 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u117 Z1053 117),Z6749,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2018 71),(R u57 Z2939 57)⟩,⟨⟨Z545,Z5143,Z545,Z545⟩,⟨(R u57 Z1248 57),Z7077,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2230,Z3355⟩,⟨⟨(R u7 Z722 7),(R (R Z5437 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 (R u94 Z1536 94) 126),Z2451,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z779 u32 32),(R Z5549 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,(R Z1600 u96 96),(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z291,Z4232,Z291,Z291⟩,⟨Z950,(R Z5816 u124 124),Z950,Z950⟩,Z1871,(R u62 Z2792 62)⟩,⟨⟨Z436,(R Z4919 u124 124),Z436,Z436⟩,⟨(R Z1125 u118 118),Z6887,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2078 u100 100),(R u57 Z3019 57)⟩,⟨⟨Z599,(R (R Z5241 u32 32) u96 96),Z599,Z599⟩,⟨Z1341,Z7454,Z1341,Z1341⟩,(R Z2319 u46 46),Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),(R (R Z5620 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u65 Z1698 65),(R u52 Z2620 52)⟩,⟨⟨(R u7 Z317 7),(R (R Z4450 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u52 Z977 52),Z5854,(R u52 Z977 52),(R u52 Z977 52)⟩,Z1934,Z2857⟩,⟨⟨Z484,Z5031,Z484,Z484⟩,⟨(R u71 Z1167 71),Z6933,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2125 121),(R Z3069 u124 124)⟩,⟨⟨Z644,(R (R Z5314 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1392 u92 92),Z7697,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2406,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z866,(R (R (R Z5652 u32 32) u96 96) u124 124),Z866,Z866⟩,Z1757,Z2665⟩,⟨⟨Z334,(R (R Z4755 u32 32) u96 96),Z334,Z334⟩,⟨Z1002,Z6581,Z1002,Z1002⟩,(R u7 Z1987 7),Z2888⟩,⟨⟨Z520,(R (R Z5116 u32 32) u96 96),Z520,Z520⟩,⟨Z1221,Z7048,Z1221,Z1221⟩,(R Z2212 u44 44),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u94 Z681 94),(R Z5388 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,(R Z1469 u30 30),Z2435,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3986,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,(R Z5777 u124 124),Z910,Z910⟩,Z1808,(R u52 (R u36 Z2685 36) 52)⟩,⟨⟨(R u71 Z368 71),(R (R Z4835 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1070,Z6784,Z1070,Z1070⟩,(R u71 Z2023 71),(R u57 Z2945 57)⟩,⟨⟨Z551,(R Z5163 u124 124),Z551,Z551⟩,⟨(R u121 Z1271 121),Z7142,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2235,Z3375⟩,⟨⟨(R u71 Z736 71),(R (R Z5442 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R u94 Z1547 94) u96 96),Z2463,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z5497 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,(R u108 Z2485 108)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3999 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z915,Z5793,Z915,Z915⟩,Z1817,(R u117 Z2764 117)⟩,⟨⟨(R u1 Z389 1),Z4856,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1083,Z6848,Z1083,Z1083⟩,Z2044,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z563 28),(R Z5181 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1280 121),Z7257,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2281 108),Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,(R (R Z5598 u32 32) u96 96),Z788,Z788⟩,Z1605,Z2560⟩,⟨⟨Z298,(R (R Z4319 u32 32) u96 96),Z298,Z298⟩,⟨Z966,(R Z5826 u124 124),Z966,Z966⟩,(R u117 Z1900 117),Z2843⟩,⟨⟨Z459,(R (R Z4966 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1139 7),Z6893,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2086 57),(R u57 Z3030 57)⟩,⟨⟨Z620,Z5265,Z620,Z620⟩,⟨Z1378,Z7505,Z1378,Z1378⟩,Z2336,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R (R Z5632 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1706,Z2652⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z982,(R Z5868 u124 124),Z982,Z982⟩,Z1951,(R u117 Z2863 117)⟩,⟨⟨Z490,(R Z5056 u124 124),Z490,Z490⟩,⟨(R u71 Z1175 71),Z6950,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2157 u44 44) u46 46),(R u62 Z3181 62)⟩,⟨⟨Z651,(R (R Z5342 u32 32) u96 96),Z651,Z651⟩,⟨(R u28 Z1402 28),Z7771,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2417,Z3521⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z887,(R Z5736 u124 124),Z887,Z887⟩,(R Z1762 u100 100),(R u52 (R u36 Z2672 36) 52)⟩,⟨⟨(R u7 Z341 7),(R Z4797 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6713,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u7 Z1996 7),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z531,(R (R Z5121 u32 32) u96 96),Z531,Z531⟩,⟨Z1231,Z7061,Z1231,Z1231⟩,(R u108 Z2220 108),Z3319⟩,⟨⟨(R u7 Z707 7),(R (R Z5418 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1478 94),Z2441,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,(R (R Z5511 u32 32) u96 96),Z754,Z754⟩,Z1590,(R (R Z2504 u110 110) u128 128)⟩,⟨⟨Z267,Z4032,Z267,Z267⟩,⟨Z940,Z5799,Z940,Z940⟩,(R u52 (R u36 Z1824 36) 52),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4891,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1104 94),Z6858,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2059,(R u121 Z2963 121)⟩,⟨⟨(R u108 Z579 108),(R Z5190 u124 124),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u28 Z1291 28),Z7298,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,(R (R (R Z5606 u32 32) u96 96) u124 124),Z799,Z799⟩,(R u1 Z1672 1),Z2596⟩,⟨⟨(R u7 Z306 7),Z4392,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z970,Z5836,Z970,Z970⟩,(R u117 Z1909 117),Z2850⟩,⟨⟨Z470,(R (R Z4985 u32 32) u96 96),Z470,Z470⟩,⟨(R u7 Z1146 7),Z6898,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2095 57),(R u57 Z3034 57)⟩,⟨⟨Z629,(R Z5290 u124 124),Z629,Z629⟩,⟨Z1385,Z7534,Z1385,Z1385⟩,(R (R Z2346 u110 110) u125 125),Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R (R Z5640 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u36 Z1726 36),Z2658⟩,⟨⟨(R u71 Z327 71),(R (R Z4468 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u52 Z986 52),Z6041,(R u52 Z986 52),(R u52 Z986 52)⟩,(R (R Z1974 u110 110) u118 118),Z2868⟩,⟨⟨Z499,Z5082,Z499,Z499⟩,⟨Z1205,Z6987,Z1205,Z1205⟩,(R u108 Z2164 108),(R Z3232 u64 64)⟩,⟨⟨Z657,(R (R Z5346 u32 32) u96 96),Z657,Z657⟩,⟨(R u28 Z1409 28),Z7788,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2428,Z3547⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,⟨Z899,(R Z5745 u124 124),Z899,Z899⟩,(R u36 Z1771 36),(R u52 Z2677 52)⟩,⟨⟨(R u71 Z361 71),(R (R Z4827 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,Z6732,Z1044,Z1044⟩,(R u71 Z2012 71),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z541,(R (R Z5126 u32 32) u96 96),Z541,Z541⟩,⟨Z1235,Z7073,Z1235,Z1235⟩,(R u108 Z2224 108),Z3341⟩,⟨⟨(R u7 Z716 7),(R (R Z5434 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1499 u125 125),Z2448,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z769,(R (R Z5518 u32 32) u96 96),Z769,Z769⟩,Z1595,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z286,(R (R Z4139 u32 32) u96 96),Z286,Z286⟩,⟨Z945,(R Z5809 u124 124),Z945,Z945⟩,(R u36 Z1831 36),(R u62 Z2787 62)⟩,⟨⟨(R u65 Z428 65),Z4907,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1114,Z6884,Z1114,Z1114⟩,Z2072,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u108 Z587 108),(R Z5220 u124 124),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1322,Z7437,Z1322,Z1322⟩,Z2310,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z807 u96 96),(R (R Z5614 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u65 Z1692 65),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z314 7),(R (R Z4441 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 Z974 52),(R Z5850 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,Z1924,(R u117 Z2854 117)⟩,⟨⟨Z480,(R (R Z4990 u32 32) u96 96),Z480,Z480⟩,⟨(R u71 Z1161 71),Z6923,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2119 121),(R u121 Z3058 121)⟩,⟨⟨Z637,(R Z5305 u124 124),Z637,Z637⟩,⟨(R Z1389 u92 92),Z7605,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2403,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1746,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4738 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u52 (R u28 Z990 28) 52),Z6213,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R u7 Z1981 7),(R u52 Z2879 52)⟩,⟨⟨Z517,(R (R Z5089 u32 32) u96 96),Z517,Z517⟩,⟨Z1212,Z7038,Z1212,Z1212⟩,Z2189,Z3255⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5351 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u28 Z1419 28) u32 32),Z7816,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2432,Z3566⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3885,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z905,(R Z5766 u124 124),Z905,Z905⟩,Z1791,(R u52 (R u36 Z2682 36) 52)⟩,⟨⟨(R u71 Z365 71),(R (R Z4831 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u117 Z1058 117),Z6755,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2019 71),(R u57 Z2940 57)⟩,⟨⟨Z546,(R Z5146 u124 124),Z546,Z546⟩,⟨(R u121 Z1265 121),Z7121,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2232,Z3357⟩,⟨⟨(R u7 Z723 7),(R (R Z5438 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 (R u94 Z1544 94) 126),Z2452,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,Z5565,Z780,Z780⟩,(R Z1601 u96 96),(R u121 Z2547 121)⟩,⟨⟨Z294,(R (R Z4262 u32 32) u96 96),Z294,Z294⟩,⟨Z952,Z5817,Z952,Z952⟩,(R Z1894 u53 53),Z2825⟩,⟨⟨Z440,(R Z4935 u124 124),Z440,Z440⟩,⟨Z1129,Z6888,Z1129,Z1129⟩,(R Z2079 u100 100),(R u57 Z3020 57)⟩,⟨⟨Z602,(R (R Z5242 u32 32) u96 96),Z602,Z602⟩,⟨(R u28 Z1346 28),Z7456,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2320 u46 46),Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R (R (R Z5623 u32 32) u96 96) u124 124),Z811,Z811⟩,(R u65 Z1700 65),(R u52 Z2623 52)⟩,⟨⟨(R u71 Z318 71),(R (R Z4451 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z978 28),(R Z5855 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z1945 u46 46),Z2858⟩,⟨⟨Z486,(R Z5040 u124 124),Z486,Z486⟩,⟨(R u71 Z1169 71),Z6934,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2126 121),(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨Z646,(R Z5325 u124 124),Z646,Z646⟩,⟨Z1393,Z7698,Z1393,Z1393⟩,Z2407,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,Z5712,Z869,Z869⟩,Z1758,(R u52 Z2667 52)⟩,⟨⟨(R u7 Z335 7),Z4762,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1008,Z6603,Z1008,Z1008⟩,(R u7 Z1990 7),(R u52 Z2890 52)⟩,⟨⟨Z522,(R (R Z5117 u32 32) u96 96),Z522,Z522⟩,⟨Z1224,Z7055,Z1224,Z1224⟩,(R Z2213 u44 44),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u94 Z684 94),(R Z5406 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,(R Z1470 u30 30),Z2437,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3992,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z911,(R Z5781 u124 124),Z911,Z911⟩,(R Z1813 u100 100),(R u52 (R u36 Z2686 36) 52)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z6790,Z1076,Z1076⟩,Z2030,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z552 28),Z5167,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1274 121),Z7193,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2241,Z3382⟩,⟨⟨(R u71 Z739 71),(R Z5462 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z5501 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1574 u32 32),(R u108 Z2487 108)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4000 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z916,(R Z5794 u124 124),Z916,Z916⟩,(R u36 Z1819 36),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4866 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1089,Z6849,Z1089,Z1089⟩,(R u36 Z2047 36),(R u121 Z2957 121)⟩,⟨⟨Z574,Z5184,Z574,Z574⟩,⟨Z1282,Z7258,Z1282,Z1282⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,(R (R Z5602 u32 32) u96 96),Z791,Z791⟩,Z1659,(R u52 Z2563 52)⟩,⟨⟨(R u7 Z302 7),(R (R Z4320 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z967,Z5827,Z967,Z967⟩,Z1902,(R Z2847 u53 53)⟩,⟨⟨Z462,(R (R Z4981 u32 32) u96 96),Z462,Z462⟩,⟨(R u7 Z1141 7),Z6894,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2089 57),(R u57 Z3031 57)⟩,⟨⟨Z621,(R Z5266 u124 124),Z621,Z621⟩,⟨Z1379,Z7513,Z1379,Z1379⟩,(R (R Z2342 u110 110) u125 125),Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R Z5633 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1712,Z2655⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u52 Z983 52),(R Z5872 u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,Z1957,(R u117 Z2864 117)⟩,⟨⟨Z491,Z5068,Z491,Z491⟩,⟨Z1182,Z6952,Z1182,Z1182⟩,(R (R Z2159 u44 44) u46 46),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z652,(R (R Z5343 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 Z1403 28),Z7773,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2423,Z3531⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3877,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z892,Z5738,Z892,Z892⟩,(R Z1764 u100 100),(R u52 (R u36 Z2674 36) 52)⟩,⟨⟨(R u7 Z342 7),(R (R Z4800 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6715,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u7 Z1997 7),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z535,(R (R Z5122 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1232 u96 96),Z7063,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u108 Z2221 108),Z3322⟩,⟨⟨(R u7 Z710 7),(R Z5429 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1481 94),Z2443,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R (R Z5514 u32 32) u96 96),Z758,Z758⟩,Z1591,Z2507⟩,⟨⟨Z268,Z4048,Z268,Z268⟩,⟨Z941,(R Z5800 u124 124),Z941,Z941⟩,(R u36 Z1825 36),(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u65 Z422 65),(R Z4892 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1107 94),Z6864,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2064,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u108 Z581 108),(R Z5192 u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1313 u30 30),Z7299,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3425⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z802,(R (R Z5610 u32 32) u96 96),Z802,Z802⟩,(R u1 Z1674 1),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z308 7),Z4396,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z971,(R Z5837 u124 124),Z971,Z971⟩,(R u117 Z1911 117),(R Z2851 u53 53)⟩,⟨⟨Z473,(R (R Z4986 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1148 7),Z6900,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2112 121),(R u121 Z3055 121)⟩,⟨⟨Z631,(R Z5296 u124 124),Z631,Z631⟩,⟨Z1386,Z7560,Z1386,Z1386⟩,(R Z2347 u125 125),Z3472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1729,Z2659⟩,⟨⟨(R u71 Z328 71),Z4532,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z987 28),Z6043,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z1975 u110 110) u118 118),Z2869⟩,⟨⟨Z503,Z5083,Z503,Z503⟩,⟨(R Z1207 u32 32),Z7001,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u108 Z2166 108),(R Z3233 u64 64)⟩,⟨⟨Z663,(R (R Z5347 u32 32) u96 96),Z663,Z663⟩,⟨(R u28 Z1410 28),Z7798,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2429,Z3548⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z901,(R Z5750 u124 124),Z901,Z901⟩,(R u36 Z1773 36),(R u52 (R u36 Z2678 36) 52)⟩,⟨⟨(R u71 Z362 71),(R (R Z4828 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1046 u53 53),Z6733,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u71 Z2013 71),(R u57 Z2936 57)⟩,⟨⟨Z543,Z5138,Z543,Z543⟩,⟨(R u57 Z1239 57),Z7074,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2225 108),Z3351⟩,⟨⟨(R u7 Z719 7),(R (R Z5435 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 (R u94 Z1533 94) 126),Z2449,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,(R (R (R Z5519 u32 32) u96 96) u124 124),Z771,Z771⟩,Z1597,(R u121 Z2541 121)⟩,⟨⟨Z288,Z4177,Z288,Z288⟩,⟨Z947,(R Z5814 u124 124),Z947,Z947⟩,(R u52 (R u36 Z1834 36) 52),(R u62 Z2789 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4908 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1116 94),Z6885,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2076,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u108 Z590 108),(R Z5233 u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u94 Z1331 94),Z7439,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2316 u46 46),Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z808 u96 96),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u65 Z1694 65),Z2613⟩,⟨⟨(R u7 Z315 7),(R (R Z4446 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z975 28),Z5851,(R u28 Z975 28),(R u28 Z975 28)⟩,Z1925,(R u117 Z2855 117)⟩,⟨⟨Z481,(R Z5019 u124 124),Z481,Z481⟩,⟨(R u71 Z1163 71),Z6924,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2121 121),(R u121 Z3059 121)⟩,⟨⟨Z638,(R Z5310 u124 124),Z638,Z638⟩,⟨(R Z1390 u92 92),Z7615,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2404,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R (R Z5646 u32 32) u96 96),Z859,Z859⟩,Z1755,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z332 71),(R Z4749 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z997,Z6273,Z997,Z997⟩,(R u7 Z1984 7),(R u52 Z2884 52)⟩,⟨⟨Z518,(R (R Z5102 u32 32) u96 96),Z518,Z518⟩,⟨Z1215,Z7041,Z1215,Z1215⟩,Z2207,Z3257⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5371 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,Z7824,Z1447,Z1447⟩,Z2433,Z3569⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3976,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z906,Z5774,Z906,Z906⟩,Z1802,(R u52 (R u36 Z2683 36) 52)⟩,⟨⟨(R u71 Z366 71),(R (R Z4832 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u117 Z1062 117),Z6761,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u71 Z2021 71),(R u57 Z2943 57)⟩,⟨⟨Z547,Z5151,Z547,Z547⟩,⟨(R u121 Z1268 121),Z7137,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2233,Z3372⟩,⟨⟨(R u7 Z725 7),(R (R Z5440 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 (R u94 Z1545 94) 126),Z2453,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z782 u32 32),(R Z5575 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,(R Z1602 u96 96),(R u121 Z2548 121)⟩,⟨⟨Z295,(R (R Z4263 u32 32) u96 96),Z295,Z295⟩,⟨Z958,Z5820,Z958,Z958⟩,(R Z1895 u53 53),Z2830⟩,⟨⟨Z452,(R (R Z4939 u32 32) u96 96),Z452,Z452⟩,⟨(R u7 Z1132 7),Z6889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2080,(R u57 Z3021 57)⟩,⟨⟨Z605,(R (R Z5244 u32 32) u96 96),Z605,Z605⟩,⟨(R u28 Z1347 28),Z7458,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2321,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R (R Z5624 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1701 65),Z2626⟩,⟨⟨(R u71 Z319 71),(R (R Z4452 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5860 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R Z1948 u46 46),Z2859⟩,⟨⟨Z487,(R Z5045 u124 124),Z487,Z487⟩,⟨(R u71 Z1171 71),Z6937,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2128 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z647,(R (R Z5327 u32 32) u96 96),Z647,Z647⟩,⟨(R u28 Z1396 28),Z7700,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2408,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,(R Z5715 u124 124),Z875,Z875⟩,(R Z1759 u100 100),(R u52 Z2668 52)⟩,⟨⟨(R u7 Z336 7),Z4763,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1017 u92 92),Z6633,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u7 Z1992 7),(R u52 Z2897 52)⟩,⟨⟨Z523,(R (R Z5118 u32 32) u96 96),Z523,Z523⟩,⟨Z1227,Z7056,Z1227,Z1227⟩,(R u108 Z2216 108),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),Z5409,(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1472 u30 30),Z2438,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3996,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z912,(R Z5786 u124 124),Z912,Z912⟩,(R Z1814 u100 100),(R u117 Z2757 117)⟩,⟨⟨(R u71 Z370 71),(R (R Z4837 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z6793,Z1077,Z1077⟩,(R u36 Z2035 36),(R u57 Z2947 57)⟩,⟨⟨(R u28 Z554 28),(R Z5170 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1276 121),Z7199,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2269 108),Z3384⟩,⟨⟨(R u71 Z740 71),Z5476,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30583 ok30583)
