import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s12641 : Store4 := (node (node (node (node (node (lf 155653) (lf 9076770979996205891734) (lf 3227975) (lf 138001997414412)) (node (lf 118757524684936) (lf 6913040483) (lf 1474612) (lf 675614713043927048)) (node (lf 12550840499) (lf 16175177901) (lf 136354475212896) (lf 1071939182068498454)) (node (lf 15638143185) (lf 13872496543863466164312) (lf 131955757547606) (lf 972891874627551306))) (node (node (lf 9887797121270329483268) (lf 16711885015) (lf 3375461) (lf 138000520839194)) (node (lf 6375858207) (lf 9003074083391570215076) (lf 123156845821996) (lf 999880487445102604)) (node (lf 1531963) (lf 13577312605488510992432) (lf 131951596797976) (lf 972874282441244698)) (node (lf 129756332400836) (lf 17249018081) (lf 7896044232040197341236) (lf 129756332400836))) (node (node (lf 5704458261) (lf 16779034843) (lf 3375481) (lf 1130525563401519142)) (node (lf 3959808043) (lf 62129454243941) (lf 117660227125306) (lf 127550328406028)) (node (lf 1556656) (lf 2023635) (lf 8855446045267516456984) (lf 130849266286624)) (node (lf 62128917192781) (lf 3211535) (lf 8855464075059188760628) (lf 62128917192781))) (node (node (lf 1253401) (lf 6510338135) (lf 3408255) (lf 1130534361105285182)) (node (lf 4228259887) (lf 1630363545496207434) (lf 125358553464916) (lf 81368826724372)) (node (lf 1468220762757849154) (lf 2007221) (lf 116560715481146) (lf 1044953867785797674)) (node (lf 102762974726248130400632900) (lf 3227943) (lf 8855446081551400173658) (lf 102762974726248130400632900)))) (node (node (node (lf 548883) (lf 66526426882133) (lf 3178833) (lf 137998641610772)) (node (lf 2214813717) (lf 15436906723) (lf 1753174) (lf 675621309442588684)) (node (lf 3557072917) (lf 7584211047) (lf 136354877866086) (lf 8560262110191096102934)) (node (lf 972891882010476680) (lf 2056379) (lf 126458870415456) (lf 1044953867785797706))) (node (node (lf 1140957193) (lf 16711885013) (lf 3506533) (lf 138002668584986)) (node (lf 1351717) (lf 128108608643239) (lf 102266661453876) (lf 82468338319372)) (node (lf 16778748082) (lf 132507192074417) (lf 8412490000317058220056) (lf 1071965570347876378)) (node (lf 129756332400836) (lf 2105569) (lf 9150422829054728552500) (lf 129756332400836))) (node (node (lf 12080840853) (lf 6241869909) (lf 3473785) (lf 16844931114)) (node (lf 24741897609229) (lf 132506789404901) (lf 126456320278586) (lf 4966400012)) (node (lf 2097328) (lf 2056371) (lf 116559775957036) (lf 1071978764487606304)) (node (lf 15101206733) (lf 3326223) (lf 8855392030659290234956) (lf 15101206733))) (node (node (lf 48930482233367) (lf 15034212566) (lf 1245208) (lf 1130534361642156102)) (node (lf 7449468971) (lf 1941613) (lf 119861129461846) (lf 1044916484389994516)) (node (lf 15436792007) (lf 974951) (lf 116561923440716) (lf 8781650074967428808752)) (node (lf 1098997070630109380) (lf 3178801) (lf 1130484879457419272) (lf 1098997070630109380)))) (node (node (node (lf 4630618117) (lf 66526963769429) (lf 3424597) (lf 137998775959574)) (node (lf 10478164998019837231116) (lf 107598678076773038304034852) (lf 1884262) (lf 747678904554258444)) (node (lf 12013854871) (lf 16108085478) (lf 102264782405656) (lf 4966318106)) (node (lf 6107553867) (lf 2056429) (lf 131956831289446) (lf 8781695132953935151192))) (node (node (lf 3288473609) (lf 136904298930329) (lf 3457387) (lf 138001997414432)) (node (lf 15302230181) (lf 128108608413863) (lf 119858847760436) (lf 108856348983308)) (node (lf 4094074925) (lf 974931) (lf 8412634115505134338072) (lf 1044953867785797658)) (node (lf 7449747535) (lf 3318163) (lf 8265096207105371308084) (lf 7449747535))) (node (node (lf 116560313385109) (lf 6510321741) (lf 3375485) (lf 138004682096682)) (node (lf 130304007577765) (lf 16712016103) (lf 119860458373196) (lf 1044943972181000204)) (node (lf 1613893) (lf 9224480056518695862450) (lf 112162266251316) (lf 8781650069469870669862)) (node (lf 131956429430988) (lf 3277079) (lf 8265123246295321624660) (lf 131956429430988))) (node (node (lf 2214797333) (lf 53332689952801) (lf 112160387203096) (lf 138004682096714)) (node (lf 1450033) (lf 892973) (lf 131955757547606) (lf 882786895791685652)) (node (lf 15638077639) (lf 2040055) (lf 117661971955796) (lf 7969930296323065118788)) (node (lf 48934106488855) (lf 3424565) (lf 137997836697608) (lf 48934106488855)))) (node (node (node (lf 145137145552900) (lf 14564384981) (lf 3473755) (lf 1130525562327777302)) (node (lf 6375612447) (lf 128108474179749) (lf 102266124582956) (lf 891794094777597964)) (node (lf 135252682358934) (lf 1974385) (lf 119856968712216) (lf 108856349114394)) (node (lf 44535388921869) (lf 210014640652382) (lf 8412634126500250615852) (lf 44535388921869))) (node (node (lf 5436219409) (lf 50033349713947) (lf 3457393) (lf 138004682096672)) (node (lf 1324114368627269666) (lf 8781695141208057757862) (lf 131953475846196) (lf 2818834444)) (node (lf 4228341791) (lf 13651122103079349665842) (lf 8043744270026546003992) (lf 936856480001851424)) (node (lf 6375989319) (lf 3227913) (lf 8265105214304626065460) (lf 6375989319))) (node (node (lf 1252047977422454807) (lf 761933) (lf 3473789) (lf 1130512370872401982)) (node (lf 15839109284) (lf 16712081641) (lf 131955086458956) (lf 1071971067906097164)) (node (lf 15369674949) (lf 958517) (lf 125356405981236) (lf 936857579513495594)) (node (lf 14430150867) (lf 3490077) (lf 8855419057754612645974) (lf 14430150867))) (node (node (lf 5972893705) (lf 140752589668568) (lf 123155503644696) (lf 1130534363923857512)) (node (lf 16174686381) (lf 7315693613) (lf 126458467762266) (lf 8560226080294565445652)) (node (lf 15638077637) (lf 2039929) (lf 131955623329876) (lf 1071965570347909190)) (node (lf 122609976533143) (lf 3350935) (lf 137998641561612) (lf 122609976533143))))) (node (node (node (node (lf 286725) (lf 9076798002144061472918) (lf 3260743) (lf 16844931084)) (node (lf 6107160603) (lf 827491) (lf 1523770) (lf 8559964864919107715080)) (node (lf 1482805) (lf 15906676941) (lf 131956697071716) (lf 882787995303313430)) (node (lf 15638077577) (lf 1153058410315284712) (lf 136353804124246) (lf 1044949469739221066))) (node (node (lf 385055) (lf 14564384921) (lf 3391845) (lf 138001460477978)) (node (lf 6509830169) (lf 9003074085041038983332) (lf 126455380754476) (lf 1044916484389896204)) (node (lf 34638576050203) (lf 13577312605488242360368) (lf 136349643374616) (lf 1071964470836232218)) (node (lf 13960323268) (lf 2105593) (lf 8264979113515059462196) (lf 13960323268))) (node (node (lf 46732801155093) (lf 16779010258) (lf 3408249) (lf 138000520839210)) (node (lf 1417261) (lf 66527500755045) (lf 119859250413626) (lf 130849265942540)) (node (lf 17181425840) (lf 2023603) (lf 98967589650476) (lf 1044949469739221024)) (node (lf 12396644407632502292496) (lf 3244303) (lf 8855473082258443518004) (lf 12396644407632502292496))) (node (node (lf 1677910037) (lf 6376087639) (lf 3441023) (lf 138001997447238)) (node (lf 7449485359) (lf 1630363545496207402) (lf 126458065109076) (lf 1071938082556821524)) (node (lf 1468229558850871362) (lf 991351) (lf 123157785346106) (lf 8781541988576371720240)) (node (lf 102762974726248130400632852) (lf 3309863) (lf 9150593986731289870426) (lf 102762974726248130400632852)))) (node (node (node (lf 1161964990027153412) (lf 66526963769431) (lf 3244369) (lf 137998641659924)) (node (lf 2214813709) (lf 1876069) (lf 1785946) (lf 81365605449740)) (node (lf 93091568025196665124454420) (lf 925807) (lf 136355548954736) (lf 8781650060673777647638)) (node (lf 1044953874094915720) (lf 761917) (lf 131956428636256) (lf 1071975465952673866))) (node (node (lf 2214731789) (lf 14564368537) (lf 3539301) (lf 138003608223770)) (node (lf 55528894341157) (lf 131407277777095) (lf 112162266251316) (lf 936831191234035724)) (node (lf 4094124085) (lf 132507191877809) (lf 6862999526919656341528) (lf 114354578604058)) (node (lf 5436465227) (lf 3187075) (lf 7822338320538517733428) (lf 5436465227))) (node (node (lf 14228324501) (lf 6241869901) (lf 3506553) (lf 138002668585002)) (node (lf 26941055082509) (lf 136904835916005) (lf 131953878499386) (lf 127550328487948)) (node (lf 4765294659) (lf 1859795) (lf 117659287601196) (lf 90164919877668)) (node (lf 16174948557) (lf 3162391) (lf 8265105227498765598796) (lf 16174948557))) (node (node (lf 1677910025) (lf 14967062742) (lf 94568200896536) (lf 138002668585034)) (node (lf 4228243495) (lf 925805) (lf 123159664394326) (lf 1071938082556870676)) (node (lf 14564253893) (lf 974935) (lf 117661435084876) (lf 7674737355146901635140)) (node (lf 1098997070630109332) (lf 3244337) (lf 1130485978969063432) (lf 1098997070630109332)))) (node (node (node (lf 1122313) (lf 66526426865689) (lf 3490133) (lf 1130507970141470742)) (node (lf 10478164998020239884300) (lf 128108474425509) (lf 1966192) (lf 81366679191564)) (node (lf 12819161239) (lf 1966319) (lf 112160387203096) (lf 127550328406042)) (node (lf 6107521091) (lf 2105581) (lf 7527082324569524437036) (lf 6107521091))) (node (node (lf 5435957257) (lf 16711884953) (lf 3285391) (lf 16844931104)) (node (lf 15302295717) (lf 131407143297191) (lf 123157382692916) (lf 4966268940)) (node (lf 499765) (lf 811091) (lf 8265096191712208519192) (lf 891809487940616224)) (node (lf 5302214727) (lf 3350935) (lf 8412670159695316156468) (lf 5302214727))) (node (node (lf 1237015) (lf 794717) (lf 3391869) (lf 1130512369932877872)) (node (lf 11812577444) (lf 136905372803301) (lf 123158993305676) (lf 1071965570347876364)) (node (lf 55531042086981) (lf 991349) (lf 116560312827956) (lf 96761989693482)) (node (lf 5839167571) (lf 3293463) (lf 8486511196778003169364) (lf 5839167571))) (node (node (lf 1677893641) (lf 53332287299617) (lf 116558433779736) (lf 1130525566220091472)) (node (lf 1369121227842879504) (lf 7584194661) (lf 136353804124246) (lf 8560181044298291658772)) (node (lf 14027382921) (lf 16577781975) (lf 123159530176596) (lf 8781587035567761784900)) (node (lf 103367511432038939215151126) (lf 3522869) (lf 1130522262853320712) (lf 103367511432038939215151126)))) (node (node (node (lf 145137145610249) (lf 119311441764505) (lf 3490139) (lf 16844587034)) (node (lf 2080595991) (lf 9003074085041039229124) (lf 116559775957036) (lf 81368826675212)) (node (lf 135251876954262) (lf 62129856913457) (lf 123155503644696) (lf 114354578341914)) (node (lf 42336231399437) (lf 210014640652350) (lf 8855355984270085161004) (lf 42336231399437))) (node (node (lf 1812127763) (lf 12765570287955625001034) (lf 3482023) (lf 137999849701414)) (node (lf 1884327) (lf 9076843046387410583718) (lf 136351522422836) (lf 107756703186956)) (node (lf 1432179320012783646) (lf 2007251) (lf 8265105198911463276568) (lf 1071964470836232224)) (node (lf 7449731143) (lf 3293449) (lf 8412679166894570913844) (lf 7449731143))) (node (node (lf 1252047977422446610) (lf 1826911) (lf 3506557) (lf 138001460576318)) (node (lf 129754184655012) (lf 1117024664621465828) (lf 117661971955796) (lf 1071975465952673804)) (node (lf 125908377247941) (lf 2040053) (lf 126455917625396) (lf 972886377069330474)) (node (lf 14698586323) (lf 3178785) (lf 9150566962934502342742) (lf 14698586323))) (node (node (lf 84122774184073) (lf 140752589668560) (lf 131951596797976) (lf 666607512983797768)) (node (lf 16107577516) (lf 7315497005) (lf 131956025983066) (lf 1044917583901573142)) (node (lf 14027366537) (lf 8121147497) (lf 123159664394326) (lf 8560226107782356140102)) (node (lf 9076798002144061571270) (lf 3547567) (lf 16844537868) (lf 9076798002144061571270))))) (node (node (node (node (lf 548869) (lf 1777753) (lf 3293511) (lf 138002668584972)) (node (lf 6107389979) (lf 843875) (lf 1671244) (lf 8560262102494514708488)) (node (lf 4094074917) (lf 15906676909) (lf 136354743648356) (lf 7674728322658879438870)) (node (lf 15638143113) (lf 1153058410315284696) (lf 123159932829786) (lf 1071971067906097226))) (node (node (lf 647215) (lf 15101272277) (lf 3424613) (lf 138001997414426)) (node (lf 10625756950164884619280) (lf 1892455) (lf 131952938975276) (lf 1071938082556772364)) (node (lf 11584825526706189451290) (lf 13577312604388730732592) (lf 6641602569237720039448) (lf 108856617779226)) (node (lf 15839396045) (lf 17248952545) (lf 8412553066105004310580) (lf 15839396045))) (node (node (lf 5704687637) (lf 137453853434066) (lf 3424633) (lf 138001460477994)) (node (lf 26941055131685) (lf 66528037642343) (lf 123157785346106) (lf 1044925280483049484)) (node (lf 2097342) (lf 2056419) (lf 102266124582956) (lf 1071971067906097184)) (node (lf 12396716465226540220432) (lf 3260687) (lf 8265096220299510841420) (lf 12396716465226540220432))) (node (node (lf 18143619768329) (lf 123160269373654) (lf 3473791) (lf 1130517868967493702)) (node (lf 3154468903) (lf 1630363545496010794) (lf 131955623329876) (lf 81366679289876)) (node (lf 1468229559387799623) (lf 8121147495) (lf 126456320278586) (lf 8781587024572645507120)) (node (lf 102762974726246480931749908) (lf 3457325) (lf 9150666050922397696102) (lf 102762974726246480931749908)))) (node (node (node (lf 2483101701) (lf 53332287348761) (lf 3260753) (lf 137998775828502)) (node (lf 1812111373) (lf 107598678076773038304280644) (lf 1835104) (lf 81366008102924)) (node (lf 134152566751396) (lf 7584211047) (lf 94568200896536) (lf 2818834458)) (node (lf 1044953874766020744) (lf 1711431637323710524) (lf 136354475212896) (lf 8781623070961850581072))) (node (node (lf 5435957261) (lf 16711950553) (lf 3359083) (lf 138004682096666)) (node (lf 125906229502117) (lf 131407277777063) (lf 116560312827956) (lf 1044917583901540364)) (node (lf 4094124077) (lf 9445818464107210014928) (lf 7527082313574408159256) (lf 1044949469739221018)) (node (lf 5436465223) (lf 3195139) (lf 8412634130898297126964) (lf 5436465223))) (node (node (lf 116560313385109) (lf 761947) (lf 3187075) (lf 138003205521450)) (node (lf 90673421238059478307651620) (lf 15638257893) (lf 136351925076026) (lf 1044931877552914444)) (node (lf 5033730115) (lf 1859763) (lf 123156845821996) (lf 1044925280483098660)) (node (lf 132506252353741) (lf 3211543) (lf 8855464088253328293964) (lf 132506252353741))) (node (node (lf 48929945346057) (lf 1843297) (lf 98966247473176) (lf 138003205521482)) (node (lf 7449468967) (lf 893029) (lf 125358687682646) (lf 738671705568083988)) (node (lf 15637995717) (lf 16712130791) (lf 123158993305676) (lf 8781541999571487998020)) (node (lf 1098997070629994644) (lf 3260721) (lf 137997836304392) (lf 1098997070629994644)))) (node (node (node (lf 1188963496839159812) (lf 66526963769369) (lf 3490135) (lf 137998776221718)) (node (lf 2214846491) (lf 130307766132933) (lf 2031736) (lf 792714901499052044)) (node (lf 104465551376534) (lf 16108085478) (lf 116558433779736) (lf 130849265942554)) (node (lf 1679437) (lf 140754267570412) (lf 7822230229749414133804) (lf 1679437))) (node (node (lf 3288604689) (lf 1794139) (lf 3408241) (lf 138003205521440)) (node (lf 125356406571173) (lf 9076870068535266394310) (lf 125356405981236) (lf 114354578210828)) (node (lf 499757) (lf 811059) (lf 8486457120597125791768) (lf 1071953475719790624)) (node (lf 6375989323) (lf 3482023) (lf 9150539922645040398388) (lf 6375989323))) (node (node (lf 1252017190694215698) (lf 6241820749) (lf 3416479) (lf 138000521052208)) (node (lf 129754184655012) (lf 16175145189) (lf 125358016593996) (lf 127550328750092)) (node (lf 14295867589) (lf 958565) (lf 117659824472116) (lf 1044931877552914474)) (node (lf 6107603027) (lf 3326231) (lf 8855446078252865290324) (lf 6107603027))) (node (node (lf 2214797321) (lf 123710025179345) (lf 117657945423896) (lf 1130534363252768862)) (node (lf 11216124826914795126800) (lf 7584194637) (lf 123159932829786) (lf 936830091722833940)) (node (lf 15638143175) (lf 2023655) (lf 125358553464916) (lf 8781623064364780814404)) (node (lf 122610110881991) (lf 3359035) (lf 1130525561388253192) (lf 122610110881991)))) (node (node (node (lf 1245321) (lf 15101272279) (lf 3318163) (lf 137999849668634)) (node (lf 4228112411) (lf 9003074085041039229092) (lf 117659287601196) (lf 936830091722391564)) (node (lf 135252682260630) (lf 62129856716849) (lf 125354526933016) (lf 118753161723930)) (node (lf 59928820162629) (lf 210014640521278) (lf 7527109350565335220276) (lf 59928820162629))) (node (node (lf 1220629) (lf 12765570287955625000986) (lf 3359091) (lf 1130500274633703462)) (node (lf 3154485291) (lf 9076870068535266164902) (lf 112162668904506) (lf 4966318092)) (node (lf 1564859) (lf 2056439) (lf 8265123213309972791320) (lf 1044943972181000224)) (node (lf 7449862223) (lf 3195149) (lf 8265123228703135580212) (lf 7449862223))) (node (node (lf 14429659287) (lf 53332690034775) (lf 3359103) (lf 1130522266477199422)) (node (lf 3288719403) (lf 7315480619) (lf 119860995244116) (lf 675621310113693716)) (node (lf 125358554316997) (lf 2007269) (lf 131953475846196) (lf 972891874627551274)) (node (lf 14698602707) (lf 3244321) (lf 8855446079352376918102) (lf 14698602707))) (node (node (lf 119307280490633) (lf 140752589619408) (lf 136349643374616) (lf 5534689829625983565832)) (node (lf 3959857203) (lf 16175177957) (lf 136354072559706) (lf 1071939182068449302)) (node (lf 14564237449) (lf 8121147481) (lf 125358687682646) (lf 8781587036667273412678)) (node (lf 8191327264458147414166) (lf 3162439) (lf 16844587020) (lf 8191327264458147414166))))) (node (node (node (node (lf 286739) (lf 53332287348821) (lf 3342663) (lf 138004682096652)) (node (lf 10404369013426501148690) (lf 15504023779) (lf 1736788) (lf 8781650052977196253192)) (node (lf 4094074901) (lf 15906480301) (lf 131956831289446) (lf 936831191234461718)) (node (lf 1044953874766020804) (lf 2056411) (lf 125359358771296) (lf 999917870841004106))) (node (node (lf 1216014783430770704) (lf 123709622493337) (lf 3457381) (lf 16844931098)) (node (lf 2886000675) (lf 61029808136231) (lf 136350985551916) (lf 882787994900283404)) (node (lf 16778772667) (lf 132507192074449) (lf 7527046284777389129752) (lf 1044943972181000218)) (node (lf 15839371460) (lf 2105585) (lf 8855274923874838855732) (lf 15839371460))) (node (node (lf 117110136316053) (lf 6510321755) (lf 3449251) (lf 138001997414442)) (node (lf 26941055131661) (lf 66528037642341) (lf 125356808634426) (lf 108856349114380)) (node (lf 17181425840) (lf 2056403) (lf 112161729380396) (lf 1044953867785797664)) (node (lf 12396716473473078771728) (lf 3293455) (lf 8486457149184428113996) (lf 12396716473473078771728))) (node (node (lf 2214797335) (lf 15034212570) (lf 3506559) (lf 1130525565549002822)) (node (lf 4228243499) (lf 1630362445313294378) (lf 136353669906516) (lf 81368826773524)) (node (lf 15503909063) (lf 8121147479) (lf 131953878499386) (lf 8781623053369664536624)) (node (lf 102762974726248130400518164) (lf 3522861) (lf 137997836189704) (lf 102762974726248130400518164)))) (node (node (node (lf 4630585349) (lf 66526426882073) (lf 3391829) (lf 137998775877654)) (node (lf 2214764557) (lf 107598678076773038304280612) (lf 1867876) (lf 738671705165299724)) (node (lf 134152566751380) (lf 909415) (lf 98966247473176) (lf 96760244731930)) (node (lf 6107537483) (lf 2105595) (lf 136354743648356) (lf 8560289168072744091736))) (node (node (lf 2214731785) (lf 15101272217) (lf 3391851) (lf 138001460477984)) (node (lf 12081004709) (lf 135805324288167) (lf 117659824472116) (lf 2818785292)) (node (lf 499771) (lf 974947) (lf 8855247886883911794712) (lf 1071971067906097178)) (node (lf 6376005711) (lf 3252619) (lf 8855355988668131672116) (lf 6376005711))) (node (node (lf 14228553877) (lf 6510321749) (lf 3219847) (lf 138003608223786)) (node (lf 90673421238057828838834188) (lf 16175145191) (lf 116561923440716) (lf 936857579513495564)) (node (lf 5033746499) (lf 1728691) (lf 102266661453876) (lf 8560081973902582349860)) (node (lf 16175079633) (lf 3227927) (lf 8855401042256591503444) (lf 16175079633))) (node (node (lf 5972893719) (lf 53332690018385) (lf 102264782405656) (lf 138003608223818)) (node (lf 7449600047) (lf 893005) (lf 126458199326806) (lf 6493992585651732906004)) (node (lf 13356277897) (lf 16712130775) (lf 131955086458956) (lf 972885277557735492)) (node (lf 1761367) (lf 3309873) (lf 137997836353544) (lf 1761367)))) (node (node (node (lf 145136608681988) (lf 123709622509781) (lf 3359067) (lf 1130522263792844822)) (node (lf 2214846487) (lf 130307766132901) (lf 98967589650476) (lf 882786895388639244)) (node (lf 135252682358950) (lf 1958118) (lf 117657945423896) (lf 90162772344858)) (node (lf 44535388921925) (lf 7449862207) (lf 9150422824656682041388) (lf 44535388921925))) (node (node (lf 5436088337) (lf 52232909840411) (lf 3441009) (lf 138003608223776)) (node (lf 161631296610338) (lf 9076870068535266394278) (lf 126455917625396) (lf 130849265893388)) (node (lf 1564735) (lf 679987) (lf 8855392002071987912728) (lf 107757106135072)) (node (lf 7449731147) (lf 3178761) (lf 8043744285419708792884) (lf 7449731147))) (node (node (lf 10256777031044749778962) (lf 761941) (lf 3441021) (lf 1130525564072607792)) (node (lf 15839133869) (lf 16712016101) (lf 126457528238156) (lf 972891874627551244)) (node (lf 15369609413) (lf 958549) (lf 123157382692916) (lf 891820483057057834)) (node (lf 6107619411) (lf 3195163) (lf 9150593983432754987092) (lf 6107619411))) (node (node (lf 48930482233353) (lf 123709958062288) (lf 119856968712216) (lf 1103512766159634536)) (node (lf 1369155862660497424) (lf 7315693645) (lf 125358956118106) (lf 1044916484390338580)) (node (lf 15637995657) (lf 2023639) (lf 126458065109076) (lf 936857579513528390)) (node (lf 122609976631447) (lf 3277119) (lf 1130531058946473992) (lf 122609976631447)))) (node (node (node (lf 5167751181) (lf 123709622509721) (lf 3514795) (lf 16844668954)) (node (lf 6375596059) (lf 9003056068993060733092) (lf 119858310889516) (lf 972858889278226444)) (node (lf 8120606745) (lf 13577312605488510992464) (lf 126454038577176) (lf 891809487940616218)) (node (lf 44535388872717) (lf 17249018097) (lf 7822257255745224917044) (lf 44535388872717))) (node (node (lf 3556974613) (lf 12765561280206010400794) (lf 3252619) (lf 137999849963558)) (node (lf 3959791659) (lf 1908841) (lf 116560715481146) (lf 114354578259980)) (node (lf 17248542897) (lf 2023651) (lf 8486511163792654336024) (lf 114354578604064)) (node (lf 1712209) (lf 3162383) (lf 8486511179185817124916) (lf 1712209))) (node (node (lf 14362542231) (lf 6510338139) (lf 3383707) (lf 1130525565012131902)) (node (lf 3288719399) (lf 7449698347) (lf 123159530176596) (lf 81366679240724)) (node (lf 1630279) (lf 2007253) (lf 112162668904506) (lf 999917870841004074)) (node (lf 119861130461395) (lf 3277089) (lf 9150593984532266614870) (lf 119861130461395))) (node (node (lf 118757524684948) (lf 1859683) (lf 1409068) (lf 666607513789169672)) (node (lf 1482931) (lf 16175177933) (lf 126458870415456) (lf 1044917583901622294)) (node (lf 15637979273) (lf 8121032793) (lf 126458199326806) (lf 8781623065464292442182)) (node (lf 9076798002144061571222) (lf 3211591) (lf 16844668940) (lf 9076798002144061571222))))))
set_option maxRecDepth 524288 in
private def p12641 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x194133826b00260e24000811300da09d42f58081010a11ba036c38f010e1992000c0f1010603ac05c861900021f9403640eb81060e1c032826b06920cf408d81f90c62022c300406d832601b204fc0270f9a015a036c08300ca0e1c13580010cb21f4c0fa86130cba026c03683ba81071f140af838700ca099c1358001067a0d1c04180b9013e181c31c80ed01d203dc01380ef0cb603ac33540f7812a1e7c089862e81df053c0f783c3087e101a076c38704ce09ac19e83470c961914075c2750226080204fc38f06260cac04f40b980ca0e1c1358267037e0e3c04fc21d04f902760d68313062e0c64152809e8107057c00d8607037603ac032809d080210fc1e18083004d02760dd815f070e09ac0f780b9029e0272075c0e901da18ea05cc1bb0171027e0b28203038d027621e816480ef0c3c2c84001800200be01780290bf9006e1a2833d013d000604e8065070e0004135826703de09b400d80770cc61f4c0fa86150cda00ec0368057079611341ed80a50c6501de0c8800080370e1c133826d013a06cc0d6866b04ea18cc336807700360f7405240018002039c091809d0275027e189831706520aea000c065000206dc04f80ef013a01941c38027078610fc20083cf0c9203ac32387d30c2209ac01d81ef03ea015c036864c81d7053c05cc38704d607bc0b0409f80ca1944000c09d070e099c136800105660c4c32381b5063202e41fe8401089a10fc20483c3038e009c07083f680030e1c135809d013e03ac07b81b50fa607d431d864d0c2201b400041b58c8e06cc32440eb81c203ac31e40f7813a009c1e1843f080202e4323838704d607bc04e87d30c12184205cc38704d607bc3f78648813f0e1c1358267068a0cf41c78313062e0cac19482bb010f07d413e406580ca19bc04380650cea0b7c3274065810e08dc338864901d206d404f8065004e00bc3194065810e08dc338864901d2027c1e1843f079e0f840de865b0f7218fc08983c500ca18ca043c08701ee19bc189832b0cae193c1e380dd00620c5c152827b0cce0acc32080a7032202e213dc03103660eaa043c0f70ce6193c1e38317054a03dc33781ab0066021c32f827b0782199c159864101ca0f4a1e0c1ab0fa9021e18b82a5035600cc073802707820f0c227843f07ae10041f0808702c6199c15987d70c810f1e04a863684f719bc0d580330802100c21f843307860f4401380e50c82044c31b8065078906e601383bf089a10240e240f7846e027c13d8313062e0c6419582a50c92195401880dd01ee0fac1f7843f083a0f841e387d7004e18fc0dc82b30cc509ee0428237071e0e24335827b0c6609c4262425d835e00cc0e3825d02c9186618982b30ca60cac33243f78c860cac32543c98792009a1e2c619046e18520c9c19301ce03a432c82b30cc1064e32286470566064a0dbc649036e194209dc027078a10cc1fb813a872f1f8431641bd872e19c20c9c0e70379021e09180090326021a032c0650c6918e63e48669036619c22f9c3bf004d0f8e30f83d3814e02e63dd80b8828f03c40a343bb8f6e006a1d6c065005e037c00042b385660c5a0dec0ef0ca1001e13881c68003000420e83e3016e001c00187c080030eec1e98000836b06f40da400b8016009c31c83ac880f10040b043f987f2101a2f5c5eb0be518d601d80548c2f07bc132862a8c1f0e34221845508a517ae30b860f00ee17aa30bc06d00d217ba2f9c6170c6a01942f947ef829e05823f6c32b0625111622384448fd704dc0a24415882a107c233440f88aa103a3f4c38f02891f9e1b5826107391f9632d81b70cc1050e1c781428fc3187c16f86268be317c42f6460b81e20522304c03b0fc117e630586090bf202242fd4609811e022c304460b8c16186c04685fc8f3f1e7c30680950c1d1f8e21f83e087bb0f741dcc43f07711f8601387cd00b50fd622f83f48f3f025c04d861a887b18fc1538662877b113c1de433986720e343cf843c8fbf11741ce47ad86a61eb422ec38d0f3e11723eec79308411f260db81bb0cc50ece203802707660f221d7c3c3004d0eae01383bf07860eac1d783b708021f2400b47db804e058c1e187d9887e10023ebc0a701711f560a781628fa70e1c0fc826a8fa300ec3e547cf806201ac01383bf07860eac1d783b7079e000600a800100a91f2e3e580268f9b0f3c21f83c28f970f143d3805487630ec41f747c9800a058a3dbc0270f6e0eda3e3c09b00a91f161c781488f8711341fe4639889e0f02303c6390c5a022c30347c180aa00541e5844d076d1efe1d883e28f7b1184217c455085d1eee1f1802707620f1a3dcc0a7016d0fa6079802707d21ede22683be836b06d4338443986420ed61da84388f6b096c13d47b386c60e6c3cac79507011ec61af815503d11ebe02e811a8f5b0d8c1ce47ab86c203fc08747a986e20e8c1c2c35b070910462238410882f117c20b43f1888e0fc2086c361021904a61c481288f4f10cc1e847a586aa0a443d1c38d084a111c22b420387fa113420441fd84060d040fe47a1871e09f22f8c5f1046e17d23cfc45f08a11e76177818f05c91e6e221842388aa108a3ccc24b05f61e5e066838d07ca10ec22c433b868e0cec1838394847f092c0c7823e8f2b11043c9c45f08b9173e2e785d5041217722e7c20b0422173a1c0c3530701) (ReplayFast.packedGroup 6 0x180609e814487b3064c1b4830d04c20f622a6c0ab0a990cd61f883350215177e131825f0bbd17463cd838085930bf414382c902250e7e1b9835085b30b641cf4429849a094c2e841e183c210a22fec153077517ee09880ab0bd517e612183d68be7073c01041e783ce10a219bc33702a217cc08545f786ae02ac2f5810b066e0dfc0f1459985da0bc417785988beb0b5409d45c584ae094c12c85c48be702a408741e783de079a2f8c6e30dd6022c35245ef850e0b2409d43c38786079a2f6c373056917ae14182ed0bd31e8c12241fd80ba07f22f3c1ef085110e616284388b9b055c21245c3861a0b143d945b5826e0e6a1f4c03901c20fa21fec28105820bcc1fe45a7886a0c7a165c2cb06d911ce1b4830d0731116e185845a837300e40dc43c586b60f12225c1ef08961072236c3870729119e1a983570b69118e14382cd02750f9618683e488bf04bc2d3445d88860e0222dc30f0b8511660b4818683eb0c2c0fa443386be10ca003c037000d033e05580ce88af086407541fd844607f212ec2f304b911561a7811a88a70bac17782ed0b9911461ba82870569113e13981c6889b0d8c3ca8398888f093c10882a2801700ec04d800a887f0bdc12e443d81ca1f5a15ec28305da091215cc2bd067e0ae221dc3630731019e033867c80eb1a04031867e80e701d4039806b0db903761b880dc85630ac405d405b813600ec02d443986ca0e02219c1d906ee0d42218c169031508ee141825c83eb0bac12f81f506660cc417087bd073107d612f82eb03ea08ea212c287084908ee123825f047510b6162849086db0db406ec3a301b9109e18280ad01b11096166811285cf0bbc173441f883e1aac0cb86a6883f06640cd870486df098c13084f4844308841b7422d845a0e120f0c1ef03c10f461e88047069e08ac09c441d86c60e020e6c2ff0399106e12c824d09a10c0607c83008833085c1c64413890202ac24741cd839a0692208c28304890fee05f804187f60104045808d0dc901061fd869301121ae201fc03f08da0114239403f808200fc25642e7850602fc0c782e6880f076c091440183220ed418f43018602035a1ffc43903210ff60c881e904b90fee357870d011e1b7a1fbc45d07350fce178849687df0bac17884a487d70b1c24943e785da0bac28142bb8576057a151c35305450f961b4839a87c706640cb869687c30c841da844887bf0dd41a841f583ea119c20c81eb06160b84197839887bb04f406043db845e09e21ecc79307310f4e1c587eb07a50f5e140824487a7074c10387e703c6104423143d1808e039a169c37105a60e7e1cf80dc879f0c2c1cd43cb8696044a1e3c1c904f90f161d18394878707bc0db436f86de0e121dfc1db0271040608081288777103c211825d066607821d6c2d502250b961788193038a0b921d5c377023103b60ac80ec80db0e940364397832207ac173438d83b204e21c4c22501d50e0e1b0839486870ea40a2432b86ee017411181fe857710440f142b383b602f2151c60f070109de1de83fe806300c400b402d8d7a067c39b4021845e09da008c02d0022067c010428985120d42150c0ff02190a7e09f8394853b08640ec87b0853709cc0e1429182960582147c6f702fe1bc2146c14b02c5047602f8377022d045608a83430239001e0d7800684f7025c1d64275835a058a000c0010be1042e1ac810a83cf0d5c0f341e586ae07920f1c35703c507861ab81e084e30d54148425d86aa0a32122c355051d090e2238424836b11540da4241889a17ca11bc3fb07e5080e1fd83e683eb107c20d41ef883e104a0f6c41f07b107ae21d843083d310ec21341c588be10b20dec43307bd06de22d838c836b114c1c6419388a20e320c8c4590719057e22b838c828700ec3e3413b86ba0a7209cc35f03d5049e1c3824082470e1c121411386ba0a6a087c35d054503de1ae829e81df0d7415040ed86be07b2075c35f03d1039e1b0810e81bb0d6c1c140c18712049a05ec387048902e600085f4816f00042f4409d800217da041c43b07c901961d48394805f00bc04580890d3500be35e808d0dcd00a6133826903ba090a013c027067a0d2408d80130bf1009e00085ed0bde022c2f3401b82ce080200ac22f04f9004e03d801c800300a400081130f3e004a000c7c5002600041a4833d0236186c04c862b0fa6006c0324013805e004c1c4800100ca187c06e80c1017a188418980f90931004e01480130226000431380650c1a01ac00a86210f9e06cc041401580020e1c3f6861b0c5206ac01383bf0786113421f83db079e029402c826d04e2185a009c02f0026000430e80e50c3d004e00086270c3a186c009802703220052009c3bf0786113421f83b707c2004a043c31d038901b60e7827c8053050c014806580020e5a014c7ed000218a401487ed00020e1c1c885fb034a019431340298002188c3f680010c520004036802901070acc31240298fda00a418b82a5010e039c00083910712187431381a50356063c25e813907c501b63f6802906260c6418b82a5010e039c00081ad00da020c01383bf0786113421f84090802097431540878002187a041c0a10c5500a601980290c0901b61c3826b04ce07bc136809c80cb06642684001800200561c3848a802701d400a8003800602da000c02f0f8a03ac05c8083070e)) (q (ReplayFast.packedGroup 6 0x7bc26e864101e202c421d83fb093e126c19b83c3093910ee08084bf09860cdc1e184c087f719041a985da87e307bc017848b05ce109c2cd80910c821eac01e83370912195424383c386a6074c104825705750cde07f838703ba0f7c31642e78c9206920f7c48b00520ea4173402f805e07bc02742e7802a024216ec337095907be203848a83d704cc09a849681ef03dc104821109d503de26d820b09bd028e31980f680830dbc274402f8916190420380a3099e07ac0f78041005e0b7416f82e6866f082425742e786a60d8c1808497026a02fc0da84a908c216d406041ef86020bf420384cf0c820d4c15f8041005e04cc22c82dd036e057c0f783f105ce01141e1833703c50b9e24d80bf07ba12fa172c0af0bdd07ae20381eb0902011424341eb8902028c0178041080e133c32082dd05be121c09983530c7206dc0af846103de0fc40f581dd087602f20f5c1cb09da17dc180849c8397074c10481e2824301142f840a3880e00bc02082df0902121c02281ca8123192c24081eb0242024417380a30c820afc3d5864705ca13ec16284f90c2e056402541eb81220fec08081eb09850fee04880a30c9612c42038647007e12dc02082df03970c4c2f84091846a024402481ca812302440808482812308d404883fb0397028c32584b503950fee04882e7084e0fec23f42e585ce109c05180a905c90e960ac8616812300f417380a30c820d4c126812f010a0124025842707de06dc0f6809102b60e9400f8484874b109c23f42ff894a17e425584d882b70c0c0ad42e787d6028e32580a30c8e0b9c0208301092e0f7405f84a885cf028c0f5c6470f55069605882a08147194c0d280a305fe0c0432a81010c820d4c26e819103d611fc24282e709ee0e9426342e789160b9c2414397817e0e5a1d2c0bf09550bfe0d2864b05fd028e0d2864b01460bfe02481ca81470bf40d28427074a0404238854708d612640c780850c4e1c4405182ff094111c6080847109a2007c05f846f031e1af430180a305fe1312268c0bf097911c608084ab097a11c4042861f0e1a028c17f84d28957007c0c786c8874b040423b84d1093e007c28386b90bfe028c27a82ff874a0e0a0e5c4b10956063c01741a38396068a0d2c2ff0396069232ac101026a04bc32484988ca7106c20384cf84ae096412984cf039a137a20dc253049a106c0e684f4805f00bc25b8711011e1aca036c22500d912de01786e0879705641e5838888b30dfc32041d182b2056c0e8842508b1056e0ad81a6896b190425c82c7058a12d42e684b68ca3056422b40ed844a03b2327c64f09a6091c268464f8496094427a464b8c961902326c12b02621262325c11f08d1137617882ef0a8d092612484dd0496133a172c64106a6122c249848308fe02fc216812d0b9a12140c7879904960c6c17246498602109c1f5c48f07d61902323c4070095068e0ab81a280530e1c01446458192031c3774643808a1a6a320c6410929034e06b83050166034a320c2bf01b918fe1818157034d141e05f84c289ff02bc1a6813a89af141c27f84f903ea135a2fcc4a5017e132a2e8c303022508ee2e8823a8a9b15342c345e7820e04242fc815e8ba70bb42f345358ba6085429a453f8422084c29f45418422084c2a0412581fa02fc092463d879e1f7415e40d581e20352066c12d01990eee1dd845c8c770c1409d420183b20ddc02e8200821f0c0c087463986ae095c0da4637811e023438943ed837a0fb2038c14f0366058a033c07100e6019a31ac1b103761b3a319c0b3015e0c14089463180ba0202317c11f0b25112e0e982090896078a316c0ff04f518ae1aa82a3065e17a21ccc30b07320af2232c147079d0fa60d780a107d107a609781b481ab0a0c0f480d504890e161858363028a04dc1e78465076a0e122b7c2eb05de15ba043c039010d18a6069847e8c4b05641828424875b05641d646238f4610fa06ac0a901a9188611987a88c17056421245e38f5602ca214c257085108ee176823a84630dc41184279844e09e2196c3170659145628a811f0aa50926124825509a1177e12d82788a7b177c29e85e2819b02fc06645f585fa17d2014c029024d176e05f87968bb30d8c15145a780be046a233c35908cd09ee05d861c823b1da43a487510d0e09ec3854115823a045229ec2610bb514ee02e81148a7314e429e82630a7510560ea81d30bb1051e09b81468317059c10e818a830f08740c343e186160f8420e43c7845e01b21d0c21d078d0e6621185a6847b08f40c941f386d607cc1cc43858c160c82118c3a104620e12116c3a1045900560e48014847f092c11f41f3882a07ca208c2ed0821061e0b381868c3b0ddc3d7441187021e6c208461b8fd61f7a12fc25f04c2176229cc25f04c214e22f3c7a3047507960f285e7047517ee1aa85fa8bd70d542f541ff84ce07fa20bc2130a3508f620b823c8343055c0d04619836a11841cc45ed850e17b21d6c2fd0759185e14380f68bdb059c2f645ef85fa17ba21dc25b08750d4617e810e83ef07dc1a843df86ba0a1c1ef45b784c2097c2db461581e2050211fc193082e08fa309c30b087507d60c781f488af076422b459b85de0bc4175859a8c230e4c0a2460f861a0b1418f460d82b20b222e6c3030b991826130820b0899181618582e1065e0e6a1b6c2d106d9) (q (ReplayFast.packedGroup 6 0x7403080bb054a022c3bd87830366027a045c1fb003a0184009805b02fa05bc01b81f9011507ee05d82a5003a0184009805b02fa05bc012808b013f07ec20187a7013e050c39841fb82ca1f540f8878881171b44045872683f3025c0d680690f9600ec398401380b6004c35681ef81161bea0f5c07b00bd016e0be874702de1cf400e807b0dfe07c40bd8743035a02ec152816508061e9c02d87128227178c228828702de044a0f2c6770cf207940f3c0d1053d07960a4839301ad076e0348720812b076c38080950df9076e04d80970e2905a60b481d584ee00420e8c2630b7106760ce819705c107260ed804a831f06c40c7403384aa054c0f3803283870d542e940f3844603ca0e0c01b04f506f617785c882af059c0ab41b982f618c2079c05d009e01fa052c03501e60fb405241af83b203aa0d1c05d0035068617985ae832b0bac2e441798266117a0bac133025e16820b8c40706dd05b6099812f0b4503f617b80fc80370dcc00d4069806e01a2048c0370121040e1af8102810f06c4043416b875209e20b4c1ad0521055e10d8200829f0d0422a414d860607240d0412584a2054c10883ba811b0bd4046410b86ae0aea042c24d010a08f207ec2550bf903d60b3837303b207ea072c1bf0041038e17583e081bf02ac1eb40cf86160c3c2f240cb8176046a064c2110a91031e16680ba818b09bc23940bf826a04bc2cb40b5883e1c0a053c15303c9026639f819b0d7d006e111801a811b070418f403382a610fa018c0ff0c39006629f8534800b001436686c5018a1b2a00bc25f0bc1003e07e82ed026602ac09280bf019e0234085400d84ae094c2eb400b869a0cfc08b4005800a1d54064874e800b032c063874c8007055c006800b000a1a4406f8195075e00cc33d800b000a000c348400d82d600c434e40058d36001434e8693005e00640534005835e002c158869901760a9415686a501c60c7404c8195006619ec00b8005001e003413a86970d1e101414c83b10162030c07a4099876e1f0c0a7400b8d361a4c34a800b013200bc35184910556029a04cc02f016a006404c40b58d261a64005869d0d360f0420287bf016a10f434840b58d3600bc3518179014f0b7c352400b805e1a8c005832901331a940de86928017070c34882a5005e1a8c019867b02e21a740d181b90d3205b434b800f0d26039405380990d421a2c0b4869b03f206ac0a6800b0d1102660b6869702ea1a7c04c80b482e31a8c00c86a5054e05c20e1c2a5017506be01786a280d306b404b806900e906060d6828c8007037c1dc87e3000505e615680ba80331a8c0d782ab0d32060c33d82a5030205e434f8697001e052c03c8019076e1f0c0188162835f1a8c1938314806300bc34d86a3036605c2001c003006102d613781af0346090420480b4837b0b7c34d40b5834606fc34d80b50356070a0dcc2a5037202ec34841b9854a0a9c18a86a4806700cc34641618766058203ac1f100e9068e01b868c813f01a404f417182e21a620cac0350d1906461ea83f902c9063e18e81b88247048c1354033805e1a6c351818300661a720b5c1ab0d3500ce01980950d1500ce00e806102fe0f8c0198037035609cc14d840d037a0292019c1850d3d005e0198016829f053c13a409981321a320abc68b012a1a320a7c14f0d3504c602587aa825314a4088c2fb0a61033617b8526816b02d437a819b0d3902d60cf81970d35028e1ae83610165027e04b81f100b102460d6844e80eb027c1d9800902c101ce014826680cf01cc03380748107095c12c85c6805f033404180b505fa00bc048864106a60afc180811102521eac02386550146128c24c849b02d602140ea82ef047d028e041809102521eac02384cf0caa00f4017864106a6121c17881d5014504a60418301016a033405785ef0921033604180b505fa0afc18080cd0223040427f8128819b02d432080830602033423f802f034612140c782ef050a055c1a983970905033623f812d019a120a081c1d9073d02d6088847f005e020c320848f02ae044417683530322040c0558131016a0a0c1ee848301fa02fc3a5871704720dec19c419185ce12020abc23508350446180808381060faa051c37f0575020e01780a30222020c0ca8157031e0bfc25284e5020212e4027801f0c85055e0178083049604441f7864106a6063c0ab81b5032611840e2819107de030409b8604832300bc320811107de020c125835302ae064c0e2848301f6064405f847e832300bc0c7879d06361d4a0abc111019a1954087c64d095204b424b40cd820207aa041c08309b217340e8408382220fbc051802f0c820afc16281ef056e121404180cd02520d340ab40cd8b9a1322041c2bf0c82043c0548353025a02fc0c98191038a020c066831b05c609fc0abc1570ba1043e0ab810e856f08d431f824883df190416284a302d717342a34111860a028c0178091057e0744088842502d607ba088c11103df0c4c2284111860a109411a816f02ce077c0f7826b0002020408883de83df0dd41438313056d0746320842d0925028e04882bf03de0cdc18283cb045605640e880a3084a0d3413d433783de0cdc32082bf015e0e94216433782b600bc1ee82fe83df0f44048402f812200bc1e883f106020fc41d38149005e024432a83f1099e0a8405487ab007a) (ReplayFast.packedGroup 6 0x84c09981350b29038609981350a49029607080a4835706fc3da41a9859a185a09cc2cd027106761d4846c8057144c015851e814f00bc26c80a709c9001601780050c51066e03d85230b0608342c641998a96072c2a4408d805e02342b085650ac610dc10884450871058e2c8858b02c615e20cbc35307fd054e2c381970af902362b385630aca02342af402b82a600aa03dc07b0af6083c28d419784a605da0cac4f1041e11ea0c8c4e3041213ba088c2f90221063e140818386aa17a204dc0f709ce140410384f280f31e240c1876080df0a1c04d405980b201e40378682831b146c289852103ea1462042c12f0109060e16f8790802f097c2ee8263002d06060e983d30215016e14b829500b60432019c2c1050200ca0bec407049a13da0bdc24d0b0905de1b3820b054505ce10482a282df101c327416984a6095c2994103850e040a0b2c12d088d058e1b28446811b0c2404641238306048a016c2110059049616a8124810f0ea4043416186b2179a053c2f7014d052e179839882930c2c21a846108ca0c8208dc12f023502160eb8263010903d610c80f4802b0ea400a414384ae09642d5412784ae049a09cc3130bd9049e12c85c8824b05641a8412382e6001c15c411b826a1512075c25904a615b204fc257013d03a612b82530ae5022612b808881af065417a81bc81ab095c12985b0819715042ea82150a6d02d600381eb023502b62bc82090b01028e10482130a2d027e12c856881370cfc1a6809980be032a04bc55d023e148203bc39b079e01da04ac11f0aa1024610882090b95023e1088416801702ec0054089826601140854087844e09f203fc7eb0f5901f629c811f001101ee10a820b0a2d00e61bc80390a3901d600e818c8037059c02e801b03fa0774133407186160232035c217035d01a610285de80770c2c01d405b869e03aa02cc68500d61c2202bc2c70716054c029832f0662078412e4055860e0f12016c25502a600b4197833103c210fa029c0fd08b900ee1da82f301aa0c8201cc58f023e156201bc1d3021500d61d48148805b0bdc092402b85ee0a04311402586aa0ff2007c42108560fd41018237001d008e0ce831e802315342ab40098b6e07442de4007803a01fc0bb800901760ab4166807b00fa01840c1802b0162030c15280250046001c01680110efe1dd436d81d50069004601b803b028601541e6876d0da60ef400840378e521c8c05a86b6805b009401180e9006e00e438c81f1005900e601d814300aa0f341de86c700221d5a01bc71d02860f541fc875b006b0604038876e805b027c02c402b854a0094011802b01d200b2015c72f0f1a00ac3be402d8eba1c6c3ac802b80760152010c12703bd002605d8021006a001c03d807d003a018403f818302ee0a9401581b1005a025c01b87d107921f2c1fc800902c61c940cc86b0805b00b40cc81970d7500ae01580990e7100ae04b802b0d9e18d436b81f100ae00ec35a402b812e00ac01c87710ed606ec03a40398336035c3bb4035804201fc0bb818300fa01ec00380bb055a00d43b986d903361e1201ac035007201a43ba819f0db500e63b6819f0da500d639d819f0d85008603f8177030601f403d8007010e022401080bb055a1e343be87450eca1dcc0f88097006a052c3c281b302c10086043808900fe05dc00e807d00f602ec0308053054a0ab402d8095004200e4047878b0ef201a43a0402180421d9a047c3c90f960fe401d80710e51022603f807b00a6028c05d82cd059e0ab407d80b301a2023c303829e810f01fc0bb8183003a01f403d800701760b3416780b10122021c06881a906161362043c1b1054a0184043808902ca01c40c081f10edd0226044871905be1c92044c1b1013600ec0c787cb006e1cca043c4030fb21e9c2058143010e0222048c07f017600740bb818300c201f403d82a5015a026c04840ad8e360b7c3954091807602443ac82df0eed02460dd805703e21d7416f878080af064402b40898e3e076c387407f817602b40588301015a02c400e807f000e0224023807b00a602a4047813d005e0c4c0f2830b0a06132c2728257012102b60038089084a0b240568113872603ec0a4407d80fe01f400e407f80fe02ea06bc14b01ad0086010873480ff01fc16685e2816b07c40b4407f800e044a03dc007003a01fc05a807b0176044e3d5808881af06ec3ed40b580fe00bc35681ef0dfd023e1ba80ff023101fe05d82cd016201fc1c9808b81a2052203fc183000e06a40518183030a0abc16680b10166022c047808b003a060c003807f059a02cc2f180470b8a0abc07f8119057e02a409e80b4811f03fc08c87a103ce023a05ac4d5097a024609785ea811f035c1c9827c81170b3400e807b0bc5022605982870c6501fe20f80b50d52067c383400782fe00bc00340558116015202dc1ad036206ac3bc402180d21d8a009c1230041001e0bd8013000e1cb40bd874301121be2003c00700261ba431b86c0800f004c00e80bb00fe0a940b7817d00b6044c0d68151006e0c4c18c808f0122071c00387090f1e09b402e8268811f102c3ec87d5051e023c36a41138de61cf404786d0813f06ec0c8408b83e2064202dc17d00a6004c02d407f86ea004c0be816f08a2044c15a80b1060e0d2c09c815c80b701fc00e40138026016c0be816f02f6)))) (q (q (ReplayFast.packedGroup 6 0x78c0838550804b0a2c1bc82db00360092030c019060e0362012c0610542024c05083dd01d203dc183802f004902861838155034d024e0308018812304142ec407f851602ca012c28b07ce0092030c06100ef03dc0548071805e0d8c208406185160f44059405789660844256403981aa047c0b4402d82be0cd40c1402b883a11043c98363079e051c071402586c610741518449007605e2011c3a906760e2200fc25302f5003e00782bc8033001400c82a1003e04cc2ac401f8032001415080390056008c229801e8047001400c82a1007200ac1808599003f00bc0a98587005e0d8c22381e10ae9006600c8133054204bc1ee854e8033009401582a101d600bc00c801f00c215b200fc02b00320a840758025003e008c017802d00ae047c1a985d9036a05dc21a807701ae01c40ab858080ef0814017802d0a2a03040c64057805e17640bb821500ee143a011c02b003e0094075802f06a6162c0da8193086a071414180230385007e1808019004a00ac15080eb005e001402b801f00c3154408f85d90a260844105856902ae15aa00fc02f000a00ac00c82a101d6015c01680250bb205dc10a806100ee01fc1678157003e152a03fc02b00320a84017800501d6015c01680250bb205dc10a806100ee1524167801e80ef154c0ab855480c314342fd850e80af00442f54025800a114c1808598803300ac002805705420c0422980eb005e030c00c8025005e05dc1a981b506c61764223806100ea15fc0f0857680eb118421a80c50c1d0186017858103c2058a012c3530bb206d410a843508c20094290401981d601d403085570ada162400c858a80eb0d4c0da843508c2155c2c5811f004b009428f406d880e099a02bc06d005600141a982a1005e03ac03a85990bb2015c108820b0f4601dc0f0854b01be15fa03bc57701be152202bc3530f46015a03ac0eb005e032c03a837d00ee0f740178075041600bc03f81e10aa901fe06581ba80ef00440c785be80eb032c2ec406d805600141a982a1005e03ac03b85d902be090c02b82150a1e143406f851e80af00441eb8588804b0c3430783e508e60fa40cb401986a606d421a81b703da064c3c9830d0c1e009405683e508e6065c0cf8019012500ae0158057010e05ac0e88069844e06e40354057800a0a84015805700da027c22983a90266051409b802f075201a2036c0f307521804017814300da16942dd85c10b5a16cc1b182f5025e05ca036c0f307521804017809100da05d41b382dd02860d4c1c08443035a03f4050406d812203cc01782dd00e9015e002802b00da027c180859905420ea4300810f0be6096c03f402b800a00ac01783a906a60d8c02b811f08a6144c290813304b206d40a4405785420d8c0158005007200bc1d483530122015c051852f0a5a09640a481b507ba0292051c09106c6028c2ae8551083a110c224842f076a0a0c011823a80af0a8400280390056024401780cd0a1e1454109855d0aa2015c0eb407582861762015c30105420014017803900ee00ac03680748147083c2aa407586c6145404a807503ad02560518514805700bc066851506c600e403b802b026a01d60708053012900ae28a81d70426081412b81cf00560b3c0b3807480570d4c01540698bb201a43d640cd844a01241c640cb85f20bdc2c9401f8156007c36240c180920efa056c2c302c101de03b82f705f218ba052c12f0a5502860f4859c81230bdc0d040238616008a046c25b01c901de09481110199006605080a480170d9c1b284ee800b02b400281a902b2171423182e9001604f41508287059a18ec08781b10bde04e407b4005800a0c1406c400585420014005813d024a04dc05680c108c20d8c03b4005811a002c002813f01e204f405682a1005e02440ee8363003102460058005027e071a046c00b000a0a840798363027e02b409e802f038e00642e78091070900662e281ee800b023400580db015a006400280cb061a0d8c2e2813d026e0a841a981f10a2a08440b683f681b702b404682a101af03cc07b408d801602b400285c5027a0a840178353083a110c06b80f8800b0b54002400b811a05640d48611001603ba06bc30501b503061a980eb01f10236046861108c5023605680c101da1714150802f03ce032c1ee81f1028203c40f2812f011902462e780d705ea0242076c0ad018203b407b413b81de05fc09d40c1815a1714150802f035e0a1c16684630c760ba406081da835f02b40f385c5054200bc1a9814101e20f741b18381088615bc0f581b481f3166c08781b481db02ec29d40ad854203b41a1813d01f206bc1d482a1005e00d407880ad03bb07c404f81dd03c902b607c81af07520a8401780f3015a07d6175838483cb145410981e50a4107c606b821305d6148207cc2a101f203b632880ed03aa01220f7c56f054607761c2817881f30774150803501f203c401783dd0ade075c0f5c0e302f1071e17e82d5038d079e00585f483bb00d407882a1005e0d0c09e810f035e166c0ee85d883cb0c2c0cb41e1880e072a0eec0e3024d076e08785d883af027c2ec41d582d60746203826a8397076410d837700ba07fa0e3c35d02760d141ca408f811e14520dec37703ee0eaa0ddc5570aa6043c22341b382b206a20d8c02f0bb106be2f782fd074e073c16a832c835b07a42cf413581c2) (ReplayFast.packedGroup 6 0x56c203816f0ade00241a9848906ce05c401682a3089a0c2c0bc4009899a12ec279800f09f9001600f80bb000a0174008814f00e60caa002c04300120c0416980af00160734002400b80860c04057812505a60f740054005800a1252005c09b021e00bc074849500160e042ec8443002a0fca004c3dd003e010c1ae802f00120ea411881d50042119c244800b002e00640a6803b013e0644104801309c900661748064802f07d40bc4009803e010c1ee80170012026c07480190c7e15ba019c2eb0a15006601780190912002c151816d0266116c304401980321422004c269005e056c203816f0ade135c004822b00320d4c244802d0f0e113416f875e803300e425d84f30a160064280402b84ae05f42704021809e0c5c25d84e7019e048200fc043003e0b2c02380ff0042040c09840218086007c1658047084e173426e82cd01fe0f7c3d5801d07ba00bc02f802102620724112805908fa0d4c022402184d2008402182cb008e109c305860d0225007e0218049003a007c1d48131044a05641c1865100b610c200fc0490086109c05d80ff022a0c5c09b803305420f7400f802b009611fc1b1802f0906123424382f102c9012e28484cd094e14042738369025a0bc41878357049e0fda015c043086608641498495005e11a4246821500f1007e021803307ba01bc05d805f029e09a405e801d0086109c017813102b60eb407d802b003d012600b8047890211a408f8494802f005c021c003091d00ae1b1819b01d600aa01fc42906c600ae1c0844506a6046c1f7815e80270c34009808d0c31007e1888265019e14f408e401785ae0372004c01f0a7a002400b835302660bac01f802a806b0f1c01a403b86c60e0422087930bb2020c09383a9007606ac239403581f600d2015c02b0af500fe0bb85810afe0d4c2ec81b500e9005620782f1002900ee20e8449076a170c18681370c2a0c8a00cc35907b1003e1ac80848007003c0018494802303cc0348086801f0dc41168011001e1ea4114801880231884008803381fe0dc41d180dd04420b4404c40118076003c008855706e20b6400887a9040a0e8c110836d0aba15542a9850f0ab6074c130830d0066018c0f940118f52081406e82bf074608841ee836d06e20b6401f857b0b1615cc2c4856303a60bcc140812b002100fe1d1822107ba0db41b882d9008e00fc02180338f5208141d1822106da03741b882d90516012422981810afe1604019856a809306141ad830700a202dc1ca403f86aa1484288851705e604ac01f404786aa15e42b085770ae20bcc09583d8807f09841b5861a801f1ea4119828b034a03743d4818507ba0afc1d1803b00a2088402f80670a1e1444007850c807708a43d4400f8156003a01cc12f026616a2011c1d3011100662e28429070e0152009c30d080100460c181090215000e1458013002202c423f80230542104c0268039003200fc0e680030dda03ec3224039805e008c008801308fe0be41458413011e0f7408780390c55008e009828b01620a8401d8407002600441aa802307ba0be40248419008d00ee145801301620a8400883dd0026043c145802308260be401784070076176403087a4808f011408f84a909620214257404588ea11dc042846e807700ec08f8477048e11e201dc4b3048e12c2008c013051602c401d828b002602c401783dd05420114074847f05f2043c2ec801100ad011620381cb0516004c05882a1003e11fc17c83dd005e122408783550bb200b6105802b898a021427a40238a86047c2864015802a0662008c011021217aa00ac0450a910046145810f002a004405580c8802b0d540164013805e008c01583610542011c009801d013a0ea404580648027011c01582a101521eac01e8361004600bc14583d1060200d400a80f100d605740ce8313002618b40c58123030d004e14583e703be004c0df804b064a10d421182bc809709242728415014d011e01587ab008e012c017802300560a84023801d013a02a407f8361051601b41bb805303b20a22036c36300f61042023c02b054201b43d5804700ed01b600d862c80d70c1c068801880c3054422b807a8077005400c402b80fe0182012c0070c61008e01783790516009401d802306c203fc15080a900560ddc03682cf026201ac07a815107ce096c138836308421e4c1ce8137022e1fa415481bc8057008c150803b015203fc1bc802f051601b41ba82cf00be046409b836308220d8c31e819480470c04015802507520e84015802505160874017803b00e2059c04b8023003202a40ae801d031206fc0a5407186f20a2c036402b860200ec01283a9005e025c01180950055008e179836307520a0c0a48423057a0974054815100460062036c30105b500ee012806d00ba087c01d82a10062001c040406d804a00ec1b082a1075200d4068819d04d60f6a01dc025051600540598018804b0c041bc828b05b60094038803b0262014e03680f48077009403e808f012e00bc20e84490076023c029407d80fe01c414e801880e301c41508025005e025c03e807b083a112404b809100770c1c01d409180f6014e20e8443081e108c28a809706c6014c17985c5012602442a8407d80f6028412d82b300f90286017841d08821e4c3094071804a02a403d80708127145414584530b8a15b422382450666)) (q (ReplayFast.packedGroup 3 0x109c01a400b803e002c00d800b000a1eac01e801f07a2188407f800300120f7c01481de801700143d5803d003e0f443108101000618b4004842700160e9c17e83828017026c01783ef001600a401f400b813613cc273800d017e00da004c02f09da1384282802b0895001602180050012002c09c4009808600140058009001e0d7400c83a905960f7401780110912005c2e6809f0bb2082424340118626013c25d850b09ce0c2c090400f8c4a02bc0d9400b86020b92004c043000a0b2c004809b08ce0f7401780e90016107422185cd0ade03e42ec80d302f203c4071400b897613cc019802309cd00261ee8043005e) (q (ReplayFast.packedGroup 2 0x10c00e8007813a031c0134001800a0d241a38001009201740e04001800a0e1c1c7826b00160f6c0028043068a0e44000813b000e009a000c38704d602e40008040801700141a4833d0086169c02382cb0175001600280ff003e0434005822f001a0094018400d803e002c00287ab007a0f4431080030012) (ReplayFast.packedGroup 1 0x5068e00040058003034618b2001c001000a002c1e886210692039c01e802f00060024003800500020a8419e8349016a039a005c005005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12641 : (runProg 5 (evenMask 217) (s12641,get4 s12641 0) p12641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3902 u20 20) 69) u84 84)
  have u53 := (R (R (R u69 (R Z4176 u20 20) 69) u84 84) u117 117)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u78 := (R (R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94) u110 110)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u14 := (R (R (R u69 (R Z4052 u20 20) 69) u78 78) u84 84)
  have good : Claims4 f s12641 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2239,Z3645,(R Z6076 u70 70)⟩,⟨(R (R Z597 u80 80) u92 92),(R u57 Z2509 57),(R (R u69 (R Z4128 u20 20) 69) u84 84),(R Z6749 u80 80)⟩,⟨(R u121 Z1268 121),(R u126 Z2813 126),(R u69 Z4668 69),(R Z7201 u80 80)⟩,⟨(R u100 Z1861 100),(R Z3092 u64 64),(R (R Z5162 u20 20) u84 84),(R Z7833 u101 101)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z2276 100),Z3775,(R Z6252 u77 77)⟩,⟨(R u7 Z725 7),Z2611,(R u69 Z4228 69),(R Z6898 u70 70)⟩,⟨Z1447,(R Z2900 u64 64),(R (R Z4765 u20 20) u84 84),(R Z7349 u77 77)⟩,⟨(R (R Z1971 u101 101) u110 110),(R u126 Z3302 126),Z5331,(R (R Z1971 u101 101) u110 110)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z2345 u77 77) u101 101) u110 110),Z3858,Z6440⟩,⟨(R u53 Z1038 53),Z2667,(R u69 Z4388 69),(R (R Z6944 u70 70) u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u121 Z2956 121),Z4886,(R (R Z7478 u80 80) u101 101)⟩,⟨Z2044,Z3384,Z5405,Z2044⟩⟩,⟨⟨Z546,(R u63 Z2407 63),Z3882,Z6600⟩,⟨(R u7 Z1137 7),(R (R u53 Z2740 53) u61 61),(R u69 Z4568 69),(R (R Z7062 u77 77) u101 101)⟩,⟨(R (R Z1787 u3 3) u36 36),(R u126 (R u121 Z2998 121) 126),(R (R Z5105 u20 20) u84 84),(R Z7683 u85 85)⟩,⟨Z2157,Z3501,Z5820,Z2157⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2245,Z3689,(R Z6108 u77 77)⟩,⟨(R u14 Z653 14),(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R u69 (R Z4156 u20 20) 69) u84 84),(R Z6884 u70 70)⟩,⟨(R u28 Z1302 28),(R u53 Z2826 53),(R u69 Z4704 69),Z7288⟩,⟨(R u100 Z1866 100),(R u126 (R u121 Z3157 121) 126),(R (R Z5173 u20 20) u84 84),(R Z7838 u101 101)⟩⟩,⟨⟨(R u7 Z335 7),(R u100 Z2282 100),Z3782,(R Z6276 u77 77)⟩,⟨Z864,Z2643,(R u69 Z4260 69),(R (R Z6911 u70 70) u101 101)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z2911,Z4778,(R Z7382 u77 77)⟩,⟨(R (R Z1976 u70 70) u110 110),(R u126 (R u96 Z3306 96) 126),Z5338,(R (R Z1976 u70 70) u110 110)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R u62 Z2354 62),Z3862,(R (R Z6472 u85 85) u101 101)⟩,⟨Z1082,Z2693,(R u69 Z4404 69),(R (R (R Z6976 u70 70) u85 85) u101 101)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u121 Z2960 121),(R (R Z5063 u20 20) u84 84),(R Z7487 u80 80)⟩,⟨(R u100 Z2067 100),Z3390,Z5714,(R u100 Z2067 100)⟩⟩,⟨⟨Z553,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R u69 (R Z3980 u20 20) 69) u84 84),Z6652⟩,⟨(R u7 Z1145 7),Z2772,(R u69 Z4592 69),(R Z7080 u80 80)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u63 (R u57 Z3029 57) 63),(R (R Z5138 u20 20) u84 84),Z7731⟩,⟨(R Z2183 u110 110),Z3545,Z5960,(R Z2183 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2254,Z3710,(R Z6188 u85 85)⟩,⟨(R u14 Z677 14),Z2586,(R (R u69 (R Z4172 u20 20) 69) u84 84),(R Z6888 u70 70)⟩,⟨(R u91 Z1381 91),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z4754 u20 20) u84 84),(R (R (R Z7301 u77 77) u80 80) u101 101)⟩,⟨(R u53 Z1885 53),(R u126 Z3197 126),(R (R Z5184 u20 20) u84 84),Z7851⟩⟩,⟨⟨(R u7 Z340 7),Z2287,Z3806,(R Z6324 u80 80)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2649,(R u69 Z4284 69),(R (R Z6925 u70 70) u77 77)⟩,⟨(R u62 Z1518 62),(R u57 Z2940 57),Z4853,(R Z7393 u77 77)⟩,⟨(R u7 Z1987 7),Z3326,Z5375,(R u7 Z1987 7)⟩⟩,⟨⟨(R (R Z492 u66 66) u78 78),(R u62 Z2362 62),Z3873,(R Z6492 u85 85)⟩,⟨Z1115,(R u100 Z2700 100),(R u69 Z4524 69),(R Z7020 u70 70)⟩,⟨Z1712,(R u121 Z2964 121),(R (R Z5077 u20 20) u84 84),Z7631⟩,⟨(R (R Z2080 u72 72) u103 103),Z3427,Z5761,(R (R Z2080 u72 72) u103 103)⟩⟩,⟨⟨(R u28 Z558 28),Z2463,(R u69 Z4008 69),(R Z6672 u101 101)⟩,⟨Z1182,(R u62 (R u53 Z2781 53) 62),(R u69 Z4612 69),(R Z7146 u101 101)⟩,⟨(R u100 Z1850 100),(R u121 (R u91 Z3048 91) 121),(R (R Z5148 u20 20) u84 84),Z7808⟩,⟨Z2198,Z3566,(R Z6008 u101 101),Z2198⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R u100 Z2270 100),Z3738,Z6224⟩,⟨(R u7 Z714 7),Z2602,(R u69 Z4200 69),(R Z6894 u70 70)⟩,⟨(R (R u91 Z1390 91) u92 92),Z2878,(R (R Z4760 u20 20) u84 84),(R (R Z7336 u77 77) u85 85)⟩,⟨Z1928,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5262,Z1928⟩⟩,⟨⟨(R u7 Z344 7),Z2313,Z3829,(R Z6348 u80 80)⟩,⟨(R (R Z940 u3 3) u20 20),Z2662,(R u69 Z4304 69),(R (R (R Z6934 u70 70) u80 80) u85 85)⟩,⟨(R u63 Z1569 63),(R (R u57 Z2948 57) u61 61),Z4868,(R Z7463 u80 80)⟩,⟨(R u7 Z1995 7),Z3353,Z5383,(R u7 Z1995 7)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R u62 (R u14 Z2368 14) 62),Z3877,Z6576⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u100 Z2709 100),(R u69 Z4544 69),(R Z7030 u70 70)⟩,⟨(R u100 Z1752 100),(R u62 (R u57 Z2972 57) 62),(R (R Z5082 u20 20) u84 84),(R Z7668 u85 85)⟩,⟨(R u121 Z2112 121),Z3456,Z5793,(R u121 Z2112 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z2503 u80 80) u110 110),(R u69 Z4024 69),Z6712⟩,⟨(R u96 Z1223 96),(R u62 Z2790 62),(R u69 Z4632 69),Z7165⟩,⟨(R u100 Z1856 100),Z3071,(R (R Z5154 u20 20) u84 84),(R Z7822 u101 101)⟩,⟨Z2233,Z3613,(R Z6032 u70 70),Z2233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2240,Z3647,(R (R Z6080 u70 70) u101 101)⟩,⟨(R u14 Z603 14),(R u57 (R u53 Z2512 53) 57),(R (R u69 (R Z4136 u20 20) 69) u84 84),Z6762⟩,⟨Z1288,(R u126 Z2815 126),(R u69 Z4684 69),(R Z7266 u101 101)⟩,⟨(R u100 Z1863 100),(R Z3119 u92 92),(R (R Z5163 u20 20) u84 84),(R Z7835 u101 101)⟩⟩,⟨⟨(R u7 Z314 7),(R u100 Z2277 100),Z3776,(R Z6260 u77 77)⟩,⟨(R u14 Z771 14),Z2612,(R u69 Z4236 69),(R Z6899 u70 70)⟩,⟨Z1461,(R Z2903 u64 64),(R (R Z4766 u20 20) u84 84),(R Z7376 u77 77)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u110 110),(R u126 (R u96 Z3303 96) 126),Z5333,(R (R (R Z1972 u70 70) u101 101) u110 110)⟩⟩,⟨⟨Z456,(R (R (R Z2346 u77 77) u101 101) u110 110),Z3859,(R Z6452 u85 85)⟩,⟨Z1076,Z2668,(R u69 Z4392 69),(R (R Z6945 u70 70) u80 80)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u121 Z2957 121),(R (R Z5057 u20 20) u84 84),(R Z7481 u80 80)⟩,⟨(R Z2052 u36 36),Z3385,Z5409,(R Z2052 u36 36)⟩⟩,⟨⟨(R u28 Z549 28),(R u63 Z2413 63),Z3883,(R Z6632 u101 101)⟩,⟨(R u7 Z1139 7),(R (R u53 Z2741 53) u61 61),(R u69 Z4572 69),(R Z7067 u77 77)⟩,⟨(R (R Z1788 u3 3) u36 36),(R u63 (R u57 Z3019 57) 63),(R (R Z5108 u20 20) u84 84),Z7717⟩,⟨Z2159,Z3505,Z5821,Z2159⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z2248,Z3691,(R Z6112 u80 80)⟩,⟨(R u14 Z654 14),Z2560,(R (R u69 (R Z4160 u20 20) 69) u84 84),(R (R Z6885 u70 70) u77 77)⟩,⟨Z1313,(R u63 (R u53 Z2827 53) 63),(R u69 Z4724 69),Z7291⟩,⟨(R u100 Z1868 100),(R u62 Z3193 62),(R (R Z5175 u20 20) u84 84),(R Z7839 u101 101)⟩⟩,⟨⟨(R u7 Z336 7),(R u100 Z2283 100),Z3783,(R Z6284 u77 77)⟩,⟨Z882,Z2645,(R u69 Z4272 69),(R Z6912 u70 70)⟩,⟨(R u62 Z1507 62),Z2914,Z4785,(R (R Z7383 u77 77) u101 101)⟩,⟨(R u7 Z1981 7),Z3318,Z5363,(R u7 Z1981 7)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R u62 Z2356 62),Z3863,(R Z6476 u85 85)⟩,⟨Z1088,Z2694,(R u69 Z4412 69),(R (R Z6980 u70 70) u85 85)⟩,⟨(R u1 Z1663 1),(R u121 Z2961 121),(R (R Z5064 u20 20) u84 84),(R (R Z7506 u85 85) u101 101)⟩,⟨(R u100 Z2068 100),Z3422,Z5718,(R u100 Z2068 100)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z2453 u79 79) u103 103) u127 127),(R u69 Z3984 69),(R Z6656 u101 101)⟩,⟨(R u7 Z1146 7),(R u62 (R u53 Z2774 53) 62),(R u69 Z4596 69),(R Z7081 u80 80)⟩,⟨(R u100 Z1846 100),(R u63 (R u57 Z3030 57) 63),(R (R Z5139 u20 20) u84 84),Z7798⟩,⟨(R Z2185 u110 110),Z3547,Z5964,(R Z2185 u110 110)⟩⟩⟩,⟨⟨⟨Z141,Z2258,Z3713,Z6200⟩,⟨(R u14 Z678 14),Z2590,(R (R u69 (R Z4180 u20 20) 69) u84 84),(R (R Z6889 u70 70) u85 85)⟩,⟨(R u91 Z1384 91),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z4757 u20 20) u84 84),(R (R Z7305 u77 77) u80 80)⟩,⟨(R u53 Z1888 53),(R u126 Z3201 126),Z5197,(R u53 Z1888 53)⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z2288 100),Z3823,(R (R Z6328 u80 80) u101 101)⟩,⟨(R (R (R Z914 u66 66) u81 81) u84 84),Z2658,(R u69 Z4288 69),(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R u57 Z2945 57),Z4861,(R Z7437 u80 80)⟩,⟨(R u7 Z1990 7),Z3328,Z5376,(R u7 Z1990 7)⟩⟩,⟨⟨Z493,(R u62 (R u14 Z2364 14) 62),Z3874,Z6508⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z2703,(R u69 Z4528 69),(R Z7021 u70 70)⟩,⟨Z1729,(R u62 (R u57 Z2966 57) 62),(R (R Z5078 u20 20) u84 84),(R (R Z7637 u85 85) u101 101)⟩,⟨(R u57 Z2086 57),Z3428,Z5769,(R u57 Z2086 57)⟩⟩,⟨⟨(R u28 Z560 28),Z2472,(R u69 Z4012 69),Z6680⟩,⟨(R (R Z1203 u20 20) u32 32),(R u62 Z2783 62),(R u69 Z4616 69),Z7156⟩,⟨(R u100 Z1851 100),(R u121 Z3058 121),(R (R Z5150 u20 20) u84 84),Z7811⟩,⟨Z2212,Z3570,Z6016,Z2212⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z2272,Z3739,(R (R Z6236 u77 77) u80 80)⟩,⟨(R u7 Z716 7),Z2607,(R u69 Z4216 69),(R (R Z6895 u70 70) u101 101)⟩,⟨(R (R u91 Z1391 91) u92 92),Z2885,(R (R Z4761 u20 20) u84 84),(R (R Z7338 u77 77) u85 85)⟩,⟨Z1931,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5265,Z1931⟩⟩,⟨⟨(R u1 Z398 1),(R Z2316 u61 61),Z3830,(R Z6404 u85 85)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z2663,(R u69 Z4308 69),(R (R Z6938 u70 70) u80 80)⟩,⟨(R (R Z1574 u27 27) u32 32),(R u121 Z2952 121),Z4869,(R Z7467 u80 80)⟩,⟨(R u7 Z1996 7),Z3357,Z5384,(R u7 Z1996 7)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z2401,Z3878,(R Z6580 u101 101)⟩,⟨(R (R Z1128 u70 70) u94 94),(R Z2714 u84 84),(R u69 Z4556 69),(R Z7033 u70 70)⟩,⟨Z1755,(R u126 (R u121 Z2992 121) 126),(R (R Z5083 u20 20) u84 84),(R Z7669 u85 85)⟩,⟨(R u121 Z2115 121),Z3469,Z5794,(R u121 Z2115 121)⟩⟩,⟨⟨Z574,(R (R Z2504 u80 80) u110 110),(R u69 Z4040 69),(R Z6713 u70 70)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R u62 Z2792 62),(R u69 Z4640 69),(R Z7186 u77 77)⟩,⟨(R u100 Z1857 100),(R u28 Z3080 28),(R (R Z5158 u20 20) u84 84),Z7825⟩,⟨Z2236,Z3620,(R (R Z6040 u70 70) u77 77),Z2236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2242,Z3649,(R Z6084 u70 70)⟩,⟨(R u14 Z609 14),(R u57 (R u53 Z2518 53) 57),(R (R u69 (R Z4148 u20 20) 69) u84 84),Z6879⟩,⟨(R u28 Z1299 28),(R u126 Z2816 126),(R u69 Z4688 69),Z7267⟩,⟨(R u100 Z1864 100),(R Z3120 u92 92),(R (R Z5165 u20 20) u84 84),(R Z7836 u101 101)⟩⟩,⟨⟨(R u7 Z316 7),(R u100 Z2279 100),Z3778,(R Z6268 u77 77)⟩,⟨(R Z783 u32 32),Z2613,(R u69 Z4244 69),(R Z6900 u70 70)⟩,⟨(R Z1472 u61 61),(R Z2904 u64 64),Z4768,(R (R Z7377 u77 77) u101 101)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u110 110),(R u126 Z3304 126),Z5334,(R (R (R Z1974 u70 70) u101 101) u110 110)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z2347 u77 77) u101 101),Z3860,(R Z6460 u85 85)⟩,⟨Z1077,Z2671,(R u69 Z4396 69),(R Z6957 u70 70)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u121 Z2958 121),(R (R Z5059 u20 20) u84 84),(R Z7482 u80 80)⟩,⟨(R Z2053 u36 36),Z3386,Z5710,(R Z2053 u36 36)⟩⟩,⟨⟨Z551,(R (R Z2450 u79 79) u127 127),Z3884,Z6636⟩,⟨(R u7 Z1141 7),(R (R u53 Z2743 53) u61 61),(R u69 Z4580 69),(R (R Z7070 u80 80) u85 85)⟩,⟨(R (R Z1790 u3 3) u36 36),(R u57 Z3020 57),(R (R Z5110 u20 20) u84 84),Z7726⟩,⟨Z2161,Z3531,Z5866,Z2161⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2249,Z3692,(R Z6172 u77 77)⟩,⟨(R u14 Z657 14),Z2581,(R (R u69 (R Z4164 u20 20) 69) u84 84),(R (R Z6886 u70 70) u80 80)⟩,⟨(R (R Z1336 u92 92) u94 94),(R u63 Z2830 63),(R (R Z4751 u20 20) u84 84),(R (R (R Z7295 u77 77) u80 80) u85 85)⟩,⟨(R u100 Z1869 100),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5176 u20 20) u84 84),Z7845⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z2285 100),Z3801,(R Z6292 u77 77)⟩,⟨Z908,Z2646,(R u69 Z4276 69),(R Z6915 u70 70)⟩,⟨(R u62 Z1509 62),Z2925,Z4788,(R Z7390 u77 77)⟩,⟨(R u7 Z1984 7),Z3319,Z5367,(R u7 Z1984 7)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u62 (R u14 Z2358 14) 62),Z3866,(R Z6480 u85 85)⟩,⟨Z1098,(R u100 Z2695 100),(R u69 Z4416 69),(R Z6990 u70 70)⟩,⟨(R u1 Z1666 1),(R u121 Z2962 121),(R (R Z5066 u20 20) u84 84),(R Z7510 u85 85)⟩,⟨Z2070,Z3424,Z5740,Z2070⟩⟩,⟨⟨Z555,Z2454,(R u69 Z3988 69),(R Z6660 u101 101)⟩,⟨(R u7 Z1148 7),(R u62 (R u53 Z2777 53) 62),(R u69 Z4600 69),(R Z7083 u85 85)⟩,⟨(R u100 Z1847 100),(R u121 Z3046 121),(R (R Z5141 u20 20) u84 84),Z7802⟩,⟨(R Z2188 u110 110),Z3548,(R Z5968 u77 77),(R Z2188 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z2261,Z3722,(R Z6212 u101 101)⟩,⟨(R u7 Z707 7),Z2598,(R (R u69 (R Z4184 u20 20) 69) u84 84),(R Z6890 u70 70)⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4758 u20 20) u84 84),(R (R Z7306 u77 77) u80 80)⟩,⟨Z1924,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5198,Z1924⟩⟩,⟨⟨(R u7 Z342 7),Z2295,Z3827,(R Z6336 u80 80)⟩,⟨(R (R Z915 u66 66) u81 81),Z2660,(R u69 Z4292 69),(R (R Z6927 u70 70) u77 77)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R u57 Z2946 57),Z4863,(R Z7443 u80 80)⟩,⟨(R u7 Z1992 7),Z3335,Z5380,(R u7 Z1992 7)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R u62 Z2365 62),Z3875,(R Z6512 u101 101)⟩,⟨(R (R Z1124 u85 85) u94 94),(R u100 Z2704 100),(R u69 Z4532 69),(R (R Z7025 u70 70) u101 101)⟩,⟨(R u100 Z1749 100),(R u62 (R u57 Z2970 57) 62),(R (R Z5079 u20 20) u84 84),(R Z7641 u85 85)⟩,⟨(R u57 Z2089 57),Z3430,Z5771,(R u57 Z2089 57)⟩⟩,⟨⟨(R u28 Z563 28),Z2485,(R u69 Z4016 69),Z6708⟩,⟨(R Z1205 u20 20),(R u62 Z2786 62),(R u69 Z4624 69),(R Z7158 u101 101)⟩,⟨(R u100 Z1852 100),(R u121 (R u91 Z3059 91) 121),(R (R Z5151 u20 20) u84 84),Z7814⟩,⟨Z2220,Z3589,Z6020,Z2220⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u100 Z2273 100),Z3756,(R Z6244 u77 77)⟩,⟨(R u7 Z719 7),Z2608,(R u69 Z4220 69),(R Z6896 u70 70)⟩,⟨(R (R u91 Z1392 91) u92 92),Z2888,(R (R Z4762 u20 20) u84 84),(R (R Z7339 u77 77) u85 85)⟩,⟨Z1936,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5329,Z1936⟩⟩,⟨⟨Z440,(R Z2318 u61 61),Z3833,Z6408⟩,⟨(R u53 Z1027 53),Z2664,(R u69 Z4380 69),(R (R (R Z6940 u70 70) u80 80) u101 101)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R u121 Z2954 121),Z4876,(R Z7472 u80 80)⟩,⟨(R u7 Z1997 7),Z3373,Z5390,(R u7 Z1997 7)⟩⟩,⟨⟨(R u91 Z529 91),Z2402,Z3880,Z6588⟩,⟨(R u7 Z1132 7),(R u53 Z2729 53),(R u69 Z4560 69),(R Z7038 u80 80)⟩,⟨(R (R Z1763 u66 66) u97 97),(R u126 (R u121 Z2996 121) 126),(R (R Z5085 u20 20) u84 84),(R Z7678 u85 85)⟩,⟨(R u121 Z2121 121),Z3471,Z5799,(R u121 Z2121 121)⟩⟩,⟨⟨Z587,(R (R Z2506 u80 80) u110 110),(R u69 Z4044 69),Z6731⟩,⟨(R u57 Z1242 57),(R u126 Z2809 126),(R u69 Z4644 69),(R Z7187 u77 77)⟩,⟨(R u100 Z1859 100),(R u28 Z3081 28),(R (R Z5159 u20 20) u84 84),Z7826⟩,⟨Z2237,Z3642,(R (R Z6044 u70 70) u80 80),Z2237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2243,Z3651,(R Z6100 u70 70)⟩,⟨(R Z625 u5 5),(R u121 Z2535 121),(R (R u69 (R Z4152 u20 20) 69) u84 84),Z6882⟩,⟨(R u28 Z1300 28),(R u126 Z2818 126),(R u69 Z4700 69),(R Z7278 u101 101)⟩,⟨(R u100 Z1865 100),(R u126 (R u121 Z3156 121) 126),(R (R Z5172 u20 20) u84 84),(R Z7837 u101 101)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2281,Z3780,(R (R Z6272 u77 77) u101 101)⟩,⟨(R u1 Z823 1),Z2632,(R u69 Z4248 69),(R Z6909 u70 70)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z2910,Z4773,(R Z7381 u77 77)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),(R u126 (R u96 Z3305 96) 126),Z5337,(R (R (R Z1975 u70 70) u101 101) u110 110)⟩⟩,⟨⟨Z482,(R u62 Z2351 62),Z3861,(R Z6468 u85 85)⟩,⟨Z1079,Z2677,(R u69 Z4400 69),(R (R Z6975 u70 70) u85 85)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z2959 121),(R (R Z5062 u20 20) u84 84),(R Z7484 u80 80)⟩,⟨(R Z2055 u36 36),Z3388,Z5712,(R Z2055 u36 36)⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z2451 u79 79) u103 103) u127 127),Z3885,Z6644⟩,⟨(R u7 Z1143 7),(R (R u53 Z2744 53) u61 61),(R u69 Z4584 69),(R (R Z7076 u80 80) u101 101)⟩,⟨(R u100 Z1799 100),(R u57 Z3021 57),(R (R Z5112 u20 20) u84 84),Z7729⟩,⟨Z2162,Z3534,(R Z5956 u70 70),Z2162⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2252,Z3708,(R Z6176 u80 80)⟩,⟨(R u14 Z663 14),Z2582,(R (R u69 (R Z4168 u20 20) 69) u84 84),(R Z6887 u70 70)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u63 (R u53 Z2836 53) 63),(R (R Z4752 u20 20) u84 84),(R (R Z7296 u77 77) u80 80)⟩,⟨(R u53 Z1879 53),(R u126 Z3195 126),(R (R Z5181 u20 20) u84 84),Z7849⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z2286 100),Z3803,(R Z6316 u80 80)⟩,⟨(R (R (R Z911 u66 66) u81 81) u84 84),Z2648,(R u69 Z4280 69),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R u57 Z2939 57),Z4796,(R Z7391 u77 77)⟩,⟨(R u7 Z1986 7),Z3322,Z5370,(R u7 Z1986 7)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R u62 Z2360 62),Z3868,(R Z6484 u85 85)⟩,⟨Z1101,(R u100 Z2698 100),(R u69 Z4516 69),(R Z7017 u70 70)⟩,⟨(R u1 Z1672 1),(R u121 Z2963 121),(R (R Z5074 u20 20) u84 84),Z7520⟩,⟨(R u100 Z2073 100),Z3425,Z5758,(R u100 Z2073 100)⟩⟩,⟨⟨(R u28 Z556 28),Z2459,(R u69 Z3996 69),(R Z6664 u101 101)⟩,⟨(R u7 Z1149 7),(R u62 (R u53 Z2780 53) 62),(R u69 Z4604 69),Z7084⟩,⟨(R u100 Z1848 100),(R u121 Z3047 121),(R (R Z5145 u20 20) u84 84),(R Z7804 u101 101)⟩,⟨Z2189,Z3550,(R Z5972 u80 80),Z2189⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z2269,Z3733,Z6220⟩,⟨(R u7 Z710 7),Z2599,(R u69 Z4192 69),(R Z6893 u70 70)⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z4759 u20 20) u84 84),(R (R Z7308 u77 77) u85 85)⟩,⟨Z1925,(R u63 Z3231 63),Z5233,Z1925⟩⟩,⟨⟨(R u7 Z343 7),Z2310,Z3828,(R Z6340 u80 80)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2661,(R u69 Z4296 69),(R (R Z6931 u70 70) u77 77)⟩,⟨Z1553,(R u57 Z2947 57),Z4865,(R (R Z7462 u80 80) u101 101)⟩,⟨(R u7 Z1993 7),Z3351,Z5382,(R u7 Z1993 7)⟩⟩,⟨⟨(R Z515 u3 3),(R u62 (R u14 Z2367 14) 62),Z3876,Z6524⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u100 Z2706 100),(R u69 Z4536 69),(R Z7027 u70 70)⟩,⟨(R u100 Z1750 100),(R u62 (R u57 Z2971 57) 62),(R (R Z5081 u20 20) u84 84),(R Z7660 u85 85)⟩,⟨(R u57 Z2095 57),Z3443,Z5772,(R u57 Z2095 57)⟩⟩,⟨⟨Z564,(R (R Z2502 u80 80) u110 110),(R u69 Z4020 69),Z6710⟩,⟨(R (R Z1207 u20 20) u32 32),(R u62 Z2789 62),(R u69 Z4628 69),(R Z7161 u101 101)⟩,⟨(R u100 Z1854 100),(R u121 (R u91 Z3060 91) 121),(R (R Z5152 u20 20) u84 84),(R Z7818 u101 101)⟩,⟨Z2228,Z3610,Z6024,Z2228⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z2275,Z3763,(R (R Z6248 u77 77) u85 85)⟩,⟨(R u7 Z720 7),Z2610,(R u69 Z4224 69),(R Z6897 u70 70)⟩,⟨(R u28 Z1410 28),(R Z2899 u64 64),(R (R Z4763 u20 20) u84 84),(R Z7346 u77 77)⟩,⟨Z1937,(R u126 Z3301 126),Z5330,Z1937⟩⟩,⟨⟨(R u14 Z452 14),(R Z2320 u61 61),Z3854,(R Z6428 u101 101)⟩,⟨(R u53 Z1032 53),Z2666,(R u69 Z4384 69),(R (R Z6941 u70 70) u80 80)⟩,⟨(R u96 Z1641 96),(R u121 Z2955 121),Z4884,(R (R Z7474 u80 80) u101 101)⟩,⟨Z2030,Z3382,Z5398,Z2030⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u63 Z2404 63),Z3881,Z6592⟩,⟨(R u7 Z1135 7),(R u53 Z2735 53),(R u69 Z4564 69),(R (R Z7056 u77 77) u85 85)⟩,⟨Z1765,(R u126 (R u121 Z2997 121) 126),(R (R Z5104 u20 20) u84 84),(R Z7682 u85 85)⟩,⟨(R (R Z2131 u73 73) u97 97),Z3472,Z5800,(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z2507,(R (R u69 (R Z4124 u20 20) 69) u84 84),(R Z6733 u80 80)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u126 Z2812 126),(R u69 Z4656 69),(R Z7200 u80 80)⟩,⟨(R u100 Z1860 100),(R u28 Z3091 28),(R (R Z5160 u20 20) u84 84),Z7829⟩,⟨Z2238,Z3644,(R (R Z6056 u70 70) u85 85),Z2238⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12641 ok12641)
