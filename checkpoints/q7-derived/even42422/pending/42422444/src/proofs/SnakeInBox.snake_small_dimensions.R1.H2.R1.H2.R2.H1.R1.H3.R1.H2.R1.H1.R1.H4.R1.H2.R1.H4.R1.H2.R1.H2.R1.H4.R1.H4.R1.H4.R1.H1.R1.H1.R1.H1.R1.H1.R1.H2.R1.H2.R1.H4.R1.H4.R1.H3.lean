import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s12960 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1450033) (lf 1108019663920054450) (lf 136354878455872)) (node (lf 1433739) (lf 106115691405495) (lf 3391797) (lf 1103500666968145956)) (node (lf 120407194837147) (lf 8634004080183119200394) (lf 16644882567) (lf 8781623039076013375510)) (node (lf 94569074278532) (lf 123710025195679) (lf 105558753935412) (lf 94569074278532))) (node (node (lf 7158066364012550996100) (lf 12282388643) (lf 2007277) (lf 125358016462924)) (node (lf 1187977) (lf 175926222913568) (lf 3195211) (lf 828752500516749320)) (node (lf 88521223397517) (lf 1695943) (lf 918820091528314908) (lf 828759099465662500)) (node (lf 319497) (lf 15772475619) (lf 16644866100) (lf 319497))) (node (node (lf 1237127) (lf 9076653868811560468630) (lf 140753462083774) (lf 125359358738516)) (node (lf 10182981046450943836164) (lf 15235342531) (lf 837755301926486044) (lf 6272640659568023879692)) (node (lf 14966595743) (lf 123159128408208) (lf 136354878160924) (lf 8781505959779352690736)) (node (lf 8633859947400709554314) (lf 130307900137643) (lf 136354878373942) (lf 8633859947400709554314))) (node (node (lf 81000833945388945089052676) (lf 855787295844155546) (lf 3244303) (lf 1053967672163516512)) (node (lf 14563942549) (lf 927851487757353094) (lf 136351925231674) (lf 7305703368091958116372)) (node (lf 123708011454621) (lf 122060489244874) (lf 1117004869317263404) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 16040943791) (lf 136354878406714) (lf 8707655931444491223180)))) (node (node (node (lf 1335429) (lf 532529) (lf 16712130791) (lf 119860189937748)) (node (lf 1695879) (lf 12953575607) (lf 3391803) (lf 1103490773510832196)) (node (lf 120409073901723) (lf 13758980293) (lf 8264916049926136627228) (lf 828753601236353050)) (node (lf 1368103) (lf 14967070879) (lf 112155823800372) (lf 1368103))) (node (node (lf 9463472261) (lf 169328347856932) (lf 17249001711) (lf 8265123241897275113548)) (node (lf 1204243) (lf 9445602264933595545760) (lf 3285391) (lf 7010528434717234380808)) (node (lf 720662262378037388) (lf 14966972619) (lf 1008892084881096732) (lf 891813892429758502)) (node (lf 401417) (lf 9003074083391570215076) (lf 8264979114614571089974) (lf 401417))) (node (node (lf 900799099506311300) (lf 16711688377) (lf 2105537) (lf 15436906580)) (node (lf 1237015) (lf 1459208065340948484) (lf 1008892087766876188) (lf 5903633724897170210836)) (node (lf 12819095703) (lf 119860928987282) (lf 8264961094718503436332) (lf 8781532981377116962864)) (node (lf 26941055131685) (lf 1071986469458690218) (lf 1008916280176803898) (lf 26941055131685))) (node (node (lf 112711552868493) (lf 12685107373) (lf 3211543) (lf 16644882660)) (node (lf 12416458889) (lf 972888033719779464) (lf 126457528508492) (lf 8781541973183208931348)) (node (lf 11208532131) (lf 794715) (lf 126455380607020) (lf 11208532131)) (node (lf 1433647) (lf 909361) (lf 105558888316992) (lf 1433647)))) (node (node (node (lf 1335431) (lf 105564995961004) (lf 16577781943) (lf 125358956937306)) (node (lf 7600842271574581133446) (lf 12819325103) (lf 3375425) (lf 7010393326728413020168)) (node (lf 8043618172539877081226) (lf 130305886871693) (lf 8264961085922410414108) (lf 6272640670563140157472)) (node (lf 1035927981061849222) (lf 17248821471) (lf 15301509172) (lf 1035927981061849222))) (node (node (lf 11074117765) (lf 101717107957927) (lf 17248805055) (lf 8634085144969901506636)) (node (lf 10403094675) (lf 5033730115) (lf 3449251) (lf 7305766411889671651336)) (node (lf 846764701413179532) (lf 16040845519) (lf 136349911515164) (lf 7231916403891613597738)) (node (lf 58827831894059) (lf 1108016365720846534) (lf 8265060179407863906358) (lf 58827831894059))) (node (node (lf 352267) (lf 1414164371814629402) (lf 3195139) (lf 136355146186836)) (node (lf 84023517546408279781031942) (lf 125907840344261) (lf 126455381057580) (lf 6125012668180596998164)) (node (lf 123705863954589) (lf 15101272265) (lf 8265006130714777223212) (lf 7969876249829001691198)) (node (lf 1351106279510458404) (lf 15906726061) (lf 1008908577555513402) (lf 1351106279510458404))) (node (node (lf 7527046280383705464964) (lf 12684992669) (lf 3326231) (lf 1103478674856214536)) (node (lf 972865490509791368) (lf 99740291233317385788735498) (lf 16644104276) (lf 828753600967917590)) (node (lf 11476983971) (lf 794709) (lf 1035951071141036076) (lf 11476983971)) (node (lf 12819243183) (lf 2007251) (lf 126456722784320) (lf 12819243183)))) (node (node (node (lf 1597579) (lf 3691421747) (lf 1121531563521802424) (lf 1053965471529648224)) (node (lf 9731940489) (lf 7084410014100092207262) (lf 3211591) (lf 7305604282303086018568)) (node (lf 15944730714125) (lf 7449731147) (lf 8265006121918684200988) (lf 7969876233336327274528)) (node (lf 2617548809) (lf 15504023779) (lf 1053962166686400564) (lf 2617548809))) (node (node (lf 73735) (lf 105015642841239) (lf 16040845503) (lf 125358956036180)) (node (lf 14161240211) (lf 14161584323) (lf 3383707) (lf 6125012663782550487052)) (node (lf 4228112411) (lf 13758963857) (lf 1035951070067294236) (lf 882806693846089776)) (node (lf 129204227498147) (lf 1108016365720617126) (lf 1053942375477051446) (lf 129204227498147))) (node (node (lf 1400971) (lf 105015911276699) (lf 3195149) (lf 8634085152666482901082)) (node (lf 14563860629) (lf 1026932878448541828) (lf 128652189450292) (lf 7010483405318030360596)) (node (lf 12953329821) (lf 1794139) (lf 1008916279237279788) (lf 8781623061066245931070)) (node (lf 103915460059301) (lf 1067481769849749676) (lf 8265123232001670463546) (lf 103915460059301))) (node (node (lf 1302673) (lf 35738356244527) (lf 3195179) (lf 1103512760522489876)) (node (lf 1269787) (lf 129206375243971) (lf 136354475368544) (lf 7969786155846221561878)) (node (lf 1351717) (lf 696349) (lf 100061195714612) (lf 1351717)) (node (lf 16040452267) (lf 2023603) (lf 1026943873228472384) (lf 16040452267))))) (node (node (node (node (lf 1106053) (lf 4362477613) (lf 2040053) (lf 112163608494156)) (node (lf 1695883) (lf 12953575611) (lf 3424565) (lf 1103478676869480486)) (node (lf 102814874558611) (lf 8634058124478159274122) (lf 16644882571) (lf 6125039693076896153626)) (node (lf 125355869642914) (lf 15101321423) (lf 1008911876090232884) (lf 125355869642914))) (node (node (lf 872488965) (lf 12282388627) (lf 2007229) (lf 126457528090700)) (node (lf 11879587985) (lf 106115691421881) (lf 3244363) (lf 6494001586253917896712)) (node (lf 103914654638235) (lf 1827023) (lf 8265060165114212745244) (lf 6494019617145101828134)) (node (lf 3288637449) (lf 1099008066820260036) (lf 16644882484) (lf 3288637449))) (node (node (lf 1368199) (lf 12953526455) (lf 135255903944894) (lf 126458870366292)) (node (lf 10537312403) (lf 14161633475) (lf 864776899690758172) (lf 828753600296828940)) (node (lf 10671579287) (lf 123159128375440) (lf 94563637559340) (lf 7305793455477668479024)) (node (lf 8633913991695816810634) (lf 131407411962059) (lf 864793388674187322) (lf 8633913991695816810634))) (node (node (lf 81000834017453136398098442) (lf 846779546229620890) (lf 3260687) (lf 136354744500320)) (node (lf 12416360585) (lf 1035941177349128326) (lf 136352327884864) (lf 7969849205141493235732)) (node (lf 15100813457) (lf 122060489244826) (lf 981879282807242796) (lf 15100813457)) (node (lf 8707709976289488486540) (lf 16040911055) (lf 109964048367680) (lf 8707709976289488486540)))) (node (node (node (lf 1597573) (lf 106114751783085) (lf 16712130743) (lf 15302459476)) (node (lf 1433759) (lf 12953575599) (lf 3440955) (lf 6051162634893771505672)) (node (lf 120409073868947) (lf 15906480331) (lf 85767544537116) (lf 828759098794573850)) (node (lf 127005875298467) (lf 1008928926708908190) (lf 1008918473160097844) (lf 127005875298467))) (node (node (lf 11074084997) (lf 169328347856916) (lf 17249001695) (lf 1117012568046256204)) (node (lf 1543675923) (lf 9445602264933595480224) (lf 3457393) (lf 7305676339897124077576)) (node (lf 846764701413228692) (lf 16040714443) (lf 125354795237404) (lf 909828290939273254)) (node (lf 1333091880531165192) (lf 1099008066820014244) (lf 864791189650931766) (lf 1333091880531165192))) (node (node (lf 1138699) (lf 136352328261814) (lf 17249018081) (lf 128658162139220)) (node (lf 10256632915856606773254) (lf 1459212463387459588) (lf 126454307315740) (lf 6493929535256949604372)) (node (lf 1318945) (lf 48933972254741) (lf 837764094328520748) (lf 7453376415266868084784)) (node (lf 26941055131661) (lf 1062978719843958954) (lf 918836584202731578) (lf 26941055131661))) (node (node (lf 112710479093893) (lf 12685107357) (lf 3227927) (lf 136355147202666)) (node (lf 14564139169) (lf 58829979623499) (lf 136353133191244) (lf 8781559987581718446100)) (node (lf 11476967587) (lf 745557) (lf 136350985257004) (lf 11476967587)) (node (lf 4228243499) (lf 24696963120) (lf 981890277923520576) (lf 4228243499)))) (node (node (node (lf 1597575) (lf 97318457409680) (lf 1153058410315284696) (lf 126458468565082)) (node (lf 1140957193) (lf 12819325087) (lf 3408193) (lf 7010438362724686807048)) (node (lf 1286173) (lf 13758931085) (lf 837755298235498524) (lf 828759099197227040)) (node (lf 1035927981531652230) (lf 17248821465) (lf 128649974677556) (lf 1035927981531652230))) (node (node (lf 11074183301) (lf 105015777091751) (lf 16577847519) (lf 1117015866581188684)) (node (lf 14161191059) (lf 5033746499) (lf 3187075) (lf 7453340364479616499720)) (node (lf 2214846491) (lf 15101190349) (lf 8265123215508996046876) (lf 7305703380186586021930)) (node (lf 58827831861283) (lf 1108016365720846502) (lf 981884780365381686) (lf 58827831861283))) (node (node (lf 614411) (lf 1414162721943142426) (lf 3482023) (lf 16644866134)) (node (lf 12282159251) (lf 125907840311429) (lf 136350985707564) (lf 7010456383720266088468)) (node (lf 12953329823) (lf 16711950553) (lf 1116998272247398444) (lf 8781532989073698357310)) (node (lf 1351106279510409228) (lf 15906676941) (lf 125356808503354) (lf 1351106279510409228))) (node (node (lf 81605370723245044590002182) (lf 864795044787617948) (lf 3195163) (lf 134702523547656)) (node (lf 972878685320429716) (lf 120410416455883) (lf 16644137044) (lf 828759098526138390)) (node (lf 12013854883) (lf 794701) (lf 1117015864433705004) (lf 12013854883)) (node (lf 16040468655) (lf 2007219) (lf 1053947873035190336) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 2105589) (lf 16644866248)) (node (lf 11879456909) (lf 35738356162593) (lf 3227975) (lf 6125057697579801018376)) (node (lf 1946378253) (lf 6375989319) (lf 918844285615964188) (lf 8781532972581023940640)) (node (lf 319525) (lf 15772459235) (lf 125359358738484) (lf 319525))) (node (node (lf 188423) (lf 9076653869361651925158) (lf 140753999085790) (lf 126458467663956)) (node (lf 7748434236364146507923) (lf 15235326147) (lf 16644136967) (lf 7010456379322219577356)) (node (lf 4228112407) (lf 15101173905) (lf 8634085118581622439964) (lf 891813893100847152)) (node (lf 129205167038635) (lf 61030076604459) (lf 8265123229802647207990) (lf 129205167038635))) (node (node (lf 1663115) (lf 105015911211163) (lf 3260685) (lf 1117015867520712794)) (node (lf 12416376969) (lf 1630279) (lf 16644137012) (lf 6272640663966070390804)) (node (lf 15100813469) (lf 122610245066955) (lf 918828887621337132) (lf 8781623064364780814404)) (node (lf 130304007577741) (lf 1957999) (lf 1026943872825819194) (lf 130304007577741))) (node (node (lf 1433745) (lf 35738356244511) (lf 3391789) (lf 1103489670912180246)) (node (lf 50031738724379) (lf 129207314784459) (lf 15436906635) (lf 8781442895090918227990)) (node (lf 3557138469) (lf 630813) (lf 1008906378532012084) (lf 3557138469)) (node (lf 12819226791) (lf 1859795) (lf 1035951072483213376) (lf 12819226791))))) (node (node (node (node (lf 1138821) (lf 401453) (lf 2007269) (lf 981896882375311436)) (node (lf 1302663) (lf 106115691372719) (lf 3473717) (lf 134702523875376)) (node (lf 120407060603027) (lf 1679437) (lf 136355146457194) (lf 7010483408616565243930)) (node (lf 125355399856260) (lf 15101321375) (lf 112163608428596) (lf 125355399856260))) (node (node (lf 4630618117) (lf 12550824099) (lf 1941693) (lf 1053954470104957004)) (node (lf 1319057) (lf 106115691389105) (lf 3342667) (lf 828753600028393480)) (node (lf 86322065875085) (lf 1958095) (lf 1117004868243521564) (lf 828755801064947750)) (node (lf 401445) (lf 1099008066820260004) (lf 136355146186804) (lf 401445))) (node (node (lf 1630343) (lf 136902151184567) (lf 2105593) (lf 1053965465221333076)) (node (lf 10537312389) (lf 15235375299) (lf 85771235786780) (lf 6494019602851450667020)) (node (lf 12819095707) (lf 14698569923) (lf 1008900880973856812) (lf 7453367408067613327408)) (node (lf 8633913991695749628042) (lf 131407411765419) (lf 8265006138411358617658) (lf 8633913991695749628042))) (node (node (lf 95118293082253) (lf 855786745484361882) (lf 3326223) (lf 136354878718048)) (node (lf 14563844233) (lf 13490512009) (lf 16644636807) (lf 8781505944386189901844)) (node (lf 15101075617) (lf 122060489179290) (lf 1008900880974118956) (lf 15101075617)) (node (lf 8707709974640019669132) (lf 16040911023) (lf 918839882737614912) (lf 8707709974640019669132)))) (node (node (node (lf 1138823) (lf 106114751766673) (lf 2023655) (lf 15436677204)) (node (lf 1695903) (lf 12953575583) (lf 3309887) (lf 6272523563778688778248)) (node (lf 6862900449933387776138) (lf 13758980237) (lf 1008892084880834588) (lf 7231916395095520575514)) (node (lf 819750800901554310) (lf 15101321433) (lf 119852807913524) (lf 819750800901554310))) (node (node (lf 13221568645) (lf 1499191) (lf 17249001663) (lf 1026943874033778764)) (node (lf 1812127763) (lf 9445602263833815416992) (lf 3482023) (lf 828759097586614280)) (node (lf 846764701413228684) (lf 14966972615) (lf 126454306865180) (lf 828759099868315690)) (node (lf 1400875) (lf 127008828350631) (lf 8265006136212335362102) (lf 1400875))) (node (node (lf 106507) (lf 34638576050203) (lf 17249018049) (lf 16644866132)) (node (lf 10256777044238822162438) (lf 1459212463857246212) (lf 136349911965724) (lf 7010438369321756573716)) (node (lf 10805829789) (lf 48934106488855) (lf 8264979109117012951084) (lf 972885284000301124)) (node (lf 24741897609229) (lf 15906726117) (lf 8265060181606887161914) (lf 24741897609229))) (node (node (lf 112711552966797) (lf 12953559213) (lf 3277079) (lf 1103472077786349576)) (node (lf 14564139145) (lf 99739700883462732043010058) (lf 119856096297044) (lf 8781623037976501747732)) (node (lf 12013838499) (lf 745549) (lf 8265123224305089069100) (lf 12013838499)) (node (lf 11879702699) (lf 2023669) (lf 1008911876090396736) (lf 11879702699)))) (node (node (node (lf 1204363) (lf 105564995960976) (lf 1153058410315284664) (lf 136354073215066)) (node (lf 2214731789) (lf 12819292335) (lf 3440961) (lf 6493947543058389352456)) (node (lf 18143888236565) (lf 1062962225558880396) (lf 8264979100320919928860) (lf 7305703374689027883040)) (node (lf 8486322024707295297670) (lf 15101272225) (lf 16643686452) (lf 8486322024707295297670))) (node (node (lf 13221666949) (lf 135802102669479) (lf 16577847487) (lf 136354878554188)) (node (lf 10403111059) (lf 13356277955) (lf 3219847) (lf 6124985642184786214924)) (node (lf 2214846487) (lf 15101190345) (lf 1117012564825030684) (lf 7453277332776530870314)) (node (lf 90067113590792198824411146) (lf 1071983720075411622) (lf 1008906378532257846) (lf 90067113590792198824411146))) (node (node (lf 1155211) (lf 105016045559963) (lf 3383707) (lf 1026943874973302874)) (node (lf 819742003734659206) (lf 918844288368394372) (lf 102263909990452) (lf 7969687075554907602964)) (node (lf 15100813471) (lf 16711885001) (lf 918844286689706028) (lf 8781541996272953114686)) (node (lf 97318390292645) (lf 15906676909) (lf 126456320131130) (lf 97318390292645))) (node (node (lf 1187979) (lf 1564735) (lf 3277083) (lf 1103472078591655956)) (node (lf 972878684649324680) (lf 129206509478091) (lf 136354072715354) (lf 7231916392896497319958)) (node (lf 15235113123) (lf 794653) (lf 136354744074284) (lf 15235113123)) (node (lf 11745452199) (lf 2023651) (lf 136352327434304) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 2105581) (lf 981896874993287244)) (node (lf 1187981) (lf 175926223028272) (lf 3260743) (lf 6272631650169745866760)) (node (lf 18143888187405) (lf 7449731143) (lf 109961632448540) (lf 6494001601647080685604)) (node (lf 3288653833) (lf 15369789635) (lf 1053965465221333044) (lf 3288653833))) (node (node (lf 581639) (lf 9076653869361651925142) (lf 140753999085758) (lf 1053962166686400596)) (node (lf 1220629) (lf 13624729795) (lf 85771235524636) (lf 6125039685380314759180)) (node (lf 10805829787) (lf 15101141137) (lf 1117015863359963164) (lf 999900284157935664)) (node (lf 102816082649251) (lf 131407546245323) (lf 1035951071812124726) (lf 102816082649251))) (node (node (lf 1155085) (lf 855787295844221098) (lf 3162383) (lf 136354878668890)) (node (lf 10805747849) (lf 12027664488512300269574) (lf 136351656796214) (lf 7010555462912068419604)) (node (lf 106113677893777) (lf 122610245001371) (lf 8265060173910305767468) (lf 8781623065464292442182)) (node (lf 6936768500368374268044) (lf 16040943847) (lf 1035951072080560186) (lf 6936768500368374268044))) (node (node (lf 1695889) (lf 11732417495893667069982) (lf 3457325) (lf 1103478676735262756)) (node (lf 85232590831888008332066826) (lf 129207314768067) (lf 16644866183) (lf 8781505945485701529622)) (node (lf 125905692565667) (lf 123710025195727) (lf 102260219002932) (lf 125905692565667)) (node (lf 16040452263) (lf 1859763) (lf 8634085138372831739968) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 4362477613) (lf 2040055) (lf 1053954476413370444)) (node (lf 1433735) (lf 106115691372703) (lf 3359035) (lf 1103500667773452336)) (node (lf 120409073885339) (lf 42336231399437) (lf 774704903452196892) (lf 6272640667264605274138)) (node (lf 125355869642884) (lf 14967070927) (lf 13422460980) (lf 125355869642884))) (node (node (lf 4630683653) (lf 12550824083) (lf 140753864851644) (lf 136353132740684)) (node (lf 1450129) (lf 106115557171377) (lf 3318163) (lf 6494019600652427411464)) (node (lf 103914386186389) (lf 13893198023) (lf 981870486714220572) (lf 828759099599880230)) (node (lf 303113) (lf 1099004218327990436) (lf 837769591886659638) (lf 303113))) (node (node (lf 1122313) (lf 16711622839) (lf 2105569) (lf 136354475016276)) (node (lf 85771907383428) (lf 8338874188302428700867) (lf 981870490002604060) (lf 828759097855049740)) (node (lf 14966579355) (lf 14698569875) (lf 819749695819005996) (lf 7969876242132420296752)) (node (lf 1417261) (lf 1071986469458690250) (lf 918844287629230138) (lf 1417261))) (node (node (lf 112710479126669) (lf 12953559227) (lf 3195157) (lf 1117021365481586784)) (node (lf 14564139157) (lf 13490495625) (lf 16644636811) (lf 8781532965983954173972)) (node (lf 8265006124671624773776) (lf 120410617757850) (lf 125355868979244) (lf 8265006124671624773776)) (node (lf 8707709976289488437388) (lf 1076488969238724782) (lf 8265060184905422045248) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 864788446912544912) (lf 2023607) (lf 16644636756)) (node (lf 1695919) (lf 12819325111) (lf 3350935) (lf 6493884492663606050824)) (node (lf 8043618172539944263818) (lf 112713566560397) (lf 819740899725983772) (lf 7969849208440028119066)) (node (lf 1035923583015338118) (lf 123710025179297) (lf 123151745450036) (lf 1035923583015338118))) (node (node (lf 10000375941) (lf 105015777091763) (lf 17248936159) (lf 1035951073288519756)) (node (lf 10134659219) (lf 4765294659) (lf 3252619) (lf 7010555456314998652936)) (node (lf 846763051944411276) (lf 16040714439) (lf 1053928081825890332) (lf 7010555475006696325162)) (node (lf 58827831877675) (lf 131407143297191) (lf 918834385179476022) (lf 58827831877675))) (node (node (lf 221195) (lf 1414164371814629418) (lf 17248821441) (lf 16644882516)) (node (lf 10256777044239291965446) (lf 125907840311491) (lf 94567328809004) (lf 8781325800401094754324)) (node (lf 106113677910173) (lf 136904298930377) (lf 864785692092792876) (lf 1071964475802632260)) (node (lf 26941055082509) (lf 15906726093) (lf 981886979388637242) (lf 26941055082509))) (node (node (lf 7526974222789667537028) (lf 12953559197) (lf 3293463) (lf 1103473177297993736)) (node (lf 828750302433935496) (lf 99740291179273090748661770) (lf 123154631229524) (lf 8781370837496880168982)) (node (lf 15235063971) (lf 745501) (lf 1026943871886295084) (lf 15235063971)) (node (lf 11879702695) (lf 2007267) (lf 125357211156544) (lf 11879702695)))) (node (node (node (lf 1335435) (lf 105564995944592) (lf 9445854497302812229816) (lf 125359359590496)) (node (lf 3288473613) (lf 12819292319) (lf 3195205) (lf 7010456377123196321800)) (node (lf 18143888236557) (lf 5302214727) (lf 864776895999770652) (lf 7969849211738563002400)) (node (lf 3288653861) (lf 1153045214564909216) (lf 1008926169741606964) (lf 3288653861))) (node (node (lf 13221798021) (lf 105015642841255) (lf 16577716415) (lf 1008926169741606996)) (node (lf 12013756563) (lf 13624713411) (lf 3416479) (lf 7010429357724455305228)) (node (lf 2080595991) (lf 15101173961) (lf 1026943870812553244) (lf 7969849217236121141290)) (node (lf 129204361732267) (lf 1108012517094375590) (lf 126456051695670) (lf 129204361732267))) (node (node (lf 1269899) (lf 105015911276715) (lf 3178765) (lf 1035951074228043866)) (node (lf 12416376981) (lf 1026930679425286276) (lf 128651921014836) (lf 6125039689778361270292)) (node (lf 10805813393) (lf 136354476007624) (lf 981894681473007660) (lf 7969903271426765963326)) (node (lf 130304007577771) (lf 15906480301) (lf 136351924781114) (lf 130304007577771))) (node (node (lf 1187975) (lf 35738356244535) (lf 3457321) (lf 1103478675661520916)) (node (lf 972878685320429704) (lf 120410282221763) (lf 136354475335776) (lf 7305703369191469744150)) (node (lf 8338730055520019054755) (lf 696397) (lf 136354878292012) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 2023635) (lf 8265123235300205346880) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 2105533) (lf 1008918473160163404)) (node (lf 10805715081) (lf 175926223028256) (lf 3342663) (lf 6493992579054663139336)) (node (lf 88521223397525) (lf 1695947) (lf 136352864895004) (lf 828753601907441700)) (node (lf 401447) (lf 15369789603) (lf 136354475016244) (lf 401447))) (node (node (lf 1122439) (lf 9076626847213796245654) (lf 140753998954686) (lf 136354072313940)) (node (lf 46732801187861) (lf 14161600707) (lf 819740903416971292) (lf 7010483400919983849484)) (node (lf 12819112095) (lf 113263389507728) (lf 136354743943196) (lf 7231979457584931782704)) (node (lf 6862972516324592599178) (lf 131407546245291) (lf 8634085132875273601078) (lf 6862972516324592599178))) (node (node (lf 42333143932933) (lf 855787295844221082) (lf 3211535) (lf 126459139850336)) (node (lf 12416458901) (lf 1468216364241534982) (lf 102263910203450) (lf 7231916391796985692180)) (node (lf 123705863938193) (lf 120410684874907) (lf 1035940076024594476) (lf 123705863938193)) (node (lf 8707709976289488486564) (lf 16040943823) (lf 1117015865373229114) (lf 8707709976289488486564))) (node (node (lf 1302667) (lf 11732412989545260630046) (lf 3375413) (lf 134702523777060)) (node (lf 102815008792731) (lf 8043708269824413548682) (lf 16644866187) (lf 8781532967083465801750)) (node (lf 125905692565637) (lf 15101321435) (lf 1008908577555300404) (lf 125905692565637)) (node (lf 16040583343) (lf 1728691) (lf 1117015865775882304) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p12960 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x206e223843e813300cc0634029813200a2160c2c1053107be0f7818e809f013c0568137000120660c083a8902f0c2419f4815888a109a1c9c393084d204e043807704252046083821f04bd0676207819c87730e641d243b587720fd41da480b85f60f1a3c2c4070f0913be135880a848b102c12284ee901f091c20c479b84321e6a404c809101b101c22284128fa309c43e8480b820e04aa0cec04300820a3c10f8240833306740cc872090130d544014807808a010c402c399076d200e044807706851afe21186be9003103c21e47ff84d6109a3fec2c508011fee01983a88ff302440a8809d0fef09c43fac12d026202c408847f386560f0c162830081e3010401f816501e11fc6206843a8d73103c14486b88fb304fc3ec41d987361e7c0ec83c68fdf0bec18a47ed87320e8a3e3c3a5074600dc3e347e3873606dc1e4470584e20f5c03681e289df113420a44ed89f20dc427944c9802e0632263c08300ea0d0a20bc353082d13163f18705098a0de4277836f0fce13b2262c4c9098a0dac3f384c68fc70dd438283710989092612487e28fd710141ea84268fd3015402b812e8fcb09bc02a80570fc91f9e02d805706fe0d923f2c16102591f8e38287e1899a0de4279470584de015402b815902591c0e1ea86d8802b01fc00a80d48d73112421f411d80aa015c38186d1023a1ae236cc26d00aa001402c80170efa1afe3d881e48d77020403a82148d6f015402b86bb0d6e1b6408c86be8d771aec38244d5817e1352369c08100ea084a35dc6d3023a1aea35bc115022e1ada3efc1f502e2063a3eec41f08360894200817504c51f6e0b4818e88b7029c1a043bb827e02420a0c14101210bbe1dd82ee80c311d422d80608183009c06047d980b207dc04847d7879e0f223eac0b702211f4e223843a85bf0c7416f4143828602d406a4217828a096c0fb8298837f096c0df4211842e01ec1084495890612523e8c06d02611f3e1cb8351067d1f3622684268f9702c408641d983f207623e4c09d06811f1e15b82d485730fec1d283a3006e0ae416a47c585f60d823e1c10706c51f061cf80208f7f101425347bd873e0e7401047bb87ee0d820a8c15f02a202423dcc0e702551ede10d8252886f10dc12f47b5800e060213fc24d04fd1ece01981848f6310140c2406f87420f1a014c02900dd1ebe0f987ad864a0f9a3d5c3d706291ea6058813d023e04323cfc3cd0f3d043e086810f01720d82160c40f08750afe16082bf08010aee15d82d48f4f029c10a47a5879e0f2a3d1c39b07451e8615782dc815f02bc06a44ad82920104256479f87360f2a3cec21b049d1e6e114848109260a72060c34b0181078614c81ff087507760f0842503b91e5e1e784268eef0f440f142bb85760ae42004775888a1dd225bc00b0eed0bc602982f0896b04d43cb40fd809e03f216fc03d05bd0bbe02982ee85bb00f416e40d180760342066c03b0199033e01d80ce819700ec06542ed80a60bb2030c04d00c1018e026806288f712dc23d4497896a125a3b8c0ad00761dc23c3c0590f0d06fe02c81be8f0b100c3c241d980b2076217fc05b05fd01c602a8070874b10141d2418d80860632180c05b0601065602181948323010c0c8418f8086063a0c9c0430325071602c81c4838301640e0476580b21d92209c4030825035602080d480df015403743a3880a0e8a1d5c40507550e9e20283a6875310141d44049807e012220ac403082910662018418882f100c20b410d80ae04323bdc2bd0ef51e662238426895b07fc24d44a787a6109a252c48508fb12b423e42e3808a0b8a246c4a70919123e24784a48f2f02ac065479582d206123b3c0590ecd118e01f802b009101ce23180728f27029c19180908f23027409842f185660bc2250c4b509411e3e02c81ed01210c0e02d83028f1b010c0f780908f1701f404782128adf01f410a446588ca01ca228c0790116084a178c3bb05e10ad615a82d480030004039856f08a112e60b581e2893f123c24f445f88be01ca255c043095506d604584b880a301440da4489896e122225cc079042911de24284ad08ed12ae0f784aa8967082414e422b843608aa243c29d08ab115424344af843608a224dc325012111e625c848688b312d422c445d896a11e2156c1610559115e039806108ba12cc22b446180e60b7c23084af09351de602d84a9863e0242235c4af08d511d625484748ee304dc0654473896a11ca2b7c4b508bd043e02b810e88cf12d4233418780b2061a0e1c05b0ef1061e0fb81c28307060c0048186895705a40c6445388a612aa248c00b003e0602016c02d0ee1044602b8110890312dc240416d82da008222ac4550921159e2b783710acd1e26203843c8963097c13082250381120e25884828f0f05d40fc81c08ed30fbc3b441bf83ee06fa3c2c44508291e0e003801d05a91e0612f826300b205ac0fb81c083b305ac0ec81be8eff09a413143ad808a10041d682e28efb1124136842685c30114170446d893a05be254846c82db05b40b784008ef7011419382e08ef30ca41814777803a031a3bac403080e105a1c8c391084d1dce22784268ee300fc05082e700911dbe1eb83f10edb09c4213476b87e21da613784268ecf07e40e1476582e206fa3b1c3f107ae109a19ac335067a02423b0c21d04ee093a3afc20703a1) (ReplayFast.packedGroup 6 0xf3c3f746bf888a1afa20bc3d5106d0eb6205844b048e105a15fc2bf0759210e421822a90fb08341058090857700d415d46bf880e10ec0ff86be90f710341f2843c90ef111c1cb48758f5e1102438c13f03fe029424d485b85e60d82428c28d0516024241dc06510750ff602a805b062908f61fe83f50479213e1378161026120e620883b6906f0e7c0be83a482eb05d40e2482d827e04a240cc1af03a11a960bd86a49007015c02c82628aa3107c098454f8a9e0dc42a842ff820a0bfa3dac14502211ab600d87b483f707ec0c746a5861e125425746a182020d8a0ccc3f710d1065e0cb86a103321c7a111c17b095d08861108222832f065c3564223844600820d1c1fd031d065e0d181970d490536098812f029a0442356c72703321ab23fdc3550825055e0ab885081ff03fc39381a10d590bfe1a38362852709dc3cd40ff833e06a4352401384e20e6c1e881bb0792004c083882d08720982009c0130ff60e6c1e881bb0796016c1e4827100da20d438282f903ca07cc0be821500ee028c01081030259004e1e88271080a1e641e8839b03760f2c1e4832b05fe004c13880ff00ca116c0f140ff87360f440dd83c907960cac02d827107c2024414980fe8ff710141e8877c81ff03fc13047b9868a0c02331c003002600fc02282d905d1196e0f9843c8cab0c2c213464b820e0d9a2c9c36b0b2518e61bf87c28c6710241a7c44b069e104a315c62b0c4f0dac1b686268c5718fc1bb862a84bf09ac14980ff04bd12c614884b104b9187e19d8333012111ee1b8864a837b11ec249419d837a067430ec66306e219322ddc36b0b7515b60d681d0844b21d404841bd844a067432081bd044a06742b1c36b0ca90c461b5856c80d701ac09841bd880606741358445084e06f41ec425786d20dc42b14225833a18740de81c186e20da431c41bd888a100c3ff826b020e187c0de83ff03820d9c3e1826100b60c441c48291025a20240ab80908383089412b81c08c530dc42c941bd8c3e09ac0de887104c6097c00881f70526213a30fc38705e60d9230ec371033a0dcc31045f7857e0b8a0e0c78903f207022cbc355101916362cb837106d216322cbc58f06d6165a0cec19d101a1e14222863704d610ac08380eb0f7116261b883730b11162e2c783770b1510c630e8430833b17dc0ce861d86e20dcc31345f7833a10c632383770c6510b61948300874f0e641d3442b8c52187c1b983690c390d261b8865a861f080c14e422786e20dac2fb419d8c6e0f4c135819d020e0c3c218825f04c20ffc1fe822700b20d9c215806b05a61fec097430f87a60c3c418419d8c6e0f4c0ce82cf05a20b4c263880310b605d4135883710b6097421683488cb70dac32d434980360d2443b478186d218fa0dec057002e21c20cec63707a6112440c81bd033a0f4c020803f002220643ee824b04d621ec0908838837b18dc1e9826b0fba1e0402a806b07f210b40de825c90f709ac077812510730e8c1fe88708f030f4c3ee878100aa01ac43b885a837b20e404381bd10b51e0613583fb07fe0d241d481030f01206600f800b073a206242dc26b106e00840818870906f0894113802082ef0e7c0bb47dd90b60c52258c1f9087910ae083826b0c6e0bdc21584310fba20dc258487988920a0c21f42b7856e0c0243bc405044a0e7c200487582ba0aaa439c17b045121a61db83b3065e0b82424c3d3109118de20283d30ffd187e31b836d0c3d213e42780908a7705ec433452f8a760dc41ba852e8a7719141bc853a8cb30b141d1463d8cb20dc41b4863c8cb319643224825888a21a23ecc267104a11243ec487184c6097c0fb81c0907320e40e0486f87f20eda2d9c5b306d216d2294c56306d21592293c52706d20dbc29445278c6e0dd4293486d843e0992150c201054114ce1bc853290730e7c41c465986d60dc432c453386d60dc4299486b831a0eda314c36b06ee0dc431443b187da0fbc1d847d9850620aa084c10905260d8c1fb843e8a230dc428847c187560e9416987c0861f09ac1798107105e0d8c1fd83ff0f02097c1d481f7061e0704096884f00221f62432c26b020e2192427c067109d0a860a582a090d3101c21d4867843208a2417c26b105d1ff616187fc90cb0d8c431c3f1084d0a06133821f0502097a291c3f706c5148629188630a420dcc294486386ea0dec30f452386ee0dc41bc852282170d1c085836290c30c7c180485f851e103c21f482b905610fa42ec24b01dd216e18f830290b3111435f4857814201223dbc0f90f6d21561b485ec90a7100c225842690a30534048484f814a04b2426c4470fe1212e224843a82eb05d40b583a490930b443f64847814a0d0a412c283104921161cc84090761210e24a82a09083002c0c2483f87da109a41ec011010e071241dc20d03cd209622488248f9b100c3e6483982d60ea241bc087004120d6169817f075120ce0f68214904b110421f840d10391afe203843e84ff108435f41eb83d609fa3c3c3fd0f0d076621281d885e30c5c178417382e620923f1c3d10fc512d601d84b4904f11244134789888a1e223b2c1f50ec920c60838364905f041c416c36307fe098a415c3f904b920a60b4818c904f0a24400478784be09941348786904b08c40c8482382d20642410c3fd076d207e1ff823e903b0cac0fc83c507cd)) (q (ReplayFast.packedGroup 6 0x10ea08cc3190231073e206843e8257078421f402f825a00bc09541cd87461e8c1ce87dc83970e043504117879e202a030c025012a045c03080fc82830d54205841880b7016c1948140839309bc133810c8367129411441b187aa0ea20d5c5b106ee16d20cdc2fb0f49065629e837906ea191a0c4c3490f02191a0a4c1ff0775047613782aa82370514416411985620bba03fc1ed00fd04561cd83a88107029c04140d188661002049c0d108da0b72041c1f3093501fe0ea821280eb052406a406586520b0a02fc30904a1014613880650261013e187849510e5012e15782de809310143ca4035806a031a023c353082500e60aa8396804703b40064019816e0432006c0190046003400c80230d3d00660d281a703361a8a006c19f0d350006000800d09d9000604180190002165c170400d8002020c00c800d05c218cc171401587ae1db2006c7e709ea0dac2794001800200540398785098a06840d481a7101a00e4040807f0532003404180750992015402b80e701d604a402384c3098212fc14984bc808f015402b80490d6e047426f824d09a900e640681a10f0a003403f808300ea020426484c500aa016402b80e701d604a401c877f076a01442654039810201d40028017041e0604011c1a10352069c38e40158106020403f800d00ea016402b81150fc2011c3f2826f002a13840ce805f0efe13241da8502802b1f8402387e509f2020400b8015031e13fc273884906e613aa00ac001034204542828047002a140c208880509fd005601c8083010201fc006807500b6015402c805709920054124872b0d861c2439487250de2024c0118317056606cc0d8804e808f0004025800d00fe020c03a8081008d012e27187e1022a141400081a90072020403a805b00aa012c02c8057023221b4270811b041e134c0d787350e661b1439783170566024c13d827908c1046e0408075042a09c408d41198fc2045428280010352068402a8059002e1a34270811904e21aec0ee81e30fd20f543d9411b80aa01640f183d509fd0466040807500b2083c26981af0e4608cc39640478992092c10a8046822b1e3427f404980aa016402b87070d82045c08c871101be1b6a000c049000213ec28183ad022a025e1e98096822b020c03a8340812f131c16883fc80bf087c4014051823a137c08a81190d79012600084fb010201d402b8399107206240248201042608541ea824505020ee426d84e102f206ac23b84ae8093012402f8005002e06041dc805107a6133c1bb82ec80bf015402c83d503c61b64138805f00e7091c3c2405f80aa015c27184cd04121a3c08d869480931e3403a8055000a016402486a710921414275805f0d1a138403984d307aa078c138837b099901ce02d805500b208140d786c50e6a0c1c016873080bf020403a82130e060852000c4c50d7613ec000805f00e61e1c04b8081002e065403a8005009206041418597049617da039c4fb0002017c3c38073012f015402c83d50f8101ce002801703020144268405f8f9213ea028c05500b2073c028868b03921a3a028c1cb039a1a7a000c4fb0f1a016c02a804b00b2015c262869d0d5612ec26e850509c6140c132801509c21a6413b86970d521a4435986af0d2606c40d781b3012e0c5c1598137015a0144039800105d611d402f80fc84cb1e34040805900ae098413284250ff51aae27d8081002e101c355839910d51aae3c4878d010602041f3469980b2015c35586b10d311fee41483b88d3b1a7428187c980ea003403f8083010213241cc840d076d1f0613481e28f0f020403f84c505310ed61fc882084cb0ed402c805704ca1e1c43746a7881601d4002804906aa203a34ec80d01da1e12346c05900ae0a3c43644fb89f613fc4068445081a020c03a87fb06a60d0a0e7c68d0d3a073c35346b1849a1ac23cfc3d30f811e3e1e983a28a2b07940f3883d0f1d144e3cf851506e2144a3cfc37506f21742193c01d068a0d9c19383608a2f17b41ba85168a7b14c41b8853c8a570dd41b8852a844b09c4112478d80b2016c3cf47278f1a0eca38fc0ab0199089643e822488cb0c3404e84648ca705841cb43c9880a100c329435b843606bc129430387420f741e442c385860d6c18146d782d21eca059c0b101660d8a368c3e7066210fa0fcc1f903891ad63b08277090d17de2fb81a503361c9a2fbc721033e1c7a2b0c44910a210fa052c0a5072d137e2b086b489ab135426f45618da2045c36b455f82f61682264c4c9012112a603d833e891f09bc096425b828a096c0874465863e0cfa22fc079011a0cfa128c31f056d087610e8250864f051c086418d805606140c083d5074505c60b881f503190af619382bd05c511761e6883688b30bec1b3437d86fe0d8a1a7c37d063e0d82176c56105da15541a784090abd10b60c5818085db15741b8855a858b0fec1b18367058a10b207fc3cf0f9903ee18687c8808f011c07f4063827a015c05284a880a704f4086405185660c5c01e8053026e119422f848f08ba1164176805101f6018a0c8c17305c617dc00f823503210b7618b82b305b920de1cd83c88f8720dc249443787f20fdc08387c304d610da41bc489106d1f661fb87d906c120de10d82508f570dc427844f786e207ae40484f6827304e40f5453380da1eaa293c5330a4d20d61eb88348fdf) (q (ReplayFast.packedGroup 6 0x180a051c36d06ee1822044c3770a35021e15c8360810b0bec0cd825b06c902061bf83fb07ea0d841e1804480ff20c443283c1105d01de001837f0fce0eac022c37f0fa5010e3ec887880830f743f8403f86fe21da01ec3d1084d00460518832800702ac001400f889e09bc156400389ca000c3d581ea80070204021803f0006004402083510176003c15282a300fe10141c883d503020032007c35101760dfc0408165008202240428077010e204c1538045007a0fb41c881db0fee003a043c3510102113c0b2811d001d0116040833706a202ec0208813054e01141e88391080a198a022c351017610cc040844f010e011402186d1100a01fe1a883370cc501de040844f02ca0cdc13382ab102601dc11a83f30f320f5433140778102113c060843d010e01dc0dd807f03ae1b441dc86628183020413383f907da0dec0eb879881770204140800f8102003c00180c701e1024e13588108103020404982470a02024c20888070102024c12384fc8127024c27280ab880e111402388088127024c2cb84f0815309c403683d703cd024e040824b101218cc19b837709d10206054808080830d44020803f012502a605480ab008200fc07b82eb02b613da049c09301ed02ae1a884f68103020427840a981021392049c15b05d502063ba8353101101961cf81690749012e16b82d500570f4c1dc402990960a62013c02b10ae009c0718064804f034c064802d02d2104c41181fb004e03b411e40278096034c0b4802b005a104c0f7882303f6068c0c78081028220042238029012604ec3ef841d0302107c0f1818503d208b405480270dce1ba407d80cd062e1baa013c13b0156032c234846f092e119c246827d004e1d2414d874f01d21c6a013c34b004e03041c582cc8153063c047807b03461d743ad86ed06820abc0558027060a063406540938eb21b943a0875306961d641728755069a08242f4402987d200a2032c1690826208c0fd80d3019200b411e402981a605a4209882303f60324016823d0052104c411816903f6068c20784430fbe00ac0c7818508ba02040f780d30192012401f80e902e6019404982e50e29024e0148169082607bc3ef882303f6068c400818f00f600b4223808f015211ac049406580ca10041ce87bd038602ea054c1690826208c11681ef01a612d402586e08127128c17283410e661d0c3a583050231012e2098823005605a40c7808f03f6034c064802d0092064411e402982d2104c0f787df104607ec0d18801083a00ac0c7807b01a6103c0c0841f03c600b4223844302820614047808b010208b401f82db007a106404980290ee2012c09d80cb015202ac3de80210daa0d74163404b8dc61c3c25a87170242059a014c02d01a605a420981ef0fbe063c0fd8823045a00ac0d1840f0886200420e8181083e078c045808f007a024c1ac846908e6128424b804b0ea21b8c39b82af0156009c17882c90eae0c141ae80290e1e044c09b80fc809711c424f846f091a00b40698169082607bc3ef818f03f6208c11681a3081e110c045808f007a024c0f4813b04fa012c3a3829b0e9a03a438c4093863a0d341f48093055e1e8424c849d092e05bc23680cf02761b72049c73f0dbe1cc409d80ab0e3e024c2378745091a0d7409c870c819b0d3401f87a1093a05bc06680a905d908d6134825c831b11a424b82c8828305a420981a3104e208a069c02d02d205041dd8169005600fc411818f01a6061404087bd0319050601681690826208c0fd814101c608f20a0c413104605040b481fb03de00b411e80e90486180411a86cb0d9a0a6c3644235805a104c0b481ef104600ac0fd823d048603b40c683fb034603a423a8173031e08d4047804907d21be437a834b004e0afc37b83b5055e126424b82ca88eb1c0437f86ef0dfa1bec367829b069617c211ec23d03190e2e1828113005100f601e838a88db0d2c01382ca88c7111c43d4461880210661a383450041104e0168169077700ac0c2839903190ed637d86f700961bd201ec447087900ee01d803d0ded0d0e3d3808f06850eae223881b10e20e5a1d1c099006a0ea2160c0310309096603c807b06fe0b042204019828a096400c437b8506099c12e435586f60ddc28e4343814e0d0a1a4c44905060472194c06d07ae1f72193c36b0a690c66138851f04e206541388319066e149218cc27106ee14c2184c40f06fe206a183c29510f50a7e07c829e80df0f74037409f813e118a14fc7c3053d0bbe09f812a85db0bb41d142eb8006003c01f82ea85db1ef40bf83aa85d7031c07a42df8f0600d210ec27704390b761b8850c858b145c1bc83710a310b0e21283a9022a0b12132c7f306c107661cd8425074a1f1c0ec422984520992159c2f7064d0ac6137883a83330fec0cc4281889e194a0a0c247028103ee18f80fa83ab111c0ea4199868a0662084c389021105b6019816c84f70c7c40b41c386ba070a13cc3f7103d09960ce83d70ffd09462048845100a0ee40fe8828849b0934314859c849b09341bf85930b310936223824d06a61692126c24d072e029426b84d904a220942d24251864a0522126c8590b4909261e982f7059e0c52122c24501220e242b04245870e0f7c425423383ce077413481f884530f3c3ff420f86ea141a08ac3cd022907860cd83fb08b10756206838307c6) (ReplayFast.packedGroup 6 0x502204c55f0ae90fee13784050892129a1efc40908290b861cc840910d220a404781fd05c22112111c203044508161028222809710441cc80330f1e0b4c434842d0095088e0bd8819094a088a0f2c1d5054e0794048417f82fe05f401043d18af60dc42bc43cb90c2017c32c43c786fe06ea1e1c7bb00ed0f0603d807905310e3e1c7805306c506f610181bc8777023c2b743b38ffa21820ebc01d00da09240eb42c3858620921d5c417004205fc09b41a38806111400a418b8316068a1d4c39b022d0e8616782d302750e7e32883710ccd083e2f883710bf502b6107856506f21422030c0ad00c10e2e1b5865c85f30be429943878b3e0dc42ca43818bea0dc42ff429b866e18aa107c371041d089e113829a86d317cc1b885fc86470a9c207832286930fcc00a41b9837202aa14dc8550bd50a0e1e7826b0506218c14d4283820e0ea212fc38710b5016e02d83a082330f5c36c826f089220fc07483f303021da43b7806d0fa2123c058825f02320aaa12fc7b5022e10e43e24181889209bc141825f096221e40c0843c828f1c1406480a8823320fc21f843d028e07cc08c406b818a01aa14dc2fb0c950a0617d810106c906ee3f28161089e09bc19d80cd06660b1a088c111041606ea09cc01f108104460b087e50502047401f83490271001e14d8007022103260b580c8836f0f741c04069889209b41eb82fb0f2e1fbc36c83ed07de01a41e581b7031d0a1e20e839e84b31fa414341bb8fca06ea099c44704b10186099806086cf0da4430433187ce1b4419583310f750d3e369845101050cd6291884a859b1f941a7838a83a708140e941eb888e1eb421d4007800e07aa14dc16104de0a6a0f5c161059a07aa068c335076502de17d8117033606e401081a306ce1f1405b80d0871b1e341da4323871a050414a881a861f0c94191844083a308241d541bd83a206f418743b587c20f7c04843b38aca0dcc2ad43ab840a154a1d4c2fb08b20d941fd842f022d078601f81e100ed0e96146810c85871afc1f34173884a0b0c1d4805702e50e86195843a873f0fd421483c6873b0e2435042ed865603c210ec2e9017507861fb87a906f903f610e81e10ec102161bf808101fa02141764381881a0e021cbc3710bb50e4e2e283710b850e461bb85d0854b0a9432b836b0c8507860d680f903c10e2e0e5809087030e843eb876507650dee1c9838d06160d821b6c65106da175a193c3270c7e0dbc298432f865e212a163c157058d0dd61c9814107b10db60d7856a864f0de4193428f854e103c147837f008a03c4195830101f60da600e810c851f0a3c1844355881e01121a0c54706e21522175c2eb06ee0dc431842d785ae17941b985ec85af0dc41bb85e683df111c0f741c185ae07042b1433586e20ddc2ae431d8a860dc42a2431786e6172a188c57d06e215fa178c37f10990bbe2d683710b550046054801101550bb61fb881a85d718941b9864483f30a0c0fc4137806604da00cc3f900310a9e22382a680670e7401940478896011a0e6c3d30399008e01185f680330ffc00c837c85bb173c1b485d085b716cc1b885ba85af070432042d585de206a166c161109e02c424742cb881a01da164c2c906e20de429c42c98c860dd429642c790ea0aaa15fc323064a00a2150c5f906e217ba126c24d054218b2157c5890b1506ae15781aa857316fc1b885b8855f0dcc1b885ae85470a8c2da83750a1d091629582450c8109961fa8264855b15541b6855680330dfc00c881a83df07bc080837f02550a8e1bc851084cb0fec1bf82650089095e13887ea8263095c188852880670b3c3c74031806200cc098428782a204c2120c2870a160dd42c741fb881e07ec21e81fd048103ce151862f06ee190a04fc0f5013e03ca153c40f052e0e1421f42a586d20dc431d42a386e20dcc3114007800e01c2150c3770c810a6e0178071091d077e0ef82c103c50a261b583710bb10a1e1bc82dc84fb031409d403983ca00e20a4c163029109761cb838101fd00e62238351007203fa0c0c3310301096e1f283e3012109361b983710c41091e1438090848b14ac1bc8536811302241aa8602847b18641b98606845b01b409642258b920dcc2e3411d889e058408e4039870a00e2110c1af049907ee368843c83f30a243c3815683ef10f40f982aa83df1ed40888385103507ae088848e82730e0c1c2828b0271079614a846280df0bec03741db8fa20a8405441878ece061c22141d784e201b40a640ab84e202aa08dc5510256046c21f41c382421e4404841bb85020e1408c404386fe010a001c00308c1068e001841882db000c0b64191800621c20c7c0030489016e001805a831b000c3bc40838006020a0a4c00302910606001822482e7000c3de416f800615820b3c00310f9055e001885080c7000c03141518006055a0a0c0030c3d04ee00182208273000c3fc413780061e7a090c00302a1046600187928123000c04840ff80060cd2010c003004103f61bf87c481f70dfc1be87b906c902261bc808881971eec02240bb8c16032c30d80bb01ef101c1a9807681e3043c1b240e987ae1df2069c29d035a080438240cf87ee0d3a066c003081a07542b040cb86e2185a064c1c503f207dc21e40c184de03fa05dc60b06d61842037c3cf00dd02ae1eb806d03c9028e051860506d6)))) (q (q (ReplayFast.packedGroup 6 0x4041ae8515012200c40c2816b0e0a07cc0f88443081a19a2032c3fd00ca0fdc0018069809e0482032c06500d220fc091837d000501a6223800280cb0e741fe8091009e000a02ec12b052a10fa027c37f008a07fc40d404b82b2112402783fd009601743b5825f04de1f341fd8065055607e419c861a80cb0ff41378449107e029c224821302ae196a027c3cf078e013a02ec449015602a41eb853305621dbc0f6839d0319012e1fd826f0892060c03683d70a6601a43b78349107e0bcc1ce818102ce03240f1402d80f607cc393402b86a2000e025802b038e01740ce802d062200ac001821910e600ac027804b038e01740ce802d0726081c03284850902114c249829d04ea02c43c4402d80ba01bc04980b9005901be016802b000609dc352402d805a000c02e802b040e088435a405d80e201740378003005602b404b80b6815b01c402e806f01690176001804f0056089c056805d04ee1a942c640ad80e2012c0c48403088a08a204bc20704ee121c07e400380060f44001804b00e200ac0e382db015a025c0618223057201bc06040c38006013c17740c1800616dc1b885bc816f013c1074093809e0da2001c00300e600ba001c0c100e200ac0e3804b000606242018445045206dc02e80b90c79000e060800100e2013c015806f0126000c1c080b701a1024e04980c180e60e1a05cc205005502de111839e816b012c038802b038e0a9405680b4812701c4027802b038e012c15081c1018202b403780b7044602e2016c04f005901c6218802b00e205ec15740718056013c16b81c70096024c0ce82eb00e2088c1574093855e00ac02782d70856012c06181ab012601c435282750f120f74079409384d6087c083809304c609d40d681bc818700ac02782d7040610ac025853b05261e6c242807104ea11f413581070ada0982060c65f06e21922027c04f070e013c157804b04de1f341e9804f0b220dc42cd404f809e012c137802b038e030420280c301a211343e684a7079a067403840d18056071c0258431015a0192061c04b01821014137802b07f6112421383cd040a0baa060c61d0096093406080b9009e00ac0e380ad040a02da05cc47b0cc102d62ea83710bb9025e2d383710b51013e027804b04de1f340c4404f88560f4c0e0402b812e013c025802b016a02e41eb811901d21b640ae814f07de0ed408b40b5816a062205cc097009e0f5c015804b01d2112436c83f107e60fb412f839d0302059c0a340b7872e174a027c04f016b02d404b802b089a100c025826f094e159a05ac04b0346025e01580d1009609bc218844d012d015e09781ad0f6d00ae0158057009610c4008861c813708ac23f8479043609c405580a9035a0804129884301f2052c11640658bae0dc42ef40578056013e2b583710ae500ae04d804b00ca0344056804f0a9e02d41a082770966015c2498481063a219c2b38179005502d604d854f00ca0c7405a81790ace03441e983b900ad02d6205820900960344056804f095e12142408453092611142598275087a02c61ed83ea815b0a0c0ce409b8096068c0258271088a025e3f5824c80e301c41c885cc80e30dc418b4065809610ac0d1813080bb0a2416e40578ae20dc42b4404f8a960dc42a6404b848209142938521080a0f4c02b842700960b141368267015a144c10282c90a5e0f741d4404b880a149c29083d300960a8c02b8427043208240ca840700ca144c13480ad03a6013c02e82c904ea09241dc887b07322124414886880cb14841e9804b05460a4c0bc83b90591015e2228194809706541228403009614841e9881480070f4c20584030fda21241cc82d30742100400180650331012e1648195083e1094293804b015a09a429082b30822108c122884907320f7c1dc883510d208c40be80970005012e12281c70a422124025402d8b020dc42c1401386320de4307401180221f44138822d0162015c09b80110fa209c411680b100ae00cc0bf40118022004c061802d073620d43c6817f03720082016c2cf05f1004e008801303ae09c4036812f027a00443c6839b106a10143cb8013016e05343ea80b9080210a414387e305ea0542008c1a30066056c0368271016a026c06e812f012e01c40368011005a05fc08281cc816b056c04b807100da09c41ea80df025e00440bf810502060ca416888470686023c0ba8704813700cc0ad809700da09c41d580c3025e041405a832901ea0b441ab4071880a03a2017c09b02c20d6c223802f00e21782017c02f0c02168c0cd81af0b8209dc069809a835f026c0d782750336168c017860101a70d6c12780bd045611fc24084790926034c3ce424f80da09c43e8812f02960a7a0cdc66906b600bc3008577040e066c13a82770b8206be327837106d61994184865c8337168c0178601053a124c244879d035a06bc335864f0736066c1c5402f8c9e00bc33483d5080a09b43b9824e83a714ec0bd848508fa074a017c09b02c215dc1ad802f0cd10d6e32783770c6905860b08664849f0dc4332416186e2193a04dc54106f2193a017c5a3089e09bc20287970cd618dc2f0821b005e122c2418872805f086c0d7835b049e03e413a802e80e318dc334402f823a0584137812d013600bc227841500e21efc3344415889e095c334441386fe111c1f883ed06c6011421f814503fe) (ReplayFast.packedGroup 6 0xd941b08145042e0fc4048812b010602740838255013207741ba400980160b2c1a887e7000e0dfc2238041001e02cc07b82f107ca0754206846500be006c1f883ff07660cec0a081090caa0c2c0088099018e09cc00482150465006e00582f107ca0dfc2238041039e103400387e706fa051409581410c7200e2007c0f700160bc41f2837f088e01040e782cb081a001c3f382a710be07940a0809d01fe099414780e701b2031400683610ef6218400f81c5076e218400f8237000209fc1d9400d831609e2005c00d00160d4c01f400d801a002c014803f06fe0d44007808b08be0f9c1408060801f002c01f801b0052001c1bf804d001e0fdc207836106fa050c022400f8fce002c00d8029000e0dfc223843f009e0244050800f0532042c06a885c801f002c3f38029009e024404e802306fe111c026804300320034041803f06a2217c078881d05fa0ef4007877703ba108c200834702fe02ea007c37f088e217c0038273001e109a026c0290099010e0148043009b0fd4040802280870dfc00d800b05fe00fc014800700860c2440d80d507ee0d84022c3510496111c07780a10f9e09ec3c780ba808700343f3801b001613bc01f83510052001c21a81ff004602440a081c300a20764000403d81422172014c37f063e0c94065401b801600fc1a9801b001600a4042837f016600fc1a882df0132045430d40298036002c01f837f088e00f4199802307ee0fb41be837b005211040a282550f9500a6005803d06fe0ccc161803f0fce0c8c00d80e50166001c3d7806103fa0264014403d803600f40228325004500f61bf83f706c200e625b88608047013c1f380448037002c01f800706fe111c00d83f707da101c21b836106fa0c7c093837b107e008c1a8803902660cfa01cc37f07ee0d8418f8447086a12a41984023800e111c1e6803d0001006e1bf87e7009e011400d836106fa072c09380ff03d60ef43cc8853003b101430d401b808a013c1bf8447087e001c3f383f10036049c0a28125020e109c041812b03d60f341df8777075a000200dc3ff088e0fc40058045009e0dfc21f803f000e0d940f5807f05f60ef43cc827100360cf41e082bb075a039c06c823f0fb60454000401b86fe0d94022800b009e0c940f582fb088e1f3a005c7e706fe111c005801b02be047c1be836507ee013c02d806880370dfc00580b3000e111c00d801d05aa07841fb838e803b002c1bf80b301ba1f9c2238109003a0fdc1fa836106fa0af401180a500c60a44220881d076a20ac02f842507460872011c0e10015007600580e100ed002e005801b86120d541bf844710be0a9c3f3815b05da0522007c4050001002e005837f001e2164334400f8fce0644006c37f104a00ba005c37f00160e541e1400b800e0dfc223800b008a11041fb83f506fa085c22e815b027e018c02f82910f1e0132005c32b00160f9c0b181550719002e40e832b000e0dfc22386bf009e0f840ff83f707f20fd41be81430016095c11a8053003a0c04125839500be0cdc04f81b080170cac02783f706fa0dfc1f083f503fe2074223800d06020adc00e800b1056056c029400b801600742488172801b017c3c7400782ca001c02e837f0d72010c223800f00460bc419a8441051a07e4145810d0676029c050801b009a06fc22e800c8047003c003804306fe111c0118079067600e4020804d01f500e6011833d06fe0cec132800f008601e4078807b000e0f9c1de87c706fe008c03d80a10072017435c800d8326060c0064023807200fc003805d06fe1f9c22381f902de0aac1fb837d00ca022c0fe81c90d5a008a032c37f000e1f9c066800f088e1f3c030c08507cd00e602e834e801f0dfc223800f023a206c22081f3014e00e2007c26f007e001c3f3828d03f20a2c0e180a7001d001e02e837f0d72010c223808f00fa023418f8333061e0c9400380f080bb0dfc021844700ba01840328361063e0dfc223804300ba018403283610fce01b4136806b007a0fb40278045031e0f14106809d0eed018602e826d06fe1ae402187e702220404030828b00de070c0b3800f81ce003a037c0cf057d01b620980e880d70dfc223804300ba01941b0826d06020074086805300f20334163406587ee0d1c1d2843e80bb09b41bf844706fa0d9419a83f1068a1d8c195805d06010186223811d061e059a02ec26d0079015e196832e809b0d9c087404b8796021a01dc4090cfd00a61258196800f00a4003803987ee0b32012c27100da015c055402187aa1fb41dc8251006e0ad2000c21103a2060c20486690c361c841258003000200e2008c01100ca0ff40258359060a0c5417b802107120d74048812d0252107c012840f0075009610881d1004900ee1838295087a07f401d80d7018a04ec0fd403b84fa08ea012c24b015e0092010c04b0022084403283fd06b20c140108363025a0fdc20f843f087607fc2568091052e092c0e880258e721b1c38986f300c21c2a010c2ff062a0bdc008806507fa012c0898305020e04041af809103d2009402e81870836107c2a8816d0422074401d8295088607f412d806b004204ec0bb86688077092c390813708110096108840d081e0b8c12580d503a21ce436386f30e261cf439d803b009a025401281350636115a008c06507fa09c4008806d0a66068c11687ef020e)) (q (ReplayFast.packedGroup 5 0x100c3348009000a005c010802b0ce20684341402b8012005c01081a9033e19ba010c005080a0ebc36b867907d219da00bc02b05d1003e01b8005080a108c210818302721ec416c8313001d0046339800503521a12002c0090022001402c801700aa09fc369401180420042012c3b70cd1004601c8405080619a41d883e30072100c202866907da0fbc1db8035005a106c0b38011095605c40128157087e0e2400c836f007602ac22d40118846106c1218033041a059c0088153055100e601c841b0806029c016820b007a0244001815306a2097414d403d87da015a01dc405080614fa016c40507de0fb420184510f16084c01686688073008401ac3bb036a0fb420d809103e2196a019c4050806060c01d40098012183401e8002801300e401a8033001202ea01ec00706d6184a00fc0bd003d00e60398032806b02ec1e980350072109405d83d3083a1fac1e68089007a001c051403d847a06741028224807302ec1e98425083a1fac2aa82ad06e6001c2ac40358b0a0ddc2c340338c1e000c1b580070c2900a6203840d005d00960b3820d070a05ba011c5e30b2e17d2010c33d0005007e012845503b5006600980190c29006e0d9875e80330a6c0014013880e011c0014011850a091a007c4b903cd00360b482c0801300241dc400b800e000a000c3d707a60002004c2e10066008424840078012002c17883e506fe111c0e787e7000e0df40a28140800f0fc4004800d01ee002c17883e506fe111c0e782cb000e1f9c1a88141021205141b28655002609ca004c00d001203dc1bf84470016073c16582f107ca01040ea840d000e1f9c07d828f028a0244095810b00ea0e5401e400d8012002c17883e506fe111c0e781d5081a001c3f382ff00d213bc00683ff06fa072c0f78091045e08e405080ee801b0024005840d0fce075403484ef0596001c1bf800d001e0c8c186811a801f0034005800905e20f941bf84470082073c0ea840d0fce03ec1d981450846070a006c009001610343f381d500d20dfc07b82f107ca111c0e7800706ca051404880510002002c1bf82f107ca1f9c22381cf06ca051407f8041001207540a081c3084a012a004c00b06fe111c0e782cb081a001c3f380b30012003c1b28361028a0044418812b01ce0364062800c802300d404c83a6801f002c0048399080a0dfc059844700821034007801907460c2c1d9400f86fe111c00580410596017c1a884650012101407b81d5081a003c1d983d306760042007c00b05960024223837f06a21dec1cc81cf081a0ffc00d8237076d0026007837f0166002c17883e5088e01040e782cb03aa103400387e70012) (q (ReplayFast.packedGroup 4 0x1c00080150016000c22484c502b200140dd80190021000600380150016000400685d680030004004800d0b290026004821b0016000c00684470046003c2b5801b035a0db4181802e801305e4006802300120072005c00b002d0046223800f07f6001413787e50022007a00ac0030c4e0052005c41d0015005e1358016803f113c014838302ae07dc0484019811a01e41c28018803b16540bd856a8033055c014881a800f000c0038326801718dc0054011800e00443fa806707b1005e0088002800b09bc002400b801600641b5864c801b000c003800c802b001c00c4005800a1e5a008c0050f31003e0028014801b0dac00c4009803e026a002c00d000a002401382e5002d0016007800d01da00140088687034a1a02008c02100220024007800d05ce036c1e4801d0d120d3433d402180120b94006401d880a100c1a5864c802f0fbc1f68403076e00ba008c00f001a00140718675034a19da007c00d080a0fbc1f68403001e0b94012800d000a1a1401381a50cfd003e201801c801b003c00680050352069c33e400f800a19c400681a50cd900360078021002e02f40048011000a10142118403084205a40248183001a16840ef81f50c9a02fc01d803104b203ac19082e88043001401081a1033e19c2010c0050d0606a43374017880a) (ReplayFast.packedGroup 0 0x26)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12960 : (runProg 6 (evenMask 217) (s12960,get4 s12960 0) p12960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h84 h90 h104 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12960 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1182,(R (R u121 Z2964 121) u125 125),(R (R Z5645 u51 51) u60 60)⟩,⟨(R u71 Z325 71),Z1580,Z3564,Z6386⟩,⟨Z629,Z1920,(R (R Z4702 u51 51) u60 60),Z7289⟩,⟨(R (R Z911 u84 84) u90 90),Z2431,(R (R Z5342 u90 90) u106 106),(R (R Z911 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z34 65),(R u121 Z1276 121),(R u126 Z3204 126),(R (R Z5711 u50 50) u106 106)⟩,⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3663,(R Z6796 u28 28)⟩,⟨Z680,(R u104 (R u71 Z2010 71) 104),(R Z5002 u106 106),(R Z7512 u28 28)⟩,⟨(R u52 (R u20 Z980 20) 52),(R u121 Z2544 121),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u52 (R u20 Z980 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1393,(R u127 (R Z3261 u125 125) 127),(R (R Z5768 u50 50) u106 106)⟩,⟨(R Z462 u12 12),(R u65 Z1701 65),Z4068,Z6959⟩,⟨(R u71 Z740 71),(R (R u104 Z2080 104) u120 120),(R (R Z5049 u51 51) u60 60),Z7704⟩,⟨Z1072,Z2755,(R (R Z5501 u51 51) u60 60),Z1072⟩⟩,⟨⟨Z269,(R Z1497 u125 125),Z3385,(R Z5839 u50 50)⟩,⟨(R u76 Z585 76),(R Z1813 u107 107),(R Z4416 u60 60),Z7121⟩,⟨Z800,(R (R Z2342 u110 110) u125 125),(R Z5266 u60 60),Z800⟩,⟨Z1125,(R u127 Z2866 127),(R (R Z5579 u51 51) u60 60),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 (R u20 Z1200 20) 56),(R u121 Z3046 121),(R (R Z5664 u36 36) u106 106)⟩,⟨(R u71 Z329 71),(R u127 Z1586 127),Z3591,Z6602⟩,⟨Z641,(R u104 Z1951 104),Z4930,(R Z7322 u28 28)⟩,⟨Z917,(R u127 Z2443 127),(R (R Z5363 u90 90) u106 106),Z917⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 Z3242 127),Z5725⟩,⟨Z387,Z1655,Z3823,Z6820⟩,⟨(R Z700 u110 110),(R u71 Z2018 71),(R Z5014 u106 106),(R Z7590 u28 28)⟩,⟨(R u52 (R u20 Z989 20) 52),Z2611,Z5424,(R u52 (R u20 Z989 20) 52)⟩⟩,⟨⟨(R Z190 u84 84),(R u76 Z1439 76),(R u127 (R u126 Z3294 126) 127),(R (R (R Z5774 u50 50) u51 51) u106 106)⟩,⟨Z493,(R (R Z1735 u36 36) u50 50),Z4096,Z7038⟩,⟨(R u71 Z748 71),(R (R Z2131 u106 106) u107 107),Z5215,Z7711⟩,⟨Z1077,(R Z2767 u125 125),(R Z5525 u36 36),Z1077⟩⟩,⟨⟨Z289,(R u126 Z1535 126),Z3424,(R (R (R Z5855 u50 50) u51 51) u60 60)⟩,⟨(R u76 Z589 76),(R Z1868 u116 116),(R Z4534 u51 51),Z7157⟩,⟨(R u65 Z840 65),(R u62 (R u46 Z2351 46) 62),(R (R Z5272 u51 51) u106 106),(R u65 Z840 65)⟩,⟨Z1129,(R u56 (R u52 Z2885 52) 56),(R (R Z5608 u106 106) u107 107),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1230 u84 84) u120 120),(R u121 Z3059 121),(R (R Z5681 u36 36) u50 50)⟩,⟨(R u71 Z333 71),(R u127 Z1594 127),Z3614,Z6722⟩,⟨Z651,Z1960,Z4959,Z7411⟩,⟨(R Z967 u84 84),(R u104 Z2488 104),(R (R (R Z5376 u50 50) u90 90) u106 106),(R Z967 u84 84)⟩⟩,⟨⟨(R u65 Z67 65),Z1369,(R u127 Z3247 127),Z5734⟩,⟨(R u65 Z418 65),(R u1 Z1666 1),Z3861,Z6849⟩,⟨(R Z704 u110 110),(R u71 Z2023 71),(R (R Z5019 u60 60) u106 106),Z7635⟩,⟨Z1038,(R Z2660 u116 116),Z5457,Z1038⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1470 u30 30) u61 61),Z3319,(R (R Z5784 u60 60) u106 106)⟩,⟨Z519,Z1750,(R Z4236 u51 51),Z7055⟩,⟨Z788,(R u76 Z2286 76),Z5240,Z7772⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 Z2807 126),(R Z5544 u106 106),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨Z296,(R u126 Z1546 126),Z3430,Z5986⟩,⟨(R u76 Z594 76),Z1897,(R (R Z4582 u60 60) u106 106),(R Z7217 u28 28)⟩,⟨(R u65 Z849 65),(R u62 (R u46 Z2360 46) 62),(R Z5293 u51 51),(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),(R u121 Z2952 121),(R (R Z5612 u51 51) u106 106),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z1239 57),(R Z3121 u116 116),(R Z5689 u36 36)⟩,⟨(R u71 Z361 71),Z1600,Z3644,Z6772⟩,⟨Z657,(R u7 Z1993 7),Z4984,Z7464⟩,⟨(R u20 Z973 20),(R u121 Z2535 121),(R Z5393 u90 90),(R u20 Z973 20)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1379,(R u127 Z3257 127),(R (R Z5762 u50 50) u106 106)⟩,⟨(R u65 Z431 65),(R u65 Z1694 65),Z3881,Z6919⟩,⟨(R u7 Z719 7),(R u104 Z2069 104),(R Z5037 u51 51),(R Z7689 u28 28)⟩,⟨Z1056,(R Z2664 u116 116),(R Z5469 u106 106),Z1056⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1485,Z3373,Z5819⟩,⟨(R u76 Z576 76),(R Z1763 u106 106),(R Z4300 u90 90),Z7073⟩,⟨(R u76 Z796 76),Z2295,(R Z5251 u36 36),Z7793⟩,⟨Z1107,(R Z2821 u120 120),Z5559,Z1107⟩⟩,⟨⟨(R u71 Z320 71),Z1555,Z3519,Z6166⟩,⟨Z599,Z1903,(R Z4668 u60 60),Z7244⟩,⟨Z864,(R u62 (R u46 Z2367 46) 62),(R (R Z5317 u90 90) u106 106),Z864⟩,⟨(R u71 Z1171 71),(R u121 Z2957 121),(R Z5632 u50 50),(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u20 Z1193 20),(R u126 (R u121 Z2992 121) 126),(R (R Z5653 u36 36) u106 106)⟩,⟨(R u71 Z326 71),(R u127 Z1583 127),Z3566,Z6406⟩,⟨Z631,Z1923,(R (R Z4704 u51 51) u60 60),Z7294⟩,⟨(R (R Z912 u84 84) u90 90),(R u127 Z2435 127),(R Z5345 u90 90),(R (R Z912 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z36 1),(R u121 Z1277 121),(R u126 Z3206 126),(R (R Z5712 u51 51) u106 106)⟩,⟨(R u71 Z368 71),Z1633,Z3665,Z6807⟩,⟨Z681,(R u104 (R u71 Z2012 71) 104),Z5005,Z7567⟩,⟨(R u20 Z982 20),(R Z2607 u116 116),(R (R (R Z5410 u51 51) u60 60) u90 90),(R u20 Z982 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u76 Z1426 76),(R u127 (R Z3263 u125 125) 127),(R (R Z5769 u51 51) u106 106)⟩,⟨(R u76 Z467 76),(R u65 Z1703 65),Z4072,(R Z6961 u28 28)⟩,⟨(R u71 Z742 71),(R (R u104 Z2081 104) u120 120),(R (R Z5198 u90 90) u106 106),Z7705⟩,⟨Z1073,Z2757,(R Z5511 u106 106),Z1073⟩⟩,⟨⟨Z271,(R Z1498 u125 125),Z3386,(R (R Z5841 u50 50) u60 60)⟩,⟨(R u76 Z586 76),(R Z1817 u107 107),(R Z4464 u60 60),Z7141⟩,⟨(R u76 Z802 76),(R (R Z2344 u110 110) u125 125),(R Z5269 u106 106),(R u76 Z802 76)⟩,⟨Z1126,(R u127 Z2868 127),(R (R Z5588 u36 36) u106 106),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1210,(R u121 Z3048 121),(R (R (R Z5666 u36 36) u50 50) u106 106)⟩,⟨(R u71 Z330 71),(R u127 Z1588 127),Z3593,Z6717⟩,⟨Z644,(R u104 Z1953 104),(R (R Z4942 u90 90) u106 106),(R Z7343 u28 28)⟩,⟨Z958,(R Z2449 u107 107),(R Z5366 u90 90),Z958⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u127 Z3243 127),(R Z5730 u60 60)⟩,⟨(R u1 Z389 1),Z1656,Z3829,Z6822⟩,⟨(R Z701 u110 110),(R u71 Z2019 71),(R (R Z5015 u50 50) u106 106),(R Z7591 u28 28)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z2612 u116 116),(R Z5433 u106 106),(R (R u20 Z991 20) u28 28)⟩⟩,⟨⟨Z194,(R (R Z1442 u84 84) u90 90),(R u126 Z3302 126),(R (R Z5775 u50 50) u106 106)⟩,⟨(R Z514 u12 12),(R (R Z1736 u36 36) u50 50),(R Z4104 u51 51),Z7042⟩,⟨Z758,Z2151,(R Z5225 u106 106),Z7712⟩,⟨Z1079,(R Z2770 u125 125),(R Z5532 u106 106),Z1079⟩⟩,⟨⟨Z291,(R u126 Z1536 126),Z3425,(R (R Z5864 u51 51) u60 60)⟩,⟨(R u76 Z591 76),Z1879,(R Z4548 u60 60),Z7162⟩,⟨(R u65 Z843 65),(R u62 (R u46 Z2354 46) 62),(R (R Z5275 u60 60) u106 106),(R u65 Z843 65)⟩,⟨(R u7 Z1143 7),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z5609 u106 106),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1231 u84 84) u120 120),(R Z3118 u116 116),(R (R Z5682 u36 36) u51 51)⟩,⟨(R u7 Z335 7),(R u127 Z1595 127),Z3615,Z6755⟩,⟨Z652,(R u104 Z1963 104),(R Z4969 u106 106),(R Z7434 u28 28)⟩,⟨(R Z968 u84 84),(R u104 Z2497 104),(R (R Z5378 u90 90) u106 106),(R Z968 u84 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1372,(R u127 Z3254 127),(R Z5736 u60 60)⟩,⟨(R u65 Z422 65),(R u1 Z1672 1),Z3866,Z6850⟩,⟨(R u7 Z707 7),(R u104 Z2058 104),Z5029,Z7636⟩,⟨Z1041,(R Z2661 u116 116),(R Z5465 u106 106),Z1041⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1472 u30 30) u61 61),Z3335,(R (R (R Z5805 u50 50) u60 60) u107 107)⟩,⟨(R u76 Z522 76),Z1757,(R Z4248 u60 60),Z7059⟩,⟨(R u76 Z790 76),(R u76 Z2287 76),(R Z5245 u60 60),Z7775⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2815 126),(R (R Z5545 u50 50) u106 106),(R (R Z1102 u30 30) u54 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1547 u90 90),Z3443,(R Z5990 u28 28)⟩,⟨(R u76 Z595 76),Z1899,(R (R Z4584 u60 60) u106 106),(R Z7238 u28 28)⟩,⟨(R u65 Z851 65),(R u62 (R u46 Z2362 46) 62),(R Z5296 u60 60),(R u65 Z851 65)⟩,⟨(R u71 Z1165 71),(R u121 Z2953 121),(R Z5613 u106 106),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),(R u126 Z3200 126),(R (R (R Z5696 u36 36) u50 50) u60 60)⟩,⟨(R u71 Z363 71),Z1614,Z3645,Z6793⟩,⟨(R u46 Z661 46),(R u7 Z1995 7),(R Z4991 u36 36),Z7467⟩,⟨(R u52 (R u20 Z974 20) 52),(R u121 Z2538 121),(R (R Z5397 u50 50) u90 90),(R u52 (R u20 Z974 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1389,(R u127 (R Z3258 u125 125) 127),(R (R Z5763 u51 51) u106 106)⟩,⟨Z436,(R u65 Z1695 65),(R Z3966 u60 60),Z6923⟩,⟨(R u7 Z722 7),(R u104 Z2071 104),Z5038,(R Z7690 u28 28)⟩,⟨Z1058,Z2735,Z5481,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1487,Z3376,(R Z5821 u60 60)⟩,⟨(R u76 Z580 76),Z1765,(R (R Z4308 u60 60) u90 90),Z7095⟩,⟨(R u76 Z797 76),Z2332,(R Z5258 u106 106),Z7814⟩,⟨Z1118,Z2825,(R Z5566 u50 50),Z1118⟩⟩,⟨⟨(R u71 Z321 71),Z1556,Z3528,Z6202⟩,⟨Z609,Z1905,(R (R Z4676 u50 50) u51 51),Z7247⟩,⟨(R u20 Z875 20),(R u62 (R u46 Z2368 46) 62),(R Z5320 u90 90),(R u20 Z875 20)⟩,⟨(R u71 Z1172 71),(R u121 Z2961 121),(R Z5633 u51 51),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 (R u20 Z1195 20) 56),(R u126 (R u121 Z2996 121) 126),(R Z5655 u36 36)⟩,⟨(R u71 Z327 71),Z1584,Z3568,(R Z6494 u28 28)⟩,⟨Z632,Z1924,(R Z4716 u60 60),Z7298⟩,⟨(R (R Z914 u84 84) u90 90),(R u127 Z2437 127),(R (R Z5352 u36 36) u90 90),(R (R Z914 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z42 1),(R u121 Z1279 121),(R u126 Z3208 126),(R Z5713 u106 106)⟩,⟨(R u104 (R u71 Z369 71) 104),Z1637,Z3670,(R Z6808 u28 28)⟩,⟨Z683,(R u104 (R u71 Z2013 71) 104),(R Z5010 u60 60),(R Z7568 u28 28)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z2608 u116 116),(R (R Z5413 u60 60) u90 90),(R u52 (R u20 Z983 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1427,(R u127 (R u126 Z3291 126) 127),(R Z5770 u106 106)⟩,⟨(R u76 Z477 76),(R u65 Z1704 65),(R Z4084 u106 106),Z6971⟩,⟨(R u71 Z745 71),(R u121 Z2126 121),(R Z5201 u90 90),Z7706⟩,⟨Z1075,Z2761,Z5514,Z1075⟩⟩,⟨⟨Z287,(R Z1499 u125 125),Z3390,(R (R Z5845 u51 51) u60 60)⟩,⟨(R u76 Z587 76),(R u104 Z1851 104),(R (R Z4506 u36 36) u60 60),Z7144⟩,⟨(R u76 Z803 76),(R (R Z2345 u110 110) u125 125),(R Z5270 u106 106),(R u76 Z803 76)⟩,⟨Z1127,(R u127 Z2869 127),(R Z5598 u106 106),Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1222,(R u127 (R u121 Z3055 121) 127),(R (R (R Z5667 u36 36) u51 51) u106 106)⟩,⟨(R u71 Z331 71),(R u127 Z1589 127),Z3611,Z6719⟩,⟨Z646,(R u104 Z1954 104),(R Z4945 u90 90),Z7345⟩,⟨(R Z964 u84 84),(R u104 Z2485 104),(R (R Z5374 u90 90) u106 106),(R Z964 u84 84)⟩⟩,⟨⟨(R u65 Z65 65),Z1341,(R u127 Z3244 127),(R Z5732 u50 50)⟩,⟨(R u1 Z398 1),Z1658,Z3830,(R Z6829 u28 28)⟩,⟨(R Z702 u110 110),(R u71 Z2021 71),(R (R Z5016 u51 51) u106 106),(R Z7633 u28 28)⟩,⟨Z1023,Z2655,Z5436,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1461,(R u126 Z3303 126),(R (R (R Z5777 u50 50) u60 60) u106 106)⟩,⟨(R Z517 u12 12),(R (R Z1738 u36 36) u50 50),(R Z4116 u60 60),Z7044⟩,⟨(R u76 Z785 76),Z2198,Z5228,(R Z7744 u28 28)⟩,⟨Z1082,(R u126 Z2803 126),Z5535,Z1082⟩⟩,⟨⟨Z293,(R u126 Z1541 126),Z3427,Z5974⟩,⟨(R u76 Z592 76),Z1893,(R Z4560 u106 106),Z7169⟩,⟨(R u65 Z845 65),(R u62 (R u46 Z2356 46) 62),Z5285,(R u65 Z845 65)⟩,⟨(R u71 Z1158 71),(R u121 Z2949 121),(R Z5610 u106 106),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1233 u84 84) u120 120),(R Z3119 u116 116),(R (R Z5685 u36 36) u60 60)⟩,⟨(R u7 Z336 7),(R u127 Z1597 127),Z3616,Z6768⟩,⟨Z653,(R Z1975 u110 110),Z4972,Z7437⟩,⟨Z969,(R u104 Z2498 104),(R (R (R Z5380 u60 60) u90 90) u106 106),Z969⟩⟩,⟨⟨(R u65 Z70 65),Z1376,(R u127 Z3255 127),(R (R Z5745 u51 51) u60 60)⟩,⟨(R u65 Z424 65),(R u65 Z1689 65),Z3868,Z6888⟩,⟨(R u7 Z710 7),(R u104 Z2061 104),(R Z5034 u60 60),Z7637⟩,⟨Z1044,(R Z2662 u116 116),(R Z5466 u106 106),Z1044⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1476,Z3341,(R Z5817 u50 50)⟩,⟨(R Z545 u107 107),(R Z1760 u106 106),(R Z4260 u90 90),Z7064⟩,⟨(R u76 Z791 76),(R u76 Z2288 76),(R Z5247 u36 36),Z7781⟩,⟨Z1103,(R u126 Z2816 126),(R (R Z5546 u51 51) u106 106),Z1103⟩⟩,⟨⟨(R u71 Z318 71),Z1553,Z3446,Z6114⟩,⟨(R u76 Z596 76),Z1900,(R Z4644 u60 60),Z7240⟩,⟨(R u65 Z856 65),(R u62 (R u46 Z2364 46) 62),(R (R Z5301 u50 50) u60 60),(R u65 Z856 65)⟩,⟨(R u71 Z1167 71),(R u121 Z2955 121),(R (R Z5615 u60 60) u106 106),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),(R u126 Z3201 126),(R Z5709 u106 106)⟩,⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3647,Z6794⟩,⟨Z663,(R u7 Z1996 7),(R (R Z4992 u36 36) u106 106),Z7490⟩,⟨(R u20 Z976 20),(R u121 Z2541 121),(R Z5399 u90 90),(R u20 Z976 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1390,(R u127 (R Z3259 u125 125) 127),(R Z5764 u106 106)⟩,⟨Z440,(R u65 Z1698 65),(R Z4060 u90 90),Z6933⟩,⟨(R u71 Z733 71),(R u104 Z2074 104),(R Z5040 u60 60),(R Z7694 u28 28)⟩,⟨Z1060,Z2748,(R Z5489 u51 51),Z1060⟩⟩,⟨⟨Z247,(R Z1495 u125 125),Z3382,(R (R Z5830 u51 51) u60 60)⟩,⟨(R u76 Z583 76),(R Z1787 u36 36),(R Z4364 u60 60),Z7119⟩,⟨Z798,Z2336,Z5261,Z7829⟩,⟨Z1123,(R u127 Z2862 127),(R Z5567 u51 51),Z1123⟩⟩,⟨⟨(R u71 Z322 71),(R Z1578 u63 63),Z3531,Z6358⟩,⟨Z621,Z1914,(R (R Z4686 u50 50) u60 60),Z7264⟩,⟨Z897,Z2429,(R (R Z5330 u90 90) u106 106),Z897⟩,⟨(R u71 Z1174 71),(R u121 Z2962 121),Z5634,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1197 56),(R u127 (R u121 Z3045 121) 127),(R Z5659 u36 36)⟩,⟨(R u71 Z328 71),Z1585,Z3589,Z6518⟩,⟨Z635,Z1931,(R Z4927 u106 106),Z7320⟩,⟨(R (R Z916 u84 84) u90 90),(R u127 Z2441 127),(R (R (R Z5353 u36 36) u90 90) u106 106),(R (R Z916 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1280 121),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5715 u60 60) u106 106)⟩,⟨(R u104 (R u71 Z370 71) 104),Z1643,Z3756,Z6818⟩,⟨Z684,(R u71 Z2016 71),(R Z5013 u106 106),(R Z7578 u28 28)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z2610 u116 116),(R Z5421 u106 106),(R u52 (R u20 Z986 20) 52)⟩⟩,⟨⟨Z141,(R u76 Z1430 76),(R u127 (R u126 Z3293 126) 127),(R (R Z5772 u60 60) u106 106)⟩,⟨(R (R Z491 u90 90) u106 106),Z1706,Z4092,(R Z6982 u28 28)⟩,⟨(R u71 Z746 71),(R u121 Z2128 121),(R Z5212 u106 106),Z7708⟩,⟨Z1076,(R Z2766 u125 125),(R Z5521 u36 36),Z1076⟩⟩,⟨⟨Z288,(R u126 Z1530 126),Z3413,(R Z5848 u60 60)⟩,⟨(R u76 Z588 76),(R u104 Z1857 104),(R (R Z4508 u36 36) u60 60),Z7151⟩,⟨Z808,(R (R Z2346 u110 110) u125 125),(R (R Z5271 u50 50) u106 106),Z808⟩,⟨Z1128,(R Z2874 u120 120),Z5601,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1229 u84 84),(R u127 (R u121 Z3057 121) 127),(R (R (R Z5670 u36 36) u60 60) u106 106)⟩,⟨(R u71 Z332 71),(R u127 Z1592 127),Z3613,Z6720⟩,⟨Z649,Z1957,(R Z4956 u106 106),Z7366⟩,⟨(R Z966 u84 84),Z2487,(R (R Z5375 u90 90) u106 106),(R Z966 u84 84)⟩⟩,⟨⟨(R u65 Z66 65),Z1368,(R u127 Z3245 127),(R Z5733 u51 51)⟩,⟨(R u65 Z415 65),(R u1 Z1663 1),Z3854,Z6830⟩,⟨(R Z703 u110 110),(R u71 Z2022 71),(R Z5017 u106 106),Z7634⟩,⟨Z1032,Z2658,(R Z5454 u106 106),Z1032⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1469 u30 30) u61 61),(R u126 Z3306 126),(R (R (R Z5781 u51 51) u60 60) u106 106)⟩,⟨(R Z518 u12 12),Z1744,(R Z4216 u106 106),Z7052⟩,⟨Z787,Z2285,(R Z5237 u106 106),(R Z7747 u28 28)⟩,⟨Z1088,(R u126 Z2806 126),(R Z5543 u106 106),Z1088⟩⟩,⟨⟨Z295,(R u126 Z1542 126),Z3428,Z5978⟩,⟨(R u76 Z593 76),Z1894,(R Z4564 u106 106),Z7201⟩,⟨(R u65 Z847 65),(R u62 (R u46 Z2358 46) 62),(R Z5292 u50 50),(R u65 Z847 65)⟩,⟨(R u71 Z1161 71),(R u121 Z2951 121),(R (R Z5611 u50 50) u106 106),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1234 u84 84) u120 120),Z3120,(R (R Z5687 u36 36) u50 50)⟩,⟨(R u7 Z337 7),(R u127 Z1598 127),Z3633,Z6770⟩,⟨Z654,(R u7 Z1990 7),(R Z4981 u106 106),Z7457⟩,⟨(R u20 Z971 20),(R Z2503 u110 110),(R Z5390 u90 90),(R u20 Z971 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1378,(R u127 Z3256 127),(R Z5761 u106 106)⟩,⟨(R u65 Z430 65),(R u65 Z1692 65),Z3875,Z6892⟩,⟨(R u7 Z716 7),(R u104 Z2067 104),(R Z5036 u50 50),Z7656⟩,⟨Z1053,(R Z2663 u116 116),(R (R Z5468 u51 51) u106 106),Z1053⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1484,Z3372,(R Z5818 u51 51)⟩,⟨(R u76 Z575 76),(R Z1762 u106 106),(R Z4298 u90 90),Z7069⟩,⟨(R u76 Z795 76),(R (R Z2289 u106 106) u107 107),(R Z5250 u36 36),Z7783⟩,⟨Z1106,(R u126 Z2818 126),(R (R Z5549 u60 60) u106 106),Z1106⟩⟩,⟨⟨(R u71 Z319 71),Z1554,Z3512,Z6126⟩,⟨(R u76 Z597 76),Z1902,(R Z4666 u60 60),Z7241⟩,⟨Z859,(R u62 (R u46 Z2365 46) 62),(R (R Z5305 u51 51) u60 60),Z859⟩,⟨(R u71 Z1169 71),(R u121 Z2956 121),Z5625,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1274 121),(R u126 Z3203 126),(R Z5710 u106 106)⟩,⟨(R u71 Z365 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3651,Z6795⟩,⟨Z679,(R u104 (R u71 Z2007 71) 104),(R (R Z5000 u36 36) u60 60),(R Z7491 u28 28)⟩,⟨(R u52 (R u20 Z977 20) 52),(R u121 Z2542 121),(R (R Z5401 u60 60) u90 90),(R u52 (R u20 Z977 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1391,(R u127 (R Z3260 u125 125) 127),(R (R Z5766 u60 60) u106 106)⟩,⟨Z459,(R u65 Z1700 65),Z4064,Z6937⟩,⟨(R u71 Z739 71),(R (R u104 Z2079 104) u120 120),(R (R Z5045 u50 50) u60 60),Z7697⟩,⟨Z1070,Z2749,Z5490,Z1070⟩⟩,⟨⟨Z265,(R Z1496 u125 125),Z3384,(R (R Z5838 u50 50) u51 51)⟩,⟨(R u76 Z584 76),(R (R Z1788 u36 36) u51 51),(R Z4384 u106 106),Z7120⟩,⟨Z799,Z2339,(R Z5263 u51 51),Z799⟩,⟨Z1124,(R u127 Z2865 127),(R Z5570 u60 60),Z1124⟩⟩,⟨⟨(R u71 Z324 71),(R Z1579 u63 63),Z3563,(R Z6362 u28 28)⟩,⟨Z628,Z1919,(R (R Z4688 u50 50) u60 60),Z7271⟩,⟨Z909,(R u127 Z2430 127),(R Z5333 u90 90),Z909⟩,⟨(R u71 Z1175 71),(R u121 Z2963 121),(R Z5636 u60 60),(R u71 Z1175 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12960 ok12960)
