import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s21843 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12214255656) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 7674701299961603538964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8265082710607389065360) (lf 958563)) (node (node (lf 7526974222789667537028) (lf 8265060179407863906358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669463) (lf 7674701315354766327856) (lf 135802102669463) (lf 135802102669463)) (lf 66526963769429) (lf 3244301)) (node (node (lf 117659959279767) (lf 7896125307828606435400) (lf 117659959279767) (lf 117659959279767)) (lf 112713432342723) (lf 53332690018385) (lf 3244369)) (node (node (lf 6509830173) (lf 6124985642184786214924) (lf 6509830173) (lf 6509830173)) (lf 59928820162635) (lf 1892553) (lf 13422362635))) (node (node (node (lf 873787397950750852) (lf 100067101294636) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1062946280693907596) (lf 8191102050933888303130) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 46734814781461) (lf 8121147479)) (node (node (lf 2214731789) (lf 128655343566906) (lf 2214731789) (lf 2214731789)) (node (lf 11584825526706189451290) (lf 7969903271426765963326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 136903762026697) (lf 3440925)) (node (node (lf 10537361555) (lf 8265096220299510841420) (lf 10537361555) (lf 10537361555)) (lf 8412670170696942895236) (lf 1859683) (lf 3391845)) (node (node (lf 11476983971) (lf 6272586616372495335436) (lf 11476983971) (lf 11476983971)) (lf 8117504253868195217548) (lf 131407411962027) (lf 15436177510))) (node (node (node (lf 188423) (lf 7822320301741961707564) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 882806692772347936) (lf 12819243183) (lf 12819243183)) (lf 52232775721031) (lf 206716307161204)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 860289795624386718) (lf 122060556288154) (lf 3440941)) (node (node (lf 88521223397525) (lf 8412679184486756958292) (lf 88521223397525) (lf 88521223397525)) (lf 1035945575865442498) (lf 13134604257418382426148) (lf 3424627)) (node (node (lf 1026915284114751620) (lf 7969759128750899150860) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14027448523) (lf 15906726093) (lf 100066027552796))) (node (node (node (lf 1400971) (lf 8634112148975479734316) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 7674701308757696561188) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061571222) (lf 210014640652382)) (node (node (lf 10537312389) (lf 136353669906516) (lf 10537312389) (lf 10537312389)) (lf 14161600707) (lf 15101304989) (lf 3195205)) (node (node (lf 4228112411) (lf 9150621006130030886998) (lf 4228112411) (lf 4228112411)) (lf 1712329) (lf 16040911075) (lf 3506557)) (node (node (lf 1400875) (lf 8781541968785162420236) (lf 1400875) (lf 1400875)) (lf 12396644407632502292496) (lf 16040943823) (lf 7822338307344378200092)))) (node (node (node (node (lf 548899) (lf 13690830888) (lf 548899) (lf 548899)) (node (lf 33538393350187) (lf 7010483406417541988374) (lf 33538393350187) (lf 33538393350187)) (lf 5839151171) (lf 811059)) (node (node (lf 1187979) (lf 8486457137089800208438) (lf 1187979) (lf 1187979)) (node (lf 1107989974287310998) (lf 8781623053369664536624) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8120901717) (lf 3244303)) (node (node (lf 5972959255) (lf 8265096218100487585864) (lf 5972959255) (lf 5972959255)) (lf 125908377182403) (lf 12986944728738600517712) (lf 3473749)) (node (node (lf 123705863938193) (lf 7010429357724455305228) (lf 123705863938193) (lf 123705863938193)) (lf 59928820162629) (lf 2040009) (lf 13691347020))) (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 7969759136447480545306) (lf 3288719403) (lf 3288719403)) (lf 102762974708232082422267924) (lf 974903)) (node (node (lf 5436088337) (lf 8265042167208377647162) (lf 5436088337) (lf 5436088337)) (node (lf 104466155389082) (lf 8781623065464292442182) (lf 104466155389082) (lf 104466155389082)) (lf 1117015867454570708) (lf 3277089)) (node (node (lf 12550627475) (lf 8265105227498765598796) (lf 12550627475) (lf 12550627475)) (lf 98530627489893313900199942) (lf 15504023779) (lf 3539301)) (node (node (lf 1351717) (lf 7674539165976971395084) (lf 1351717) (lf 1351717)) (lf 8707854109071898083468) (lf 1071986469458690218) (lf 16644137080))) (node (node (node (lf 13422952580) (lf 8265060173910305767468) (lf 13422952580) (lf 13422952580)) (node (lf 16040452267) (lf 972878685319921696) (lf 16040452267) (lf 16040452267)) (lf 103367511432038939215151174) (lf 141303956054201)) (node (node (lf 10403094675) (lf 116561923440716) (lf 10403094675) (lf 10403094675)) (lf 105015575691422) (lf 6510321749) (lf 3244337)) (node (node (lf 121506840682637) (lf 8412724220483030745172) (lf 121506840682637) (lf 121506840682637)) (lf 48933703852103) (lf 15369789637) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 855785093665898508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893198023) (lf 1941677) (lf 109961632350236))) (node (node (node (lf 80999653353768227677749252) (lf 116560447045686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349374612) (lf 855785095410728998) (lf 12349374612) (lf 12349374612)) (lf 1777753) (lf 17249018081)) (node (node (lf 954848892909928580) (lf 128657222615126) (lf 954848892909928580) (lf 954848892909928580)) (lf 8338874188302428700867) (lf 1826911) (lf 3260743)) (node (node (lf 10805829787) (lf 9150612004428334268512) (lf 10805829787) (lf 10805829787)) (lf 12175328513094859710474) (lf 16040911015) (lf 3408255)) (node (node (lf 102816082665643) (lf 7010438369321756573716) (lf 102816082665643) (lf 102816082665643)) (lf 14027448525) (lf 131407411994799) (lf 8633995046589074866204)))) (node (node (node (node (lf 1335429) (lf 15301640232) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 7010555464011580047382) (lf 26941055082509) (lf 26941055082509)) (lf 14295916739) (lf 1859795)) (node (node (lf 1302667) (lf 9150593966940080570422) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 972881985465417790) (lf 16644513974) (lf 16644513974)) (lf 8120901705) (lf 3227927)) (node (node (lf 153937533730838) (lf 8265105225299742343240) (lf 153937533730838) (lf 153937533730838)) (lf 125908377215173) (lf 123710025113761) (lf 3211615)) (node (node (lf 123156108132496) (lf 7674512144379207122956) (lf 123156108132496) (lf 123156108132496)) (lf 100344827939109294114947084) (lf 61030076604459) (lf 14362001419))) (node (node (node (lf 1351813) (lf 112161729380396) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 7969849208440028119066) (lf 3154468903) (lf 3154468903)) (lf 119311307415701) (lf 16712130791)) (node (node (lf 11879456909) (lf 8265060181606887161914) (lf 11879456909) (lf 11879456909)) (lf 4094124061) (lf 14967087307) (lf 3260711)) (node (node (lf 18143888236557) (lf 8486511192379956658252) (lf 18143888236557) (lf 18143888236557)) (lf 118210990497987) (lf 15772475619) (lf 3391851)) (node (node (lf 10773096719422698307588) (lf 828750301761896460) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6376005711) (lf 7315742821) (lf 954848888546983964))) (node (node (node (lf 13422952580) (lf 7896161321232462676012) (lf 13422952580) (lf 13422952580)) (node (lf 8781505959783715651750) (lf 7969903254934091546656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441649815) (lf 892989)) (node (node (lf 14161240211) (lf 126457528238156) (lf 14161240211) (lf 14161240211)) (lf 5033730115) (lf 6241820701) (lf 3522871)) (node (node (lf 990878240020267148) (lf 9150611997831264501844) (lf 990878240020267148) (lf 990878240020267148)) (lf 14027399367) (lf 1062975421309026468) (lf 3539321)) (node (node (lf 100067236438178) (lf 7305766414088694906892) (lf 100067236438178) (lf 100067236438178)) (lf 16040714439) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 7969849215037097885734) (lf 34638307581975) (lf 34638307581975)) (lf 5973401685) (lf 3318163)) (node (node (lf 5838921751) (lf 128657893703776) (lf 5838921751) (lf 5838921751)) (lf 46734412161093) (lf 12913153249393488019486) (lf 3244363)) (node (node (lf 10671579287) (lf 666609718516678668) (lf 10671579287) (lf 10671579287)) (lf 13758980291) (lf 131407143526567) (lf 10469212171)) (node (node (lf 129205167038635) (lf 7010501419716539875348) (lf 129205167038635) (lf 129205167038635)) (lf 14027432137) (lf 1958065) (lf 8634031075386093895708)))) (node (node (node (node (lf 1597579) (lf 1008916274136809512) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 7674701301061115166742) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 958549)) (node (node (lf 1695903) (lf 117660227125306) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 7969876249829001691198) (lf 34638576050203) (lf 34638576050203)) (lf 123709622509769) (lf 3195163)) (node (node (lf 10404224882845061103626) (lf 9150593976835685220424) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 125907840311429) (lf 9445746397716005191840) (lf 3440993)) (node (node (lf 2886000675) (lf 7010438364923710062604) (lf 2886000675) (lf 2886000675)) (lf 114912724082829) (lf 13355938164155175485482) (lf 15301640199))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 7010528447911373914144) (lf 7449468967) (lf 7449468967)) (lf 972894631594852500) (lf 16577781943)) (node (node (lf 1712273) (lf 112163608428616) (lf 1712273) (lf 1712273)) (lf 4228341791) (lf 14966939803) (lf 3195179)) (node (node (lf 85837127663781805736280084) (lf 9150611993433217990732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 963883583378350274) (lf 15772442787) (lf 3309935)) (node (node (lf 11611185285) (lf 7010510422517748121612) (lf 11611185285) (lf 11611185285)) (lf 7449731147) (lf 7315693613) (lf 7822194192156302082076))) (node (node (node (lf 352267) (lf 8412724198492798189612) (lf 352267) (lf 352267)) (node (lf 1369121227842846736) (lf 7969786163542802956324) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 135804653068439) (lf 2105565)) (node (node (lf 5704491029) (lf 123159530176596) (lf 5704491029) (lf 5704491029)) (lf 13624713411) (lf 1810637) (lf 3522875)) (node (node (lf 2214846487) (lf 8634085150467459645526) (lf 2214846487) (lf 2214846487)) (lf 14564270277) (lf 65427854647335) (lf 3391869)) (node (node (lf 26940786663461) (lf 8191210129628363997196) (lf 26940786663461) (lf 26940786663461)) (lf 53331750395977) (lf 7449927759) (lf 136349911810076))) (node (node (node (lf 112710479093893) (lf 7896107283534492270646) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 8781587021274110623786) (lf 105015777091735) (lf 105015777091735)) (lf 66526426882121) (lf 3547567)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 46734412128261) (lf 14967038159) (lf 3457357)) (node (node (lf 14966579351) (lf 5534689831825006821388) (lf 14966579351) (lf 14966579351)) (lf 15772246211) (lf 9076870067985174806694) (lf 11543085067)) (node (node (lf 129205167022243) (lf 855785094202769428) (lf 129205167022243) (lf 129205167022243)) (lf 14027432081) (lf 2105553) (lf 8634085118581622439964))))) (node (node (node (node (node (lf 286731) (lf 954863182198259752) (lf 286731) (lf 286731)) (node (lf 8633913991695749628042) (lf 7969849205141493235732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728595) (lf 974947)) (node (node (lf 7527046280383705464964) (lf 7896161326730020814902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642742935) (lf 7969849220534656024624) (lf 105015642742935) (lf 105015642742935)) (lf 6510288981) (lf 3326221)) (node (node (lf 963870386419851410) (lf 8633995070778330677320) (lf 963870386419851410) (lf 963870386419851410)) (lf 117111478853827) (lf 53332690018337) (lf 3342673)) (node (node (lf 53328528777233) (lf 6272559594774731063308) (lf 53328528777233) (lf 53328528777233)) (lf 44535388921869) (lf 16711999689) (lf 13422911560))) (node (node (node (lf 1089541) (lf 7379517379178834346028) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 828755800259641370) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 51133264076869) (lf 8121147447)) (node (node (lf 3288473613) (lf 136351925076026) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 7969930293024530235454) (lf 105015911211163) (lf 105015911211163)) (lf 136904298930377) (lf 3473693)) (node (node (lf 12550643867) (lf 8412670172889455689804) (lf 12550643867) (lf 12550643867)) (lf 8412670172895966150788) (lf 6913040483) (lf 3424613)) (node (node (lf 15235080355) (lf 828747003226963980) (lf 15235080355) (lf 15235080355)) (lf 8707800064226900869260) (lf 131407411765419) (lf 15704342539))) (node (node (node (lf 319495) (lf 8265042159511796252716) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 891813892027105312) (lf 16040468655) (lf 16040468655)) (lf 48934106488855) (lf 1693419988264583256)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 105015844192430) (lf 120960373571738) (lf 3457325)) (node (node (lf 88521223397517) (lf 8486466160781729382484) (lf 88521223397517) (lf 88521223397517)) (lf 1646665) (lf 13134604253569890156580) (lf 3252619)) (node (node (lf 56627600613411) (lf 8191120057635816423436) (lf 56627600613411) (lf 56627600613411)) (lf 14027448519) (lf 15906726061) (lf 102265050841116))) (node (node (node (lf 1663115) (lf 102266795671606) (lf 1663115) (lf 1663115)) (node (lf 12416491669) (lf 7969849213937586257956) (lf 12416491669) (lf 12416491669)) (lf 9076770979996205891734) (lf 210014640652350)) (node (node (lf 117108525670533) (lf 123159664394326) (lf 117108525670533) (lf 117108525670533)) (lf 15235342531) (lf 14832804045) (lf 3227973)) (node (node (lf 6375596059) (lf 9150639020528540401750) (lf 6375596059) (lf 6375596059)) (lf 1777865) (lf 15504007367) (lf 3539325)) (node (node (lf 58827831877675) (lf 8191327223218675843084) (lf 58827831877675) (lf 58827831877675)) (lf 12396644407632502259728) (lf 16040943791) (lf 8265060165114212745244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 7010501420816051503126) (lf 26941055131661) (lf 26941055131661)) (lf 5839151123) (lf 13651122103079349665842)) (node (node (lf 1302673) (lf 9150539923744552026166) (lf 1302673) (lf 1302673)) (node (lf 1107986675685179542) (lf 882809992917844030) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 66526963769417) (lf 3260687)) (node (node (lf 5972959253) (lf 8412670170690432434248) (lf 5972959253) (lf 5972959253)) (lf 117111747322053) (lf 12986944728738600517664) (lf 3490133)) (node (node (lf 88521290514576) (lf 7231790286609372577804) (lf 88521290514576) (lf 88521290514576)) (lf 44535388872717) (lf 136354878750920) (lf 14227767303))) (node (node (node (lf 4630814725) (lf 7379535393577343860780) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 8191120065332397817882) (lf 3288719399) (lf 3288719399)) (lf 102762974726246480931749908) (lf 7986798679)) (node (node (lf 5436219409) (lf 8412616119798322495546) (lf 5436219409) (lf 5436219409)) (node (lf 12550750362) (lf 7969930299621600002122) (lf 12550750362) (lf 12550750362)) (lf 1117012018962530504) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 8412679180088710447180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 98531217785703672605851654) (lf 15772459235) (lf 3359079)) (node (node (lf 55528088969251) (lf 7969687071156861091852) (lf 55528088969251) (lf 55528088969251)) (lf 1695823) (lf 1071986469458493610) (lf 1053965465221333003))) (node (node (node (lf 13422952580) (lf 8412634126500250615852) (lf 13422952580) (lf 13422952580)) (node (lf 12819226791) (lf 999900283084193824) (lf 12819226791) (lf 12819226791)) (lf 103367511432038939215151126) (lf 16711884985)) (node (node (lf 14161191059) (lf 117661435084876) (lf 14161191059) (lf 14161191059)) (lf 860289795624386718) (lf 6510321741) (lf 3309873)) (node (node (lf 720662262378037388) (lf 8486511196778003169364) (lf 720662262378037388) (lf 720662262378037388)) (lf 48933703852101) (lf 15369789605) (lf 3449251)) (node (node (lf 88859811120685952419553286) (lf 909828289194442764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14966972619) (lf 15906676941) (lf 112160655638556))) (node (node (node (lf 81000833945388945089052676) (lf 117659958689846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1343636) (lf 7231979452087373643814) (lf 1343636) (lf 1343636)) (lf 53332287348821) (lf 2105569)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 6510338135) (lf 3293511)) (node (node (lf 10805829783) (lf 9150621011627589025888) (lf 10805829783) (lf 10805829783)) (lf 12175328513094792527882) (lf 16577781959) (lf 3441023)) (node (node (lf 129204361732267) (lf 7010456383720266088468) (lf 129204361732267) (lf 129204361732267)) (lf 123709085573321) (lf 1076488969238724782) (lf 8265096193911231774748)))) (node (node (node (node (lf 1597573) (lf 15435874344) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 855785094336987158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14295916691) (lf 16510632146)) (node (node (lf 1433739) (lf 109963645616186) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 999903583229689918) (lf 1531963) (lf 1531963)) (lf 123709622509781) (lf 3277079)) (node (node (lf 153937533730836) (lf 8412679177889687191624) (lf 153937533730836) (lf 153937533730836)) (lf 117111478853765) (lf 123709622460577) (lf 3318163)) (node (node (lf 123156108116112) (lf 7969660049559096819724) (lf 123156108116112) (lf 123156108116112)) (lf 100344827939107644646129676) (lf 13355938164705535475786) (lf 14362435670))) (node (node (node (lf 1613957) (lf 116559775957036) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 8191246166121964421146) (lf 4228243499) (lf 4228243499)) (lf 121510330671253) (lf 16712130775)) (node (node (lf 14026940557) (lf 8412634134196832010298) (lf 14026940557) (lf 14026940557)) (lf 4094009373) (lf 14832722075) (lf 3309863)) (node (node (lf 15944730714125) (lf 8634085144969901506636) (lf 15944730714125) (lf 15944730714125)) (lf 118211393167559) (lf 15504007363) (lf 3441003)) (node (node (lf 11611185315) (lf 7010483400919983849484) (lf 11611185315) (lf 11611185315)) (lf 7449747535) (lf 7315742797) (lf 1116978477548240924))) (node (node (node (lf 1138699) (lf 8265096202707324796972) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 8191264183819008819232) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 761917)) (node (node (lf 945840594210685075) (lf 128656551526476) (lf 945840594210685075) (lf 945840594210685075)) (lf 5033746499) (lf 6241755165) (lf 3359035)) (node (node (lf 990879889489035404) (lf 9150621005030519259220) (lf 990879889489035404) (lf 990879889489035404)) (lf 14564270279) (lf 1892455) (lf 3187075)) (node (node (lf 126455515504802) (lf 7453340366678639755276) (lf 126455515504802) (lf 126455515504802)) (lf 16040845519) (lf 7449960551) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 7969786166841337839658) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 53332287348809) (lf 3326211)) (node (node (lf 84023517546408279781031942) (lf 136354475212896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55530505183301) (lf 15101321431) (lf 3342667)) (node (node (lf 12819095707) (lf 720652914045222924) (lf 12819095707) (lf 12819095707)) (lf 129206375243971) (lf 127008828350631) (lf 10470121500)) (node (node (lf 102816082649251) (lf 7010510426915794632724) (lf 102816082649251) (lf 102816082649251)) (lf 114912724066449) (lf 17248936145) (lf 8412679153700431380508)))) (node (node (node (node (lf 1335443) (lf 954875276826345512) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 7969849206241004863510) (lf 97318390243469) (lf 97318390243469)) (lf 1728707) (lf 2023543)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (node (lf 32439015923739) (lf 7674737351848366751806) (lf 32439015923739) (lf 32439015923739)) (lf 136904298930391) (lf 3277083)) (node (node (lf 102815008792731) (lf 9150611991234194735176) (lf 102815008792731) (lf 102815008792731)) (lf 8412670172896167502018) (lf 9445746397716005126304) (lf 3490145)) (node (node (lf 11208532131) (lf 8781325796003048243212) (lf 11208532131) (lf 11208532131)) (lf 112713566560397) (lf 131407546245323) (lf 15301640203))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 828759099197227040) (lf 7449600047) (lf 7449600047)) (lf 990909030104334484) (lf 16577650871)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 11732412989545260630046) (lf 14161633435) (lf 3260715)) (node (node (lf 85837127663781805736280076) (lf 9150621000632472748108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1035941177416278210) (lf 8634112179769926238370) (lf 3342703)) (node (node (lf 15369347237) (lf 8191102043237306908684) (lf 15369347237) (lf 15369347237)) (lf 6375989319) (lf 7315497005) (lf 8264916049926136627228))) (node (node (node (lf 614411) (lf 8486511174787770613804) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 855785095276511268) (lf 11879702701) (lf 11879702701)) (lf 135804116066455) (lf 1941725)) (node (node (lf 10537312403) (lf 125358553464916) (lf 10537312403) (lf 10537312403)) (lf 14161584323) (lf 1810589) (lf 3277119)) (node (node (lf 4228128799) (lf 9150593984532266614870) (lf 4228128799) (lf 4228128799)) (lf 14564270277) (lf 13208400242012121219142) (lf 3416479)) (node (node (lf 162730472685604) (lf 8781505939988143390732) (lf 162730472685604) (lf 162730472685604)) (lf 53331750395921) (lf 7449927727) (lf 7896107269240841109532))) (node (node (node (lf 112711552835717) (lf 8265042165009354391606) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505339063) (lf 855785096081817648) (lf 135802505339063) (lf 135802505339063)) (lf 5973401673) (lf 3383707)) (node (node (lf 100066162565266) (lf 128658296356966) (lf 100066162565266) (lf 100066162565266)) (lf 55530505150469) (lf 14967038111) (lf 3490125)) (node (node (lf 14966841503) (lf 5682263784414951669772) (lf 14966841503) (lf 14966841503)) (lf 8634004080183119200394) (lf 1892581) (lf 1116987274916986924)) (node (node (lf 6862972516324592599178) (lf 972878684514615316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101206729) (lf 2105521) (lf 8634112140179386712092))))) (node (node (node (node (node (lf 548875) (lf 12482723880) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 7674755343157132083220) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 974931)) (node (node (lf 7527046286980775231620) (lf 8265096208204882935862) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855785096552431766) (lf 7969930285327948841008) (lf 855785096552431766) (lf 855785096552431766)) (lf 66526426865737) (lf 3162383)) (node (node (lf 2214780949) (lf 9150503904843137646664) (lf 2214780949) (lf 2214780949)) (lf 117111747289283) (lf 53332689952801) (lf 3391829)) (node (node (lf 10625756950164884652048) (lf 6493920523659648335884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 51132458688581) (lf 2040037) (lf 13690830855))) (node (node (node (lf 1409392645) (lf 7822239236948668891180) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 7010528444612839030810) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 102762974726248130400632900) (lf 974951)) (node (node (lf 5435957261) (lf 7822320309438543102010) (lf 5435957261) (lf 5435957261)) (node (lf 12752216234) (lf 8191327250706466537534) (lf 12752216234) (lf 12752216234)) (lf 9150593986187843240136) (lf 3490077)) (node (node (lf 10671579283) (lf 8486457149184428113996) (lf 10671579283) (lf 10671579283)) (lf 8412670172896167501956) (lf 7181475939) (lf 3457381)) (node (node (lf 15235113123) (lf 7010456379322219577356) (lf 15235113123) (lf 15235113123)) (lf 8707854109071898132620) (lf 129207851638955) (lf 15704612970))) (node (node (node (lf 581639) (lf 7822338316140471222316) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 909828290536620064) (lf 11745452199) (lf 11745452199)) (lf 52232641470535) (lf 206716307144792)) (node (node (lf 1812127763) (lf 128656283091016) (lf 1812127763) (lf 1812127763)) (lf 105015844192414) (lf 122059885199514) (lf 3522861)) (node (node (lf 86322065875085) (lf 8634040113371674230868) (lf 86322065875085) (lf 86322065875085)) (lf 44535120453701) (lf 107598678076771388835266596) (lf 3375481)) (node (node (lf 56628540153895) (lf 7010555458514021908492) (lf 56628540153895) (lf 56628540153895)) (lf 14966989007) (lf 1941733) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (node (lf 1507492) (lf 8191327236412815376420) (lf 1507492) (lf 1507492)) (lf 9076798002144061472918) (lf 210014640521278)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 14161633475) (lf 14832803997) (lf 3211591)) (node (node (lf 4228112407) (lf 8486529217773582450784) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 16577847527) (lf 3359103)) (node (node (lf 90068884478223274941366282) (lf 8781623033578455236620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 114912858317001) (lf 16040911055) (lf 8412634117704157593628)))) (node (node (node (node (lf 1138821) (lf 14362001448) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 7010510428015306260502) (lf 24741897609229) (lf 24741897609229)) (lf 14430150867) (lf 2023651)) (node (node (lf 1433745) (lf 8265105215404137693238) (lf 1433745) (lf 1433745)) (node (lf 1107989974220062870) (lf 891817192172601406) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510288969) (lf 3293455)) (node (node (lf 1261056276323024916) (lf 8634031099575349706824) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 125907840344261) (lf 12986944727638820388896) (lf 3359063)) (node (node (lf 1008894837821505680) (lf 7305577262904345001996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 59928551661581) (lf 1925227) (lf 14227767307))) (node (node (node (lf 1155205) (lf 9150422824656682041388) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 8781415875692177211418) (lf 4228259887) (lf 4228259887)) (lf 102762974726248130400518164) (lf 7986798647)) (node (node (lf 1187981) (lf 8633977048683239768122) (lf 1187981) (lf 1187981)) (node (lf 104466155389082) (lf 8191327257303536304202) (lf 104466155389082) (lf 104466155389082)) (lf 1117015867454570696) (lf 3211559)) (node (node (lf 1286173) (lf 8634040108973627719756) (lf 1286173) (lf 1286173)) (lf 98531217821735768226848774) (lf 15369789635) (lf 3457383)) (node (node (lf 55528357437477) (lf 8191048000041778364428) (lf 55528357437477) (lf 55528357437477)) (lf 5436465227) (lf 1062978719843958954) (lf 10469310492))) (node (node (node (lf 1638532) (lf 8633995055385167888428) (lf 1638532) (lf 1638532)) (node (lf 16040452263) (lf 7969849211738563002400) (lf 16040452263) (lf 16040452263)) (lf 122610110881991) (lf 1153058410315055288)) (node (node (lf 10403111059) (lf 123158993305676) (lf 10403111059) (lf 10403111059)) (lf 1597507) (lf 6510321693) (lf 3359031)) (node (node (lf 990879889489084564) (lf 8634085149367948017748) (lf 990879889489084564) (lf 990879889489084564)) (lf 13490512069) (lf 125909316706469) (lf 3473785)) (node (node (lf 88859811120685952352403462) (lf 972878683977744396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 15906676909) (lf 116558702215196))) (node (node (node (lf 81000834017446539126980612) (lf 123157516910646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12349374612) (lf 7305766428382346068006) (lf 12349374612) (lf 12349374612)) (lf 48934106603593) (lf 3195139)) (node (node (lf 3691175955) (lf 125359358771296) (lf 3691175955) (lf 3691175955)) (lf 46734412128323) (lf 6510338127) (lf 3342663)) (node (node (lf 12819112095) (lf 9150639026026098540640) (lf 12819112095) (lf 12819112095)) (lf 13893214411) (lf 15503777959) (lf 3473791)) (node (node (lf 102815948431523) (lf 7010483405318030360596) (lf 102815948431523) (lf 102815948431523)) (lf 15101206735) (lf 2105583) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204363) (lf 15704342568) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 7231979443291280621590) (lf 97318390292645) (lf 97318390292645)) (lf 1761491) (lf 991349)) (node (node (lf 1695883) (lf 112162668904506) (lf 1695883) (lf 1695883)) (node (lf 34638710399019) (lf 7305793463174249873470) (lf 34638710399019) (lf 34638710399019)) (lf 119311441764553) (lf 3424537)) (node (node (lf 1269787) (lf 8634040106774604464200) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 9445746397716005191888) (lf 3342687)) (node (node (lf 2617548835) (lf 8191020978444014092300) (lf 2617548835) (lf 2617548835)) (lf 100344827939109294114897932) (lf 13355938164705535475754) (lf 15033171979))) (node (node (node (lf 10000375941) (lf 117659287601196) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 8781650062872800903194) (lf 7449468971) (lf 7449468971)) (lf 990910679573217476) (lf 16712130743)) (node (node (lf 1319057) (lf 7896161328929044070458) (lf 1319057) (lf 1319057)) (lf 1564735) (lf 14967005387) (lf 3326247)) (node (node (lf 18143888187405) (lf 8486529206778466173004) (lf 18143888187405) (lf 18143888187405)) (lf 127008023060679) (lf 15504007331) (lf 3457387)) (node (node (lf 125905692565667) (lf 7010501415318493364236) (lf 125905692565667) (lf 125905692565667)) (lf 5302214727) (lf 7315742765) (lf 94568469331996))) (node (node (node (lf 106507) (lf 8412670155297269645356) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 8781623044573571514400) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118211661586583) (lf 1711431637323710524)) (node (node (lf 1220629) (lf 136353133035596) (lf 1220629) (lf 1220629)) (lf 6644359235) (lf 1843421) (lf 3391803)) (node (node (lf 1302559) (lf 9150639019429028773972) (lf 1302559) (lf 1302559)) (lf 14564270279) (lf 56631493189671) (lf 3219847)) (node (node (lf 126456052375714) (lf 7674701295563557027852) (lf 126456052375714) (lf 126456052375714)) (lf 8781650092566125297862) (lf 7449960527) (lf 126454307012636))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 7969849217236121141290) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66526963769431) (lf 3449251)) (node (node (lf 100615985488019) (lf 126459138850916) (lf 100615985488019) (lf 100615985488019)) (lf 55531042054213) (lf 15101321423) (lf 3375437)) (node (node (lf 14966579355) (lf 720660610626617370) (lf 14966579355) (lf 14966579355)) (lf 15772262603) (lf 135805726941383) (lf 327691)) (node (node (lf 129204361715875) (lf 7010528441314304147476) (lf 129204361715875) (lf 129204361715875)) (lf 15101206733) (lf 1941713) (lf 8634040082585348653084)))) (node (node (node (node (lf 1597587) (lf 1008918473160097832) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 6272613645666841002010) (lf 792728653582860428) (lf 792728653582860428)) (lf 1728659) (lf 991351)) (node (node (lf 927837191354318986) (lf 125356808634426) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11584834534455804051498) (lf 7969885257028256448574) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 136903762043081) (lf 3326235)) (node (node (lf 10671595675) (lf 9150639012831959007304) (lf 10671595675) (lf 10671595675)) (lf 7822338331541218279556) (lf 9445746397715736690848) (lf 3514795)) (node (node (lf 11476967587) (lf 5903651734897633214476) (lf 11476967587) (lf 11476967587)) (lf 130305886871693) (lf 130307900137643) (lf 15301959780))) (node (node (node (lf 13221666949) (lf 128654404042796) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 7969786161343779700768) (lf 11879702699) (lf 11879702699)) (lf 990910679573102740) (lf 2039929)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 105015911309487) (lf 122060556353738) (lf 3309867)) (node (node (lf 85837127663780156267462668) (lf 9150639015030982262860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1035945575462789314) (lf 1876069) (lf 3482023)) (node (node (lf 125905692565637) (lf 828755799320117260) (lf 125905692565637) (lf 125905692565637)) (lf 7449731143) (lf 1941739) (lf 8486276978811053899804))) (node (node (node (lf 1155211) (lf 8634103141776224976940) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 7231979450987862016036) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061571270) (lf 17181802716)) (node (node (lf 117108525670547) (lf 126458065109076) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 15101305045) (lf 3350935)) (node (node (lf 6375612447) (lf 8634103164865969160278) (lf 6375612447) (lf 6375612447)) (lf 1646789) (lf 13208400242012121219110) (lf 3441021)) (node (node (lf 162730942472230) (lf 7674737324360576057356) (lf 162730942472230) (lf 162730942472230)) (lf 101553310987325458780586000) (lf 13503516619794991923246) (lf 8486403079600620503068))) (node (node (node (lf 112711552966797) (lf 9150485880549023481910) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 7231979457584931782704) (lf 101717107859607) (lf 101717107859607)) (lf 8120901719) (lf 3178765)) (node (node (lf 117658348609682) (lf 136354877866086) (lf 117658348609682) (lf 117658348609682)) (lf 55531042021381) (lf 1008928926440472734) (lf 3178833)) (node (node (lf 1318945) (lf 5903624713299868942348) (lf 1318945) (lf 1318945)) (lf 1679437) (lf 15504023753) (lf 12214255627)) (node (node (lf 8633859947400709554314) (lf 7231979442191768993812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 123709085524113) (lf 17248690353) (lf 11543085096))))) (node (node (node (node (node (lf 286739) (lf 900822184887795752) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 828750302432985110) (lf 26941055131685) (lf 26941055131685)) (lf 5704933395) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 8412670160794827784246) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974287311014) (lf 8191327243009885143088) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 5973385289) (lf 3211535)) (node (node (lf 5972877333) (lf 7896161336625625464904) (lf 5972877333) (lf 5972877333)) (lf 125907840311491) (lf 53332287299617) (lf 3424597)) (node (node (lf 123705863954589) (lf 828743704692031500) (lf 123705863954589) (lf 123705863954589)) (lf 42336231399437) (lf 1876169) (lf 13690830859))) (node (node (node (lf 2483134469) (lf 9150404810258172526636) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7674611231267590848538) (lf 1433647) (lf 1433647)) (lf 102762974726248130400632852) (lf 974935)) (node (node (lf 3288604689) (lf 7896107285733515526202) (lf 3288604689) (lf 3288604689)) (node (lf 12752216218) (lf 8781623061066245931070) (lf 12752216218) (lf 12752216218)) (lf 1008925627905638600) (lf 3522845)) (node (node (lf 12550660251) (lf 8634031101774372962380) (lf 12550660251) (lf 12550660251)) (lf 56630687899719) (lf 7181492323) (lf 3506533)) (node (node (lf 1017906985415508131) (lf 7305604284502109274124) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 8707854107422429315212) (lf 1071986469458690250) (lf 16643981323))) (node (node (node (lf 1179780) (lf 7896125292435443646508) (lf 1179780) (lf 1179780)) (node (lf 12819226795) (lf 936849888300892192) (lf 12819226795) (lf 12819226795)) (lf 52232641372183) (lf 17249018041)) (node (node (lf 10134659219) (lf 136352864600136) (lf 10134659219) (lf 10134659219)) (lf 105015844126878) (lf 1810525) (lf 3178801)) (node (node (lf 88521223348365) (lf 9150548947436481200212) (lf 88521223348365) (lf 88521223348365)) (lf 48933166964805) (lf 13134604257418382180388) (lf 3408249)) (node (node (lf 88858040197222780681601030) (lf 7969786150348663422988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16040730831) (lf 1941709) (lf 8264979100320919928860))) (node (node (node (lf 42334217805837) (lf 112162400469046) (lf 42334217805837) (lf 42334217805837)) (node (lf 1507476) (lf 8781623046772594769956) (lf 1507476) (lf 1507476)) (lf 9076798001593970114710) (lf 2105593)) (node (node (lf 14295408773) (lf 126458199326806) (lf 14295408773) (lf 14295408773)) (lf 15235375299) (lf 14832738461) (lf 3227975)) (node (node (lf 6375858207) (lf 8634103170363527299168) (lf 6375858207) (lf 6375858207)) (lf 12175202411205714526218) (lf 16040911047) (lf 3383707)) (node (node (lf 90068884532267569981440010) (lf 8781650055176219508748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123709085573325) (lf 131407411994831) (lf 8486421093999130017820)))) (node (node (node (node (lf 1204357) (lf 15033172008) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 7010528442413815775254) (lf 33538393350181) (lf 33538393350181)) (lf 1745107) (lf 2023635)) (node (node (lf 1695889) (lf 9150548930943806783542) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 936853188446388286) (lf 16711622839) (lf 16711622839)) (lf 8120967257) (lf 3326223)) (node (node (lf 153937533648916) (lf 9150539933640156676168) (lf 153937533648916) (lf 153937533648916)) (lf 112713432342661) (lf 123710025179297) (lf 3490135)) (node (node (lf 123156108132508) (lf 7453151215494289850380) (lf 123156108132508) (lf 123156108132508)) (lf 100344827939109294114947140) (lf 59930564976683) (lf 14228217940))) (node (node (node (lf 1220741) (lf 109962706092076) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 909828290133966874) (lf 7449485359) (lf 7449485359)) (lf 119311307530437) (lf 7986667575)) (node (node (lf 10805715085) (lf 9150485882748046737466) (lf 10805715085) (lf 10805715085)) (lf 4094124077) (lf 1117015867454554312) (lf 3227943)) (node (node (lf 18143888236565) (lf 8412724216084984234060) (lf 18143888236565) (lf 18143888236565)) (lf 98531217821735768159698950) (lf 15369789603) (lf 3359083)) (node (node (lf 55528088969221) (lf 8781343810401557757964) (lf 55528088969221) (lf 55528088969221)) (lf 5436465223) (lf 1941613) (lf 918820090991149084))) (node (node (node (lf 1638544) (lf 9150503889449974857772) (lf 1638544) (lf 1638544)) (node (lf 16040583343) (lf 7969876233336327274528) (lf 16040583343) (lf 16040583343)) (lf 122610110881943) (lf 893021)) (node (node (lf 14161207443) (lf 125358016593996) (lf 14161207443) (lf 14161207443)) (lf 4765294659) (lf 6241820749) (lf 3424567)) (node (node (lf 990879889489084556) (lf 9150593983432754987092) (lf 990879889489084556) (lf 990879889489084556)) (lf 13490512069) (lf 15369543845) (lf 3506553)) (node (node (lf 127005875298467) (lf 7231979437793722482700) (lf 127005875298467) (lf 127005875298467)) (lf 14966972615) (lf 15906480301) (lf 117658213859356))) (node (node (node (lf 112709673787525) (lf 125356540198966) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 7674701309857208188966) (lf 1499191) (lf 1499191)) (lf 66526426882133) (lf 3227907)) (node (node (lf 3691241495) (lf 126458870415456) (lf 3691241495) (lf 3691241495)) (lf 55530505150531) (lf 6510338079) (lf 3195211)) (node (node (lf 14966595743) (lf 9150639028225121796196) (lf 14966595743) (lf 14966595743)) (lf 129206509478091) (lf 131407143526599) (lf 3539327)) (node (node (lf 129204227498147) (lf 7969714097152671875092) (lf 129204227498147) (lf 129204227498147)) (lf 123709085556937) (lf 1958097) (lf 8486457122796149047324)))) (node (node (node (node (lf 1335435) (lf 16643981352) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 7305766419586253045782) (lf 97318390292621) (lf 97318390292621)) (lf 14430134467) (lf 958565)) (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (node (lf 33539064422427) (lf 7674728344649111994430) (lf 33539064422427) (lf 33539064422427)) (lf 136903762043093) (lf 3490073)) (node (node (lf 10404098780955983101962) (lf 9150548940839411433544) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 117111747289221) (lf 8302034753247350751392) (lf 3408225)) (node (node (lf 2885984291) (lf 8781316788803793485836) (lf 2885984291) (lf 2885984291)) (lf 114912724082885) (lf 13355929156955920744490) (lf 15033524320))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 828753601639006240) (lf 4228243495) (lf 4228243495)) (lf 990910679573217428) (lf 16577781975)) (node (node (lf 1450129) (lf 8265096210403906191418) (lf 1450129) (lf 1450129)) (lf 4228341815) (lf 14967005339) (lf 3457321)) (node (node (lf 85837127537679366701088780) (lf 8634103159368411021388) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 127008023044291) (lf 15772442819) (lf 3285391)) (node (node (lf 15369281699) (lf 7969732107153134878732) (lf 15369281699) (lf 15369281699)) (lf 6375989323) (lf 7315693645) (lf 7527046286976412385308))) (node (node (node (lf 221195) (lf 8486457131592242069548) (lf 221195) (lf 221195)) (node (lf 1369121227842879504) (lf 7969759141945038684196) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122609976533143) (lf 2105581)) (node (node (lf 5704425491) (lf 117661971955796) (lf 5704425491) (lf 5704425491)) (lf 13356277955) (lf 1810645) (lf 3440955)) (node (node (lf 2214846491) (lf 8412724221582542372950) (lf 2214846491) (lf 2214846491)) (lf 1646791) (lf 61029808136231) (lf 3375485)) (node (node (lf 126456052433063) (lf 7969849200743446724620) (lf 126456052433063) (lf 126456052433063)) (lf 1712209) (lf 7449960495) (lf 128653330300956))) (node (node (node (lf 95118293049477) (lf 7822320307239519846454) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 8191210146121038413866) (lf 105015777091751) (lf 105015777091751)) (lf 6510288983) (lf 3514795)) (node (node (lf 118209782145171) (lf 128658162139236) (lf 118209782145171) (lf 118209782145171)) (lf 55531042086981) (lf 15101321375) (lf 3391821)) (node (node (lf 12819095703) (lf 909815093511405600) (lf 12819095703) (lf 12819095703)) (lf 15772278987) (lf 135805726941351) (lf 109955994943499)) (node (node (lf 129205167055019) (lf 7010555462912068419604) (lf 129205167055019) (lf 129205167055019)) (lf 123709085556881) (lf 15906513073) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597603) (lf 1008922871206674472) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 7010483408616565243930) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1744981) (lf 8121147495)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051482) (lf 7674755366246876266558) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123709622493385) (lf 3391773)) (node (node (lf 102814874558611) (lf 7896161338824648720460) (lf 102814874558611) (lf 102814874558611)) (lf 8412634141899923931268) (lf 9445746396616225063072) (lf 3375461)) (node (node (lf 15235063971) (lf 6125012663782550487052) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898132676) (lf 131407411962059) (lf 15435874315))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 855785095008075808) (lf 11879702695) (lf 11879702695)) (lf 1761367) (lf 1693419988264583256)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 105015911309471) (lf 122060556353690) (lf 3391789)) (node (node (lf 85837127663781805736230924) (lf 8265105231896812109908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1035945575865450695) (lf 13134604257418382426180) (lf 3359091)) (node (node (lf 15369281669) (lf 7010528436916257636364) (lf 15369281669) (lf 15369281669)) (lf 7449862223) (lf 15906726117) (lf 9150359765465805717532))) (node (node (node (lf 1269899) (lf 9150611975841031946284) (lf 1269899) (lf 1269899)) (node (lf 97318457409680) (lf 7305766427282834440228) (lf 97318457409680) (lf 97318457409680)) (lf 8191327264458147414166) (lf 7449862207)) (node (node (lf 14295408787) (lf 128657088397396) (lf 14295408787) (lf 14295408787)) (lf 13624729795) (lf 15101305037) (lf 3547567)) (node (node (lf 2080595991) (lf 8634112172065223917654) (lf 2080595991) (lf 2080595991)) (lf 14564335817) (lf 13208400238163494748198) (lf 3473789)) (node (node (lf 162730942472228) (lf 8191246158425383026700) (lf 162730942472228) (lf 162730942472228)) (lf 12396576851988690042896) (lf 16040943847) (lf 8633977032190565351452))) (node (node (node (lf 6346382602072256233604) (lf 7822338321638029361206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 7305766433879904206896) (lf 135802102669479) (lf 135802102669479)) (lf 53332287332425) (lf 3195149)) (node (node (lf 117659959222418) (lf 136355146301546) (lf 117659959222418) (lf 117659959222418)) (lf 97926090784102505085681668) (lf 1843297) (lf 3211601)) (node (node (lf 6509830175) (lf 6051198665889813790732) (lf 6509830175) (lf 6509830175)) (lf 44535388921925) (lf 2040039) (lf 12482723851)) (node (node (lf 8633913991695816810634) (lf 7305766418486741418004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 15101206673) (lf 1153052362329948336) (lf 1116987273641295912))))))
set_option maxRecDepth 524288 in
private def p21843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e12782c88e8703f431d82868d671acc195474180862da20e5c0430395117e22f84608ce30ec43384259845a096239ec05b16d91cee0228b3c8e732ac455745438c2e150a2a2c6170a89071e02181c680db015403641e580b2079208bc057022d046602b811886570114195406980aa01a2194c04506510cbe022832e865b011419641cd808607320e4c043039103ce02080f286cf016c1b3436980b60da2035c05500d510a630c8428885b1864216442b8c3210aa213c619084d079e02c81e686d7016c1b546418c2a1902322c6150c89109630c84248a8f185c2a3453f8c2e14fa2a0c6170a811cde3a587408d9f1d2c36746958e961a52391c74b0e451c763ad87588def1d6c37b46bf8eb61afa34fc75b0d3d19be3a1866e8dbf1d4c5b546d98dbe1b62362c6df0d891a9e36f86a68e371c7438d470f8e3a1c3a385c71d0e151bee38e86fa8d4b1c7435247358e7a1cd2396c73d0e591be639e86f88e4b1cf4392472f8ece1cba395c7670e551b7636e873a8e2b1b7438a47038dba1c0a389c7130e711aa639b86a88cdb1d5433646e18eaa1b82355c7550d5519563b186548ebf1d8432a47598eb219523abc7570ca91d763af86548ce71d7432a400b8ce6002a337c66f001519b6336800a95f7018457d408580ba0212041c05d01050dee031837a8407018410141fb80c207ea0fec06103f907fe03081fe958f0184563420180c20802040c05d010101fe02e807e8257017c0954ae185be2b8256bc0b915ad01260198048968b093c5a24b9f82d61ac25cec53700412e6e2f6865c973305ac07d4b978b9e087a5bec16b16f90f8637e83e0972b081c0d84b9382de143c0c64b9189fa2e3e20a84c2971b170c1104b8b8cb616b430884c48de71b743794b8987e20e7a05fc05f02ea02fa5c3c19b03812b2619a84628d731ae40f3468b80c22b22043c68b010d1cfe016873e970b00c456d4ae980622ba25c1c357009502fe05f8b81878a02725becb7d01f52dfe07e8b7d801e2b6a028c03300a12dc62b481d28d0b021c5b88684858b185416241cb8396021a305c4d30c152dee05f8b7696f31b94377c7550ddd2dde030823d01392dd612e809c96e708fc04e4b718ea61bf41ef468f8d1e021a5b7c431095d2db62c8836a96d71a140434b69965207225b3c0e5087519c628283e2839719c40e546db8e6e1b6a5b2c2b70efd2cbe0058087165e19b235ec7130d792cce0308b3295a714145694b6382f2113c07e46e38e861b8a5b0c0c716551bb636e86ec8d0f1a1c0434ad38762021c1f18ad30d092d7e058825e969f18545a74b5d8ed21b563ad86d496b700bc56d4b598e061b743414b3b80ba02c410d8b3a96af19045aac6550e8e1d6c3ac46b78e7a1ada5a9c08b0d9519de33b870a96a32bc42854b4f8c3a19023a4c74b0e911a3634680868e0b1d6c3824b4d816e1b2a5a5c3f50bfd2d2631384eb0cc90b2e0b982ca968f098415b829e968b0f1c04e4b37815a2cda591c08b01222c8a595c17716551ae60438b2f0d712d0e018856a968302e459fc361009d2cf60cc855703991abe3a186ae959700bc2b5473f815a011a348c041010e1a4407946d38ece1b4a33fc7550cfd182e305865515961cfa59dc03700fd2ce63aa86b88ce319c43574b3780ba00b403f46898d12021a373c7430dcd1ace35987130dd52b5e0188ad68d9700bc02346918d2219c63a1868884af021c34682570ce21b2a34dc7370d352cd6125828a8d331d5434c4b33833a080a598c0870d322cbe3aa86868d63031c07d46938d261cdc3584b2780c22c9a596c6710d651cc63ad8730965709e407d4b298d66021c338868c964f091c0ff4b2586b60132363c255010e1b1c3a98684964700d403f4b2184962c7e0cd81d2957b18743318abb0c7d0b1630e8abc85870b1404b82c28da30c2c27184348cf319e43684b1d8346184a33bc6770e9d2c6e26681810a152c6603983a8962f187c31f47658e8a19ee33d8765162b18743324b0982f62c241634b138c6a0a3c3264b1195c60082587c19d006e0702586c6290cc92c2e20684e501ca10da366c7670d992c2604d84fc960f1c143ad8716960b136432e4b0388e60c9c5544b0189ce171c32e47418e82182a383c74b0e0d1a5e33b869695ff02ec12f46758cea1b3c13a470d8ece1c3257ec6130036007429d4afb848a07f257cc5c115ef13641ba839e95eb18fc579c50915e31d243a5871895df1864236840508492bb60ce82aa95d70a9c1558061033a091c0fe445388ae114c0694ae9816e011a2b5c3630099158e19d85630ad6184a573c09500412b9632a87230e961d72571c19f0c25117e31b845f07920cea570c3c906712b7e1e9809c95bb137c1d24adb816a011a024c0b506b6012256cc0c701d1064e26f83a8831f064c045818e95af0d840254ad586ba012a569c7530df91196232860f08bd2b460df81b700412b3e4cc810913ad2b36273865c95971d9c3ab4ac9849207fa563c1a103f52b1630a86410a822b0e3a387218eb61c82361c6550d861cf43af4ac189be19721f5c3eb07fa027255fc6150c3a15e42e88abd8c82198c55dc74515731d9c3b246438c2a188423e8642956f18542458644956b1854311864295671044209802095632ac423a8479117d2ac645e848b11c52abe47588f308e6231a31fc6150c7d) (ReplayFast.packedGroup 6 0x318e31f8c630e89347e29285b10a813476308860d08c5346e291853e9a33138c60b4d178c8a14942d88cd89a2b18743304d1386ea169a688c5cf00fa0ea2687c4e516cd343616983669a17135c32e4d098992142a65dc5b919751a4e202842481e7073434980f29a0f085412f4d0589b61972681c1bb04c934061b1804e8577056c15d4cff84561d0267ec2a7040533ee22880fc99f30b3c1a3832899ef065467ac2390391337e0168cde964b00cc5924cf3875a0dfc378c36705fe1b8c3784cf195ce0cea677c3d1067533b604c808f032133ae047808d0bd533a620b8ce785ce184a672c2310399338e0a28c5499c313641b68bd099bf02b40254cdd879a167c173837a99b7074c00b809c99b31d1c390853e99af103466ac63b0c25144e2db851299a700bc0264cd18a4a14fa289c2f30a7d144620785110a2612fc0a08c36999f0bd461744218c0e10842a24c5d89923172666c65b029e053401a808299970dd41d34cc98df61c9a663c63b08b9331606f826a9987173c03e8220998300e40424cbf8ba6157250fc4d101b2287a65ec4d9074932ee0d685468c9b126c3264ca389be328a65cc5bd00c6018402f85ad0c22130a65bc70b084932d627383a4996713a42604cb18ba2198a651c5c7194532be26d8cad80c6017c260413180ba01842e681309957127c21a4ca98cb60882653c05d00be13940728150959318dc5644ca589ba124c60b4095812a0244031805f187a13f42604ca380c601741fa83a4994314942a04c9f8ce632763a486449937018c02f84d71365287e2028471084d26ce20784c28ac3158430947518eba1c9429f41318376088a097c12f026104ce3118750825f04bc4f68133136519d633a876a826304c450f475184ea18fc33cc6790ea130f6031805f171d2d5633b84268c9b18cc32647378e6e1daa4f5cc3d0849269630a8b54826327ac09a89a4825f04bc0988988993309140d081d2992f08fc58f4c958c06181c2244c938b6a174c38e8769191932460d28612991f184c0d282aa955b155c1964a5386f6136462b42e188aa0b841a049d386fe0e2c4e94a5194a62ab42828a5094a714042838a52991b18943314c8b847a0854644c19d03f5321e2928ac4990b2b0c320433186620082641c41517fd3206292854498ff31dc04e805f055531f61c1837f13151cce3838732989f313c161816d1862062a63dc6f300152cc61158b3098f302340c84c7780c2091c04e4c75807e0082639c53318e318e43094c6f80ea08820f2c229032e081c0f24c6d8136023c0e98011009531ae22683cf067d31261e48c4898d3165415a8c6783c20a9255dc2b7156a2aec3324c6589ce01f40a94c6395721982630c5230a81317e202846b084d1cae395871e98bb10142358b49084e1c1c3b54c5b89ba197262cc4dd0869315e20a84be98ab03240954c538d3e1c5a628c40f0da1313e0b68c4d848e0b22625c5bd0cb9312616f833a988f172432e4c45881e10d2621c7230e650c9661e842c86370c6c00983249883199c32e4c3f8166020a61ec70b0ebd30ee334865c987303642164c3789ae103c21b4c358e8e2d3a5f1c5b117c530ce0f88c3182460aaa617c7050e4214fc3038424985b103c21d4c2b837609aa614c4d900fa309e09181509837136430e852b06ea12f460d85a6984b18ec2334c238c760a22610c40d0871307e27584750a15307633583fb0a3d306e2e884e90cc130663ae87350b2d305e2068436982b1d1c3224c1387de2be2608c3150aa1303e0f882aa981b13a425f4c0b89aa3026335865c980f14ac2d34c0589b20dd425e4c0389b62ffa1c8c3910b2e1cbc37a4c018e0a13ac38b850897ff048c25f4bdf97be1c625fec70b17f71d3c31f4bf9848e0b1a37fc6e10dfd2fde3a3863e97eb1c5c38c87050e92109c302863e97e714bc296802097e31204213842501aa0bac0a983a902fa0f5c2864bef881e12f25bac25b16e906260c4818701392fb605d818a97d703941354be983e216a25aacb550c7d2f9e0f882a497cb06740fe4be380b601645ee4be18e921cca5efc7490c7d2f7629285968597091c15182ca97b70174057809c97b313642614bd78072020233fc67f0dc92e060b780bd17010aee11682ba97ab14c42d34bd3805a02025e8c4f9082a12f25e7c171019a04aa28ec5cf074d145e28e86590a2d2f3605b8ad580662b525e5c17101f52f262a7831f06460d6426b8436978f105426a84f3097905060648169028204aa5e2c0a500520e2c03640d18256034425e4bc3816e2cfa1afc35f009d2f060bd84fc973b14e45ce4575887e13c22b7c56f0aea184a5dfc53b0c252ef602e815097770b8c17086128d73016411982990d712ee626f839e976f0f3c1a04bb582f203ea5d9c5fb0cb92ec62e085ac8187030c0998116974316f45d04baf9656003c02342c182ee090413c82c08bfb025c0c545f78bfa17dc32e4bad85560b1a5d5c5c904452b7e0bd8ade9753125420686d0974f141c1ee4ba5859e0ca25d1c5e101392d160bb8b4495bf093c56f4ba18a5616b25b6c5bd0b592dae1c5806a96d30d740264b3d89c610da558c64b05212abe1e183388beb17e42fa865c8ecf023404582c68ec7007c18f476195c607023adc031008d0f8636f83e08eb30b3c19547558b86087a3a9cae50a890b6e16e82db0c25)) (q (ReplayFast.packedGroup 6 0x10a617584289c370f2c1bd457985560a9c123857897fb18845fe8aee9c330f5c27485089c1b06747064e0b829a054405780828af315e40fe8011003e0c726c6c52918e135d62748de08633139c2e5807906312246448847f10f910a66958428929b14bc6fc494b858a252c2e9894c92db25b446c4aa99906105427d86130c763134155496d891622ea4b5c885090a21ea48cc91912da256c4b583270ba62aa2252c4a5129e36344aa4909878a0db41cf4907879613f2239c9091aea241c2394d838992360a484c9091c32382a484c93f129e11e44844e1988de12144884e1580be005c6fc4e0b923211b44ad4473928e11cc4874b6796ce13942078d670246130c1e58e0a9c0f12b421a4b6796ce13947034b6789ca38542068b669c2f383c153816d029938562c384e5095a039421e42a980be01841544a858a0a2a12552ca4d154614145524bbd80be2ef2709c63f0c4618844354e118322053a707c14d02a202bc0c84e0d847a07f2446c6210c462232705c3151c130b641bd4c698a4e174c6348c8c9c0f17146204e0582f60a9a701c4eb08ea318a430ccd910c138062758b1a9bff133426587e89bfb03ec2334c5398a604fa6fdc6390a6a184a6fcc2ab054e091c0fe4df787b214226facac30c7d37ce16c8df1807a0c7a6f7c8f3099a1f6264fc615193d37b631b86129bb316c46ec4deb857a0a923fbc7f7099613343f2492f925e233426987d0925f132c26687ca8fef24bc26987f69607135c2078857807e00ec21d484190a6210442b8b0310a115e62bc81fc95e72bcc3224c858b6232146684b178b622c5c6e34de98b721c726f3ccd1196f32dc3934b1989ce2c626f2c7470e0a360a2bcc52f0af1378e23f82f5084937862e986250cc1377e17b8c2e9bbb06b45624ddb87e23442674c63b19d137662da88389b97137c6e54cff99fe26026d9cdb30e4d375e267875c9bab148c6e9c61f1589363e153863f056a363c3a24dd18c720a2a6e7c415198d27ae30c89ea9abb35745ee4dcd80ca04fa28dc3f50a35372e1fa8514999318dc19a845c8a8b0e4c664854499cf187c32042e585ca339a6e4c46f0902255a6e2c5b11b89371e29385d30b2521763918d58909b21742dc85b71099217642e85bb126d37162da85b31095370e20184268d871b0c10946fb80ce1d7c37d83929b8315442c3831c8fc337046e187e109961faa6e1c4cd09a624826e0c4cf099213443f14dbf806e02026dec8c909a61f326ddc3c10a2936e62d985b1127136de69c8db5958619126d9c70b085936c66178c1485cf0b9c29d4daf883a04a425f4dad87820dea6d5c5b719b136a616f83c906f5369e5518a9d068a2a626d2c5250b62368e5728540973f2e7c2324da183021f4a5efcbdf0a15367e0a085189b3b091c6cdc173058d36661868d1087e70fcc04e4bdd8b622f726cbc6030c7d2fc627387470e9e1c1438d8bf09b2b1c2c3934d939af61daa399c733084d241e23a848b120d364620c86129b1f2ae45a44d8d921e254c58189469b131f646c487d49b17106407b8c249b13174c55e4d878bea0ea26c2c5b111d9360e240842c9b03025c0c84d7f95e219123b2c7650c7d166629385d30b31160e275850a8af306742a843398af2160c19c4d7d87de128c28a476d807e0ea2331c7350eda198a6bdc749169d35e60b4809c86330c641d44d778e3a30d258bcbe1162d306630b8c189aeb11fc240846b122d2c0e2e98b02983316c42928c18957718a455d4bc9807e2f2260dc5c118351ae60b086b880d3029c0344d73816a013a679c2d119e535662d88d588dff170c37f406d804e01b26b8c1630231332e26c8cca8a2313742884aad877a2ab25b5c0a516d519c6054867084b3029c12c473d87721cf239dc2350e7532ae26e8caa9adb136c6b64d6789ae359a6a5c3ad1a9501ae012806a9a23139c6884c818b62320262fc4c918bd320e26d8c82979703345e54baf816e2eba5c1c0b71705301e2df8c068c9b19a43264ac7848a2b1a6b7cd6b1ade020a5ffc37b003e0b945ff82009adf004400981fd01360dea6b6c123098135ae046808f03fa007c1bd4d6987a6092404e4d678246354a5cfccc7173d359624a84349ac7127c2078c589ac306b42dc8c6083af08fc0eb4d5f833607526aecbe10c7d33960cc8ce49ab7225c15887cc9ab30bdc6404d5789ba10da49dc95305ee24ea5e9c0ad17a535560ce81c09aa7103c25f4d5182ea31526a7c61305b6353629a802098c718746314d4b85a20dfc1b345678ace33ba57dc1a115f5352605a8d009a8f03345954d458b8214dc1b985a684bf02ec0c5819104be350e2708d418cd6311a37fc1f1043d1b8601c807e82bf0d2c1c58029014a0ebc167815f19f21b9437386e10e020bfc24183dc82bf0d2c1c58029014a11c423b82ff0dfe0f72062c057018a057c5974d3f88e211dc23e894e9a7b02dc6804d3b809e01340478013067134e62db853e99b3187c2918cd90c8134de2db8ac499eb155c67a4069826a01a267fc19519fd2fee13782ca8e1f172c5664069842201a2224c62108921c3c5fd406b826a02840354d358c2210ea699c4af095a138c206843a80db08440364d318cd6146a697c4030c2534b60ca81c69a5719dc3224d298c4218fa693c1990e8134963b28b4e99ff076467f4d2382460a9a690c5590aae) (q (ReplayFast.packedGroup 6 0x14ac2e28c070b5a06747254e5b855e2d1a72cc371073d395e1bc8c068e871d0c1424e559c9209aa728c4db083a04847288e539c36130a728c4db190612fc1bd812115cd21f608e84be90f721dc43d848110f933c616b8cf0914b122c4524e4f8516393606786129c9716b42f181fa9c93036c0104e4381320cea71cc415190538be12681d2976717145d94de78996379a70ac8a3056e21d26f3c3d90a19364e09084c29b1f23c42e988ee90e3318c6928871056e363a438c8730ba621c26c7c8a10ba6227a136c0e504d9299e2438a669abb18ec6c84d1589d22bea4b6c07d19692246448888a88ff25b446388e108fe23ca4b6c96d090a120445f4ccd807a0b6c18e4149829219723b5c897056e21a2367c6cf0ed530ee2708c3a9967032c3094ca182de13f228ec4e70a39320e26d84bc98ff136c62046b983321ae25ffc071029d2ed620e84be95f7364c68a4a6794ce2382243c489090d2a2630e8c84922f187430b8c85084635da48ac4891229121e23e88d688f711ec2438471122d299e23888ea93cb122423e8850922b11f44a2490d921a12142378914921b243423c8944921f22ec23c88d688f7251c23d890e92d3118c5da845c92cf22f4078886492cb21cc07888e89277078449d49498246130a49dc3650b2d2446046808b05910fb61f683ff18fd164e2928592895738e4255485981ca38aa426c61d194112ae255884d11be10a43358b0111a6133c717484d996612ae21484ab0e6713cc641470989e6145227bca8913ca084453344ab903e129442688ff02460aac27b8c4d11c2048c15382ab048e37e40088aeb1c2a099413d894f080612ac26788d4895710a427081231c1619ac06a81e1084e1ccc38485d30e6a2f741b28d6d09ea24440c4851f0956160449d8de689ef10a4270809909ee2ffc6b6484d824610a42708c3b15d63334153481f8b8e10a41fbc66b09c219721f3c3f707ce0272214cd5d1292207c6c7842902460aac57d8df9034a0a9c15a884d12d218744b388590b6a18fc3a387450e622ae4634866512ca13a46018d6d1906183c55f858115c1385e272843692af11f44ab4949903e10a46c7884d12d212244a44dc98a4e16526c7cd8f024610547214d8f9c2e39246ae84c9103e10a46e48941024618746c74e499aba39226e4cdc908ea2502724ce17103e10a447284751c5e236a723c6370c2635362998d4c9713171c1858b88903f38e440f4e459bf600826aec40f0246390c718481f9aba23c470b861d1aba391440f88538912214a40fcddd0912207a722ce171967187409184db054e0aac15a81e11965390e57582a7129e38ec13d82649c83103460b843b092a38fe01f831f003e070270bce391c2d32862d881ad1941377629285b11bb938f605486848ecb18743b24db59b6a150264ecb49193a1daa659c63f0e8e1d143988ab917ba2c541b28cb29c77048c64184fb189938c620789b29abb38e470b8e311ab938e6072826b1c6f048c5754c878c3a06a46434e35892a305a719c03f0ec138c626484811c5f187409182a715d60ad413580d50c7e1d1c3a287051572109c7178b149abb385c46f81230556078415382b50c3a34bc26d81230982123c1b28d5c9c53171c1d44e17909a23cc7188e33109a048c26d82a715d6385c15a826501aa09ec4a784151c5138ce718884d02460a9c5758c4d056a09ac70280d5190638a2718c84d11c138be274840318051cce57582ab04d6078406a873296ab2d543224e2d815608bc36345798c2e15e2650c63f15863282715c29104cd379614882649b2b36546ac444b820a112a6e2c497182d369607282669ad7139c5b34c8f85d60e9a399c73315512e060b682a68cc7198c5544b678b8e3102554c5250b29253e6478df8909b21344a749b389b6048c60184c31c0a241a4a7c12305562bac6b582651c0a0a3c626494d95ca33424a5c6c50e512136091884d15d621761478264909b199c26d865d09b6048c1538c4d1c0a05b4260839d029d210605a81528abb07142ae43f381ca054a1f2c3e507e51c3e2158d9519a1191e2728123136515e642e8672894b371442644738c2e3692214cb67024610a423982a715d60ad413285790e1e191c4a7857b129511ce091894d16ce0a9c5758265094a15e438785cb0aa2191c1868aa908e512960918aeb04d6099415382ab03c237e400f82b5085225345b385790e1e172c2a88647061a2dbc554857b0bda0cf425286450e8a2ae44208b491289210632287470e6221045c08d2f89d234925c0c5b509b613041b285970a4e2372488cc3f1702053a214cde5024625341538aeb0af2172c2a8830d08522aa4488442982462bac13285790e1e37e4323826b129a172c2a8830d16de0a9c00f8de5155215ec2f6833d0522246413d8d2f085124462438471122115e65b381230af135be04784fc9ad7136c2608bff1ade35ac04c8e109bcb2d9c091857902460a9c575826504d603546f2894d0e1e191c15a8123155238a662e88ea9bcb048c4a68b6715d615e413580d5090213242e5855105d63794322442984d6154406a84288af317142c385789c4f105c56840ff819e03fa712c4170c25388e1b282eb073d38861478266999b09941478ccc9c3f03840df826a980311fc6008aee9c3b382c01c8150999b3134045816d199931361558c4d054d) (ReplayFast.packedGroup 6 0x3afe46c84cd0f9937d66fa8c109d7b085c12082ab02e6027275dceb903da0a9275cc02102520a9a3e3c4cb09a61f1a75bc1f11d6b04a41554ba180c2018c5d04eb383e21bfc758c22301620202757c2b3099a1c72561cac30a851c2624c87089d5b13a460241c9845607224a6c5b112993aae2e185310b513aa60f881f903811576316855c9d4f01c41124ea5835a347a6a8cbd91aa212f2751cc2f17ed3a860f682aa8ec700443b14e9f89c60c5421a4d5d9aba008274ec3751ad919e615b862314ae19e45a74e058b6e36c26c3c1751c09295e0e28d86805b00b452b4e9b994a13742498e99807a10d2356c2b704c20a72183c531060d06c635686ab03613a5e06480cb097d3a56272843a9acb10346b24bb987ea2ee24b0c5df17a9254e4b0847112a53a4e0ad80a90d1d02f628a80bd0a313a4630c84d10e393a3e0b982a301a13a360ad8764834306845b84e0987823822743c00f1d0d0a7e130829e9d1705d40954e8982f204024d0c05900ae26824eec3b3077a2772743c01d063d3a1602c82290d8f081c363435f81720d7a59dcb3b042e069a122c1a1048a0742741c08d008d383e707816b02992a160668a849d030f2416f83409cff13ac73ec1810f9d2e9e1a48ba69cf70efc1d985089cef195c10f4e7186ea2f626ddc1770201327627a8dbb097930e62448cd08cef19dc6944b5588ea3272429c4d118711cde202846f16a9198630f85d30cc1199639b86648e23039461b4699891e214a278c4f1022e1a643884e6d89c60ea2735c3790979399620c84629cc70ac438e4e5d8c2a0ac42698d769c9700fc45b496f88de320c32246758c5219d4586493d92de16dc49e4e2583ee07a42144e1f81560f7a708c3af088633e26f4c061048a02726e0c3b505a60ca26a9c4d71aa536462988be89b1f132c38e4d8784c209ca6c0c6d505392b965728d389afb13242408bde99a313444d24ccd87e22be2665c5b10e421cc46308aa90352078410f4c838e8e1c143494be98b862fa2034c4df1af90096012806898c7136c73843078b7a0c1a28ec07d0a39164e2d885929293136c4a44aa98b622aa25c4c4e3171130462d88cd08147172c608406d814601b2622c5c1199513de26a84f6976b136c5da43a389ae31121d0c3a30cb60e82600c03116212ef630b8de8976700bc0254b9b8352151a532c05f00ba2992593c05d00c60e9a577c05f00c6130a552c0f708c6397c2304a8781ee0a2a53cc4c9180129ce13d861280e701cc1d24a57815a020a448c4db112115de2bb86129123320c2618bd102ea027243dc87b112106460c88cdf0b8a06ec11285fb1a09278e2fb83a4938f02346c049c18042047c15349218c76389218ec223044a096c101420d82a6053c06d820c83230c742e283f708fe064248cc48f1241243e2f18e6d0bfd21c6487846f090a22f227bc4f318ad06460c885c507ed06460c8831d89b6337c0728309177a2fac7388ad086130c24208843a860f177c2d441918af60642105c6371b21064626d8cdf0b8a06446c3820a841b017c010420b99be0834183883f032210a426d85c50416399c32e85ed0639082e21485c50aa214bc4384191860e083441f89c10852136c66f85c50a9e2e6c2a48a7318920e5c1b684af04ca2ecc10584f7164e07fc148808d012e39bc0c8891909fa278c55249c18b8a337c26d820d060e20fc214854f0a92271c438c2010cba17ec257820a863b23fc46388fd114623cc46a85d303c60f642fa8a78860f136c66f85c50a561974183831d0aa217b472e806313810c7618384db19be0c741ba8870863b387c18e82d91cba392a183cb6b19be136c70f89b70b8a19742958a57150e0c1c5774b6b80be01841554aef863a0b642f68c06950f15442f689c094af387c29585c5004207e45cd85a8938f171473148718b8a39da106ccd319be136c2e2820d14ae153c1d381b70a9606fc2bd89c7177a05440a9816910e233b471384fd150d21c60db81bf085221c42748a87950e00747284a8795a2106c6414a57841a136c66f85c514ae29ce2fa83a494af17142bd84db041a2e6c4e38e6b19be387c257826b04ca0a4452b85510a5a2dac02f8a65811202447084a5781aa19143a3870505d63334307863b190613a46318d8f1b06295a106c4db19be17141068a590a9e361a52cccd304d5295e57788df11ba174c27b49e38cbe278a106ccdf09b608346698b8502a50836031820d0a5a387c5b548b780c622da4e3c4db0b8a19742f68c0706ea14ac2e284db0cba17b42d48061180e337c10689c19ce2395c568420d9c3e08324dbc11f01b60542106c5c51cca3702105c20b14e6271c1068a588417082c10382111381082e4db820b14ad278e53289e304222a1a577c833105e20d45778e799066132441b4e77980e17bc1d24e758992132c4644e7381760642738c0db024205425dac121176939be20a8cd49cdb08f412185a89cd7136c5d94e698066013272ac4af05222a42542c17101f9296e53d89c90422296a51eca8514792dae2e28e551b8100a60148b6a9ccf067410048b785b20082452c8a51152121445b48a589022292732c2d90aa1392e60385c50a56392c731c011003e37024b5c28b050e05dc07e487b92d6122c43d4e2799aa35747134e618496074a483c9070985397e1e7833a9cab14bc70f8e549cbb)))) (q (q (ReplayFast.packedGroup 6 0x1b9c380867082b7262c4c682cf075e01140318343031a05541e585f1132e01244be80b70aca2dcc5bb82411302260c4c4855702b63b2c119400d87a205541218565001a2e0a062c18d008601244be8363164a262c0628345132a1ddc56940c5809225f41bf898f0796018c0aa80c5130a02dc5b985f11302155c4cb40c58aa6065c5a1897f03b22604027804d011a03120cbc04912fa0f740cb81a10aa601244be837f131e0ebc0c68045040e08a44c1824d132e155c64c8980849b168c67542078796018c1d7818d008a055404e82071302155c4cb82491d0a260a103c1551bd209344c1899700b2081c716422980b21b1a0f2c04912fa029c1ee8229032f2d0c4bf418d815207920aac15504e105c61a28ba482ab0a0c4c8819712f205c44bd805702aa06344c0804302d625f40548177131208dc0bc899506862b4a1a0c10903c90a0e1b082718116013a11acc9104050796024897c831b07944ee818c83cb065c4bc41c78d7a26220cbc04912fa022c084804f06c6264a0c6c09703ca07420b6c3d10681059601582cf01520ebc02287010e061b9c7088cf9065625e421f84410aa6265464c8179130601640cb82350cde1a3c06082830205031600881d28093071c4c6816d132e09c40b689971a92264c02483af0bde2642024c0b515aa262c0c6898102da265c0d0804919f203143758979165a2df41378164838f0d5c6b9416582ca06540e381d904e317c44c24165970a25fa079c1091325001e14c811880070594020827100021a2434886af000e0732000c001000603ca141c15902b625e4141898886a30d444c84ad78972263a37ec58d04051bbe018897f03b23b7c4c246e586ae013a359c3570ada31b419d46ab801a018c044898f00960d844c8835706fe26322b2c0b70139143e4bd8293025508ce02c82330d1112c61158231130a2dec4c144a785b631d21bfc2cb06fd0f760aa815902ae25e44bd844f019a03f21bfc0a9008a0eb402d83dd130a06841bf87010d1205740ac8157132a25e44bd80cd1dce0f8e5b1899287bb0f744ca8bcd18fa262c05b80a9075a34f40238993001e2e9c38086e71b82384421f897902f203f21eecbcd18fa02a41d6850507ba1c043738dc1088234f44c9437f8dce370421f837f02b2055c4bc8a8512f50dfe0d0804500b60eb405486870dde1b7c37e837f01523b9c4c9437f964a352c4c5422998d6154c2b68cfe8343089c114822b045e260c4c081a1132d0b2e1a2825f931600cc1a1804c83cb066c13540c5831a260411580b5008a352456a899313160b3c5c28adb009e25fc0118361032a07644c883af0156384406286e50dd625ec3558b2d038e09bc13889890aca0b2c4c1418d82da265c126856903a6004456d416d8ba206344bc816d03ca26120b6cbcd13160ef40248d49132633e43758b2d016a2ba4027804712fe00440b6823f0b02074a0b6c9810472155c0ca81cd04e22624120816d04bd079605a8047016a2b544c58049077a004c018897f094e26046a4804f13260d0c1b08cf913221b9437380ab16721c041ef83e306fa0dfc280899502de0f2c70d8de90b1a07944c144a783b20cbc2ab86eb165a33da0c6c0b5031a2cfc4c8418d932e02d40b5818d130a2b6c00684430136097a221cb7316ee26043598982831b265c1de8049016a2b544c582cf15ae0ca4373870107ae05ac6a480ab1c3e264c1f1837f09fe14040c68995097212c40a84049887e01244bc816b16fd012621f80b50886111c4c9899500920d8c2878b93094e2e662728c2c95af0d241a289930092262a4eec27d130d1bd610a826a8d7b09dc4c3405185a60b444c6898b069e0142196c0591a4d08260ec897f000a2b5c4c840058aae0ef40558b43170a264c4be8ee706921c04373832b065a0b4c0028441131e08244ca4397872e382216ac58d0bb90b362ee837d0b1a0dea104c157097225ea002c2d3131e0b3c4c58005059a08bc05583af008a1a3c34686850e061b7435e837d07c608242ee85530aae260416a8995096a2f244bf81e51932260a16ac0ab07c614043388993009225f2104c4cb05a60b3c16a800501560ebc02289710b660e4c37a86f90e5e1d742cb820904ad1cee39d897d173203344bd816113122444627473b82ae2f2c4bd46b39dbe0d0c5e6898b06ae0d844c689dd0aae0b3c3598bcd131602dc02c82390086155c39d83bd059e09bc5be897d130e2ebc4c4804f06860d841958ec913213be622b8b958cbe2652197c557059e0ef41974565832e2e522b0c5650ac13bde1328267007603a277ac8ed0902236a779c86f056e2272778c821056e20a2777c86d056e226a776c833106e120441f4eeb88b6184a774c63b08c121f626d887c940b139c1cf437f86fe28141c3899086ff0e2c1bf898e9dcf0ebc283834907c53b96155817305493b8e04a809c9dc302e45d94edf816e013a620c4d51881249626884d312493b762068dec9db7101423784269daf172c76b4ed981b2109a62dc66b18b53b5e2718315164d3b561888d64975701740308baa9aaf127c6ab4ed380ba01845c64b8b80c6018402f8b8b01293b462e78acc9d9f024c0488b6b058d3b36031806116d93b2e373832a9d931bb47494ec78b92310269ac4e3062a34d40514ec58b66134c38e4df58c4237d2761c01d08362f64760ce8b0979) (q (ReplayFast.packedGroup 6 0x55c4ca897b08ae26341bf8ad6819f01244be8155019e261405b86ab022e04640808997132a0f2c2214117809225f44c7837f022e2632080c4e9019e26145e6898b009225f4355810107ae001c0aa8119132e05841ab845117060b7c4c985170d660d2c40c86ef130105860678985179a262c05b804912fa05940274119879a090c2b24007800e08ca08bc0cf130a02dc37240cf819e26341ab804f1a76013404784550026158a067c0cf131600ce0198b68820301244be80070a0a141c1f18994819f0ebc0d0804912fa06340038345059e04045b189950a0a033a080c2cf068a01244be83af034206344c98507019f261c022804912fa001c0aa80fd01f62cac21f826f13120ca437486e70d521b6c34481850576015c096850e819b0ebc1a2875880a30d8c024897d06fe263c1d78d3d009e2c940268087130a0234047898b0022004c37586e7045e0d140e987130e02387c2a982cc800b26340288981000a09aa028c36300a21b243738087875e013c592804d011a262c0088345059e074c2a9832a80a301244be82591312261c13b8ab0809714ac2a84007800e25e4007804912fa04242b58992801310740694007800e003c7414007802a0554004809d000e26244c3827912210026003898903a2260402180cd12f6015c0e380c1001e00544b8808f075604040048983019e01444c68119132e2d141e983cd132226544c7816305960b4c04386890d1e1a6c37386f31ae2045c0258dc106d60d9c14b829b0aaa15640b64119841226144c382ab058101460e88981020200244c183ab011e010c066897b00ae071c1e783c907a226544c7899702c61a3c37980510e79033e06680cf023226341e783c90989046608c899103a226040808009130606641d58043019a25ec02b81c7018225c40b0899707a60f344ca898f02c60b2c16980870d121a3c3a0869b0dce1bcc2aa85591ae2045c6e0836b06ce0a5c14d816d888a163c305416183320eac066897b038e003c67a85570d6a0cb437681630096265416983cb131d0466080800913060eac0478007131207444c080cd12f6071c00a83c3168a0f144c68997132a155c0b1832c820306344c8804912fa029c5e189848013001c4c48009130e09e439d4009875607444c08043019a25ec02b81c7001e021c34686890d1e1a6c59687130dce1bcc080899702320f244c685570096002467a8209130a0b5400d86f503f9012e1d5808f00950466066897b00ae071c1d581d11302010c043869b0d1e1bcc08089970d121b9c04780c1001e006c4c7811904060a4c6b88995079e26342ab82d300970cac1a1804a8233263c1d58057038e010c34786f30b1a301c1d5801d001e0dac1b482d305a20df44c6898b069a0c7a080c3ab0182006c1e883d3079a26344ca898f1ae20b4c113400783a2260402180cd12f6015c0e380c100360ad40b081010396073434d800707560f441e983cd0d1e26344ca898f0de635c4169829902320daa003c101019e158400a8155013a073434d8101039603344bd8161056a07444c080cf0182007400d823102da263c11c8cfd000e260a0b6c01d020205b40f3898d039603344bd8057038e05840e889810086033c00a8155013a08c434786f305a617ac2c6836a82db04040e580cd12f6015c0e3816103a22604021801d019e00540aa809d04621a3c37981cd0d360ad4060801b132a097c4c78d710532260c67e85a10b1a184c1b582d3131a116c0b6425f92f608e4126c37b09b212fa11cc0430b1a168c35c8982846308c44ca83bb076e26344c7816d049a3baa118c15503ce26341d7899104620ed44c7423187f20ffc66e861308b213f20f3c45702d9073608081cb019a25ec0b081d11302010c02b80cf038e007404381cd132a079c1d783ad131a263c22b856f1d01079e08080cd12f6058402b81c703a2260402181cb010e00540aa83ab013a02e44c841cd87620eec4c6856f06a233ba0e5c01502aa027c0c6809d078e2642080c01502aa265c080809f031a02744c883c5172904662c68cfd130504064cb80cd12f605840e889810086015c0e3810102321a2437381cb087e3be44c6832f04be2ab20e5cb95023200745db898d130e3a240e889810aae010c066897b00ae071c0b0868d165a0ad4067800f003609bc1408ce5039a072c3098983032a082467e897f130a14ac7548c8a823303341df83bd077226544c6898f08a63a02080c155023218dc31c81008233265c066897b02c20ad40e889810086015c06781c70182006c309853119fa260c0cc82990462079c2c8898f047204640434239819a007400a815507560efc1d983bd06f626544c8898d07ca114c557423181821aec08cc69b023107464ee81d0844f0dac14986fc83a3006c0e841c78462089c00d81d1046208e44cb823b038d08e6118822700362dc211bc5710aed08c64c0822b130a055400a82270aca260411b8989044e05541638239132e0f344c783d3132a09c44c88231130608ac4c282371312030414982a312f635c434e86f31a962f344c542718472265c0aa83c7096109361e6859f14a508ce0aa80fc845308a400f801104660d5c19d4233811e0ccc0254229803e0d5c19e420782ba2b4a0cbc9810ad232620b2c98d0686065c2a9855713020d8c64b899312fe05943384197931a0b3c1d783430656) (ReplayFast.packedGroup 6 0xe8a349c07d0b9e089228dc5b70a3519de237867709a21a4a48cc5b70a462b9248bc4a91491243e75482a4921309c43088c048d2711bc34948b1903222460fc82aa911f0fa41fc8ee29117134406c8eda910703ac612405f80be35e23e2c233033616043e2487d8c2e18644a8485f956610ea427c9211ab9206620e841b00411f160188e8303a51f0e0638b5301f902f626a8669082a18cc27980bd08c11d6628f816f0a291d060ac83cd17d10ffe1ff85fe8e7b170c29c81ef0b511cee0f88b8c8e3318545ab467f82e219fc5e2471580c235a2389caf91c323012238c71308e212244474713910611f4445470f881e10740744701989a0b0a37ec3010ad11bee1da8b791b81082626782f71b660822370c3a50dc20e7a37ac6f5127216ec42f46f58b7216dc42741a783de14e40d346f38c2e2532246c48d02251bbe43785b710cd1bae16b8e5e8dd3008429c8cd68c5f34ac31746e583d616aa0b5c0f701a502f628c816b01791b7e2f48bd48d8f1b1c3e146db8c762cd461146c7856e1f0235ec40d18b102f605e818b0a311a36249868d19491aee45884cd0f891ae655c8c8c8d1f105434746b39d7e134426487d08d57122448c46a991ba174c46f469d9b0a23c2347c68f09791a6e27985588d2327e451f8105142515562aa88f0871b0e3409f468f882a315c5e7845e889f113c5e78c568d1b13dc2798d9e8d133b042614671856e2d22331c2b71619114e26b845288b716dc22d43df8c4a0f7a317c4c91bc518b61b88ec28c57135464e456b803615aa255c53d0955182e24f8c50876b0ed46864171875e05c22fec5cf160916fe10c8b0e8b3f171c5dc40698cd201a214cc4d717dd051e0a382988b1f16f44b0457980aa26822bbc40d1d3515d62d889168ae3172418e456f8b62198a2b6c5b70af115162db8544867318c419c456b801e39422b4c4d91cb1159e2de890e88f721c423d456589b224222b1c0af17ad157e01d8b108abb00e416c839b063d15663358dca8aab06043eb451b89960bdc2408ea28a27123c6bf8b1a8663122c19887170e321c843a48d970a250c9e31783270a4607142af450f8c5a295a262cb511a5112c62728d6488d707140ee444b880a188424084c90c7e35f43a387450e0a1c342258eda85bb137416e445d8e42148429f445b899e377a22cc6151aed114e1d1839717dd1116291855c8887134406c8736888319ac26f851a8363103c5818760804f07640ca8211004e06c21f1c74301f50f862d885b910790f7e2938cbe87bb057474643d191220ddc04e83c989f621f21e3c4db0246382a1e2c5310a6a080a1e1c5bb1d5d0ef62c38190876f14a46f643b388c6031c4b443ad83f2069a1d5c1231bf10e1e144828b0496000a16ec40d182e10d401e831f003a0b7416b845d08c605e466b80fa809716fc025437f856e20b21b5c41518090da61d783de86cf14843018cb10b510446020811086a3123c32243418ba6372219fc4751a510cf6235816086672e745b64331899637da197c40f06ea354421d432d9dd2331c07b8330865718ac64a855e86531ed415787c2864b0acc41b42e38c320c9216ac011003603a2166c08d0bf90b2e1c58387153d0b1e26c83a8829b053c01a814c858300ec01b815085770bdc38742ad98e6391214dc5c91a1506865f981bb03410a660578081806a020214bc41d08362b42141c66b189509c62e08d1284bf007c0fd82010492351212cc4811349090e29c81168473006c00781c0846700c402642318b8607c4111422f8b8e19ac56042298bbe3642113c5e31745082617b8d3883fb06e40f3c0e104d50796322810d0d2e1d3a0eacd3f03aa1224247893e83ab34fc4ad8d3f0906251a0e8c09703a507362068e9e83970acc2dd86fa838f0acc2dd806709a61b0a0d0c5cd0aa10666234871081e30adc13080f108fa04ca0cbc1e304c20adc157829c831b396c15b8115181a1d920c2c60f02db039474a826b05d62e6a0b2c2eb1bb5058e2728e0682c3101417b84cf0849056e18584ac82b3170c0f885ac82af00840aac53903f2045a08cc0e7160609aa08bc375176104060dc80e704d503ce32c8657073e0e9c066c0b300fd03162e7896c810f0a1414382ad0c762a12028c3b102ce1b7a024c399187e004c6d6400d8b822f52003c4750902235a002c23d1a0d000e58e81d2800300044cb8003131a0d5c2b380130099000e0008997001a26140d08b4113220634024897d000e25e40ac8041075e04244c983631cd22d0c4c5897f068a000c34486e7010e03344c081d90189000e02c8777130607640cb4001801a2614024897d000e25e400080f3131a2d044c88051130208240024001968226441d9800d130a06840c6804912fa001c4bc815906ae033c4c0810100b2016c02b8983131e25ec5708c49087e154c000800317f62622080c357168226441d9800d130a001c4bc8101132a0d040f2899282032d044c8818d0766001c4bc8041001a26140d0804912fa0564347871506ae14141f08101131e15d45704101968226447348c7c819f0d5c2b686b318da08a4171833f12420752006c04912fa1aac00680cf132d00365a08991009225f40aa800d023226341bf898e819f3b7c5e6898b16822644024897d06ae26340b2837f132a056c4c74007800e2d044c84007800e01244be80cf02ba))) (q (ReplayFast.packedGroup 6 0x30b65fd8caa97272e4c4184c17987a10547234c1596d6353a606c4690a3e0752499c4d10f9d1ec66ff87b109a624ca5fdc31306061f245598d56887b10d421e84110f91255e4ab889c97af370c3094b5791ca3b6c46d495785621f4a1d9c4dd076524ae2478956924f13945eb49258fe6134c495491f836e2b4a442c47d123d104e0728beb1d2a06fc209445389e62f1c2298b5706f518ae24f83a318a2103c3158b7d06060dea3f7c48f11091f9e3f789250fcd1fa649387f1099e1fa2493c4d109a6249a5fbc49518411d2e0b9874a85930a9477282c882370a9c152811b1c4a02725f9c1271b0e13025f7cd8718992fa647684c911b52216244888497af039471a47ef924a1fba5bbcb770fa52f563ea82b310752f260948df8978713941d9c637066a125420683b31c692ef626788ce97730f2420a8bb51bf925ee4bd826a976f25ec1334baf88962262431c863055e20825d2cdbd09a2133c3e54ba38f8213444344b9988961f3a5cac833112e065c46f4b93912a065c4694b8587c2376447b47eb89121faa3d8cdff0ff11ebe3d884d10f5d2e0e46784d30fa52dfe3978c6896732ce410f44378a523b72209c1b715650c2627280e506122fac21b841315a1240e269890296fb2aec61b4b7b8b6a16ec4814b79907223dc0cb889c96ef0acc41c4b7385661ff25b8c819024a2f625b6c479090a25025b4c2c31de62a42217c54d085d2d5e56d851683a732640e94b51996603a25a2c07507492cfe01b803b02a52a9620c8aa492df2acc21a493585d625ba40dc8190979201e5e38da9100d0ff65ad851f07fa1b2a3d8c81b09a61ec23d7c4cf0f5d08fe296893483a7074c11f821e9633001c471846f11b10c6618c8b19008d2a9631d8aa4885f10bc3094b399b7e088249bcad10a5a389a49ac52f0f9122ce2b284fc90970fe41f4809c8b2b129449a884b126e174c2938c690b2a078c4594b3588fa12244a04b2d891211f44a147e7899e1f9a595c839055e227244fc83b055e227a58ec5b71b1d0ca619482b1056620a2560c01f0026070255ecd5307962aea1e4c41507912aee20784d70d1203242614ab58c2212f24b3c08b1add244e207861292172acc63848ad802206e413580350ae122a615e88a89157049c15f82a691530afc04e403f807e00f413548a795d62b4a452ca85054d1f2607387c8911f13f40ba84c290f72b041534879922611bc485487799da0dea2b9c6110ae6119a415ce99086d112e275844a900f13cc6e747c981be0082004c121001115ae2078dfb1d2a0c4c1858303004231c4298856a80a308b4028476590320ab236bc0c705151b4e727896a8d7b1f2426988b88d37105c723468f819203a2346c2b506cd19d648184d30fbd14660fe8c0f023e2ac2288c1231a4625f427bc17b189913c607688c688cb06e4010445f85d60b7e24986bc82670acc5de40ed81da04cc432845f05be123c45f445f90ca2c7433584dd05be11a4449826108be13a433a868d12cd117e26e866b0a32144428a42df953e19143a2868f112504ce076813305be11fc2348a9f11261f2422f88bb10e2134422c85b70d3622e222fc90b08de244c3b28b471af61b5a16fc13301da21dc23782de877f16dc22c413381da04cc58e82c31ca904ce0998864853f137c28f41338c462a7c58e86450e8e1d1436a86cd112609845a38275022a13dc4b340ef86f2169a076c85910ca2c7423280ed08fe22fc55d8b5509d2117c45e40ed88ca2c7443286d309fe098409688bb091203c455a8abb157a04cc0778747077e03b436a84f1053d1d9608a84f68da713843358c47111d119658e886511561b4c45288a90eca2d5427488a708bf136c19bc41518ae38e42578bcb08ca117c19b8c488da713843358623189622b4623882b1bba201a347c2b715721b4c58684e9053e04546a942df88d221ec43c84d509ee13cc5e3868f179e0b7c23245e9891221da2f3c5e70bd2027258ec865056e224a588cc9104012c3e30b8750960b06b46ea4ae58e3e1cbc5544ae1881a391a21dc43b04d6104c20881b90366008254fca9f11252b6e047809903152b5e61f851e9237246c23e8912920311f44804ad5950a383a447c88f11252b4e16a826a95832a141444ab1973a2fa2557c7c9056620ba556cd810e8d2a7e15887c894af06a468f427984f236ea068c0d1098127762e38b048a37133c17b851b0c06181465b8d38934b116c5fb48af89122642452c8a5115d26861b2858e932f163c2c549958b9e01f411149938dda37024c8c45b1829263e033813c911f0abc4174157862e055a0fbce71024e0dd426c85bd0b3e2be41fc888f044e07dc2d5406f9ce204a460283750b7a0a8c19985ab15be0fe40378cbc931b07e41524085810a330401a843a93170f4c5c8498589b6048c4c28c0301c222c24c4c1a901aa09aa4c3c8191cd600824c2c26b02463a741608c0f1c15055e18f8e710252055a4c1cb9d0c2525f60fe897c93030bdc45d497f8b822c124becc31180607b440c41938b8e064a4bdc0e11c91017e03e869304b609742738c6502a2017c1f4836d018925e606380fc92e3393407e42ff859e0bfa4b6c0e5173125863908b9a92b70ad469140ef81de059c099495189120364104494d89aa0a0a4a3c66b09aa311a49fc4d7185924e632c85fe898b11d4262492185d6) (q (ReplayFast.packedGroup 6 0x322c76287d0841f24846424131826218f40dd8de4826304c407884890c46236c2d8820e84eb0b7c5d4830308a5096663488c2826330fc09841398f9e04e43e9413181e2123c24488d901e2123c248847d0c46238c45f813104b223b2098c1bb062204c212ccba9119a16cc107c5251a1a2b120c6c63d1bc905964718ed5117d04e622f8c8481e3083c4398165041e0b1c311863f0e9e1a5c3a387050daa1f5c41e8139114203c446f84d101b2109c201825909aa063212cc7d701b20962078c275041e04e445082c7107a05943eb86230c7e1d1c36a863d052211044e680f0888309d4311863f041e05941638747107a1f5c3a786970c7a0a4430a855511e2063c1e18a4911a6044c18a858701aa34ca13ac20f058e20f40b287d7102a315c311863f0e8e1c1439088f7170a32ec0d68cff0a820bac478860704ea0b7c46f84d11db109d61078139114203c607888e88273083c0b282c718ae188c31f87470d3e18f4148826504ce2bac06a811504ea11043eb855511e2133409c4275841e20540b282c718ae188c31f87470c7a0a44133826500762bac06480e9035220f43eb87450d9a1c8447b8b851aaa32ec67f8541054a0bac4788609056a0b7c4b28274858f0594311863f0e8e1c1434f820f0c7a0a443eb84f7189e144446f84d101b210b41758d0311ee116c17a88d3118a172411783f10aaa373416345118c46144431f44f7841e188c31f874702ca1e9431e829104ca099c0dd81b911ee1f0446f845b11a6136427b47c1841e188c31f81650c7a0a44288c2670e9e1a5c06a85c918b609662aa811283272dac28841658c46083c31e829102ca064c6d288df0c7a0ef431f874711ee2e1412c845b0b8e234a0c9cc6b1c6e09920b2c20f0c7a05941de88f682cb083c31e829102ca172410786230c7e1d1c38286d50c7a0a4412c864f0b6e234c03e885911be1f042128bf105d6064c47847c18f4a101447483c919c214445ba88a1198609b60f086ac84b3369446f825907ee23c20b2c6230c7e1d1c32886531b4a237c22d8ccf185e234c0b288c4841f083c13688410f82323440088210b6a33fc436884d10de327c2e28c5b17452106136820f1002208431e884d077a21ba136c20f04da1f0431e82910b92340c43785251082316c4348951045e219a420c20f0c7a0a4413687c110da063c0c08d35149106466cc819084db083c31e829104da340c437426d8a4a16c431e82910c8a36d43a381a90e421cc4135826d1822035443482eb041233f23fec23314b111ae0278cdf19a62102220c5c518b611aa107c6230c7e1d1c382874f0d2e18f4148898f16d2340c51b820f0e9a1cb448f89fb088216d431e82910ffa188c31f87470daa11ac6688b94888320bc41984d101b2222c2168113106a0bc40be84f3088220c24fdc63d0522263c5b48a371a06083c2e28c5a939b124c16f81cd19822e4c03389cc923f1eb448f857b0fa9247e0e283de8ffb0ca4235c91f04ca099c5bc8df8841f188c31f874d0d6e1d1c31e8291031e1ff467a84af149215ec107818111b2036466989fa841f188c3e887b50f9a1f542da81c508d6096410781da99eb18f41488cf50c4618fc3a387fd031e1d3c38d874d0d6e344c2da82b319fe34ac4978c9e9a57028c0d4857b03b607144774d13906e20bc0c08a491bce20c45a180a299eb188c31f87470e8a2ae4398863d0f6a16d42bd8d8919ea1b1a3fec6150f5a203c67287fc96f306fc3474b69931e18f40c88a378b0e263e311863d0522344c31f87470daa2da46958a3716f2188c31f87470d3e0994133822f15d6035408a8b770fa620e45c1898f119d28de6898b69146d34ae6898b691a5534d65a182649a57251c51bc6230c7a18fc3a786970522063c4c288ed1022099413380d5091a23042c088f51abe071451b4d298bea349e68888b701892da6311863d1a2618fc3a386d516d22de471b8de496d317241fb8d130c7a0a44311863f0e8e1c142e48da51a4e204444e863d16d219e4257858111e9349e13383f701aa2fa471d8b569a1b18f46864d138c7a188c31f87470e42347c686c1a91bc9341e15b889499ff133464f4cfd8a3a219a67bc831055e225267acc690fa933b60d482eb0a3933962da8eae99bb376441a87cf18fa3abc76288e30c16232a051c0a31dae08fc69a4caf83c2084a34ec69d027d04c66628101026126166d088ec8a332dac28c45738c1a15ca076c63d01d925f665789848adb32bc4be451b8902146a1ffc66b07fd02f624d80bc882702a42b643f5994e104a184cca70611064e1fa8192984f136c613462d89b218b243ec61510f92fc62648bf0998f185c33942bb8b6e0aea0e5c4d3039509662648258997f017475e43d1882a0f42197c4d9065d32de1548eb89967170c7594cb188f237d25d3c4d91aa1254e59689528adb0ebc5d341a1899e15b2098c131034124ee1548eba8a3b265449d851c8d3b15542d88da10d39327624484911175325e41982af112d325623e8c7c991b1f04159882099170c943e84c7d906a0acc3e74c758fa20ac444d4c6d91e21f5c47484eb0a2531ae41e82af1141319641982b30f9931663e582b31061315e41e82b30fad315644a82b10f95313e45082b10fad30fe2e48c5a89ef03a400e80c91d2e13dc75d4abd95760dec04c8c55157930f677985b91de1) (ReplayFast.packedGroup 6 0x16dc3fd8b71077e131c3d787e90c3a37746a085e896e30efc26382830fc11fee3f0845888bb336454487fb169e18e43a3845d12252db62908aa696d3134c4c0475198b20e8462a46038f5a0ac45b983a11009114e30a84530c061d4255bc2f5156d17a62f484cf09a21eda487c1bb121d0eb629c83ac8d13103c34443b989ae0ee2098c4d702612d460078b50954b007455247098cd61c2243fc53710fd081e054820696a302445b8456b993615aa4c3ccad130d18be240862e8577133c15d40b1816232fa578c039139a24fa572c2f319610cde247833695bb361c27e4ad981b609aa4c0c9810e3122c60f381231162260a55dc2f70a8d1c261fd84d50e112ade2428bfc954f103c638481b916e206a1c3c0f7070d296601a8a589543135c09483b8953718441c34a9796fa30dc1d182d91579242e0f6890a82f305e46a947db892211f43ed49018922240201cccb3007208c254ac4d3072529d65cb85fb0bf9296645f8081040702341014a378c7a0ef24a8c58714b11f1e4a884890c06269223bc4771c011aee3e386ba86132fac18481b085b70b6c1da457180ba15c24acccd70a721f221f3c7b50a2620da00cc5c3173a018445f4017802e006429d429f87ce28dc5ed829e927b1cfc5748220846f08dc7174919989233bc2d543a1939a09aa10bc217074119be5728d1e876b2b8c5df42d385a631ec1da442f994e039421d8313060607360e6802084eb172413a40d781ae19ba1fac91910210c265f58309085e0fd248cc809101e146c40549079b7224f23f5c48f0fd5222e64d83a3120e30da28fc1ad11150fae1f5851e8a1f346c287871e900718442d347b985ee2462366c26503661ee2287c6cd0a1d158e11c8802866f11f44ac421d8c6e136c5dc8335066d062e3ec82b1114502ee0c580bb0ac6087251bc3e715b91d4e30b875285d30ba401049fb927e30dc1ac84ac93d709ac60781450461273665980350461263e73782e7178d0ba640c82e884bf2e7412f8020866700841bc833281df16a40308b9d01de008248dc63d0922246a461c0df01ce008416d88c2911322243e44955993625524c0c603111525f6066839e8ddf122446d46ad8dde1ab444e85b711290f462db85b9109101ce273837500e60f424b7cceb07fd25966f085d319961da23f2c0d90fc9258e2db85b910612296452883e92ab2e74489493992720e7a450c8a10fb124ce2e383f1123f0c2c736491d85d6304a484c4e90ba22422486c12317de25f2363c469095519de363876b10d619dc70a490786061f22218c431120d1d763ae883e824b049406949078fde0c82462c0e71125230e073896e9133341c43343479b4e0d1c54b834915290d1e1a3834b15351d7615788a28e4b048c26d842188360de426142e38eba0b8c4f587250841097e12f887e90d721ac15b889890ab148c2a1484590aa16dc2dc884485d30de417448bf9d62087a42ac8550b76248a452c2b30fb122860c088f291272acc6164591954229d42c88aa69117185c6d14689803a135c1bc868891130de455d48878c5a136404a8020910b1224442487f86e62ec21e5c3cb0b5521e648384be90e70ddc5e8435388c20d4c2334235843a08942e1823490db2eec231486584ca06cc5db484d881a343a420ccc501ce2b82105c20b0d371a6c010483d8a623b72412c263127d14be2e2852f0aa120862698132882310443e4826a902b0ab42c5480789c60e9a401cd550b5109e613c88a48b5316a42d580631739200601e8b50864300f419047f384320aaa236c90d12c62554236891c8fdf007400980e88f8303545eb4215842a38323dcc7c904cd1d66132826700762b6224cc499100d1bc61fd866b183a1d645f645e98f72134c42245959266235a2c9c7210e62304471185928afb250426887f28773103c09882d9098508f63498995047a08d2168cbdd15520b441dc86f082b730dc0ad893e8a23233417b88d889ef123c24488d888e3122c6f38af1156d117e11784a488a719043a48cc688571c84382853f0c0e10aa220c46f134910de030805d04450ece2928c8519da347a163c2f3130109d65d58b751d4e027212cccdf179a0892107cb6d10f107360d9826a832f15a456841919196116c46b4131881e394c6a940f1826203c424488df032203c42478491026223144788ba90766137416f88d311f63b541758dab11ed0646078847d026223a209cc61d041d04c609880f108d218f42488489027211c43f785e9032216c42c38886832313cc20a8cc9032e222209cc13901e2123c248847d026211a4435886504ea21b209cc0f109121244098863d02ca11c43f785e9027207342da85b3104a21fc1fd8190839b065c2be8888832f2d3c3a387311b8e0d945e34139826203c43f7861d110e350c4128ddd100504c60788489027204c43118c9d106616d432087470e8a1b543988ab9172a065c634857d11b9065e311883311b6377440541658c7a216209cc13901e2123c248847d0262188c234816509ba0b1c76a81cd105e2dec32087470e8a1b543988ab9032e224c21b8258858f161c45e4165906e05942da84c709ca322c38c413981e2123c248847d0262188c234863d0c2a19043a387450e421cc455c82c710b204e422082df05d630445bb88c11d8a2ea41d985948883337445e42c7917e238c5d48b0b119a))))) (q (q (q (ReplayFast.packedGroup 6 0x89c37243c38b8217cc372884a857707c4164415782ae07da068cc3d1a5e0342006c5310b8213641e182bb06ea18b436f800d022e07bc0108b510bce0f945a243d180f608921e1c4d9012a01ba1c6c4df05050d9e08b81e503de206215dc07b061e3112037c37502b22f9c308806e853b0dd42e0840f17520c2c14c8e7102ea22ca13fc6110a6e14e4389806f061e32da0f2c271180a174468a41db871a03c42e1827f003206a40f2861d05762d3c3a387450daa2ae40ed8ac50c120d9c16e81e118aa0a7435d898083b72d3c3a386d5003214f40f280f1071a0aec16285d10ca2076c6c88eab03c21ab20edcb4f0e9a1adc00c81e50352202443388d1038a076a1dfc2eb10a90e3600c81a903ca09fc62c8963125e260218dc4ef163507960f2838d01e200640d981a90b6e18745a78d370e8e1d1429087211572151c16e82eb06350e3613f8019035216dc6ea8b4f0e8e1c842a382f3125e26045ea8581155d079613f80f10b6e00640d487e11302079430e85b71a6e19043a387450e422ae42a382f705ba356a18dcecd111224fa16ec5c317ce07c4346427f928e09fa15dc1b9056a243c44c427f84fe03c44b18c5908b2131c141427f928e03c42de8c5b03cb16dc00c81a91baa07942c087e717aa0efa0f2c5b7003206a45a787470e420b1c2a3418d98c21ae438f401992a2006446780b183ca254400c80b1031a194c4ab8b7707421874320874515721d1c398870501e209ac06a8b6b11ee2d5c6348cc5020223d438782ac83cb254400c80b117061162058c18d016200644a8864f11ca23b4310847509d626145ef40b18c9e16bc328801912a2316c058419196ee11620c6c01912a21e745c1818d081a064407888f70b662d3c22c87470e8a255c5bb8731157233140808c69055a23d20c8c951003206343e98191130a23b423888c1092a11c44608615169e1d1c1e188390b86342c44585ed0e7906464a8863d081a1e74652857701be2e7466a8de4831b254400c8b8311b618740c680f10c761bbc322874704d61c1456980d50fde10b421387c105e2100c29d88c1066a12644c288ed17be07942748882831b00644a8818d12ae0e845bb418d92a200645c180b18c3a236c3e986ef01b230e431f85bb0e8e20e434f8705128e10b44c2838c80330f44329801918b209ac06a80b10f961bfc4658b4f0e9e1c6c2e480bb88ee316c46640b187a2006462a87510ca209ac5b588d3169e1d1c3a28731157231a446880b110822322058c61d190a0bd42c088b8803306341e8801904fe02ec6368191083e0aec058834305ba2dac13580e7198a194c328861d169e32143a3874505f61cc455c8c690636242c35e88ee8637117447342dd8ca6315c64a8c7d1916190c2928db705f6242a05dc27f01620aec5b583d1031a09ac0c880e70032127c26e88c5003e0b740f6893b11560e8c45f80bb057a195c1f542dd98ae325429289211b6d09fe05882bb16d60f440c6826b0322039c662801904ca180c4e68b9d18fa190c3a3872109ae103c48982ad04fe2f541d68d611126261c27483e681630aec5b583d1031a09ac0c880e7198a006431e895101620b742e488bf03da104440a42dd98ae2abc5728c7c81630aec5b583d1031a09ac0c880e7198a27345ce8aa701610aee1e8826b03220ca415d85c90f2e007c55e42bb8652039c2e18ab4832300641e8826b01aa18f416e831b14ce0e8432284af0e8e1d3c15d872103221c6c3e68c1108ee251c2884139892a0e8a058caaf17aa0bcc6d54019831a18ec1e8826b01621dcc3c1840d092a006409c80d50fae15544788513091e13a40f280eb06a51e5e52c831c803309ac0738cc5081a18ec4c18cd716d6006419447838ee602c41e8865109ee0b7418d864507421d1c3a284af0e62116c55c8c690b0223723b9c0b1031a18ec1e8826b0ca21dcc2068cc501ce0b7c175830319b21e0c3cb8c15151223ea3cbca89189d1e0e41e87a10ff51dce05883d1031a0b7418d83a109310aee17b82bb0c0a3212257c8df0f8e1f5a18dc8af18c90b764578d5a8163063431d83d104d618f44a880b105ba103466280e7063612bc5b58814895f2a7c63a8c4f091e0bcc68b431b93061e5c3c18773030211c216ec3d1031e194c32889510c7a0b1c18d8c9d095e36c452788d903021f32058c18d0c762544058849305b902c61e886530ca20b1c64e8db11ab63194058861d190a237a485c74515721d1c398847509d62d245798cf3056a319c5ee44418c42110237fc8cb0e6e232222ec5c91a9a242c45f43d188ba0f4449784588d7b18e46a6891288bb0f4435e818d08ba251c5a787470e421bfa3fdc95919491bfe4188809035a35842a08b6d11a10f4622e85b111a61fec2dc86bd031a117437f8b7116d609ac1d08cc501ce0f445ce851319ae13ac4234b718b5e1af44b1810104d62ad645f806103de22223fdc6bd09ba16bc60446bd8dfe1af422e88c9169e12243a786970fbb23340c087af81b2044a37fc45d0f951af64a686bd12a2251c25246bd974a1162058c23117ce1bfc05884d50e8213d41bb8ab48ceb06b4109445d88ba24bc1df445d831a1ebc3fd83bf0d7a2dac1358cc501ce2d3c3a3873109a616dc207845d055a0bac1798385195619d46e387dc8d7b134c2db8a9708ba127c17986bc8ff71ebc26e82828f5f) (q (ReplayFast.packedGroup 6 0x2035c06d018602840188b43008e177c045828100d61844737897080d71cfc5a08031008e030c050806d1686177c140808900d600cc170823306ae027c21f80f70c2630042a58ac1040a1b84085834713ad027e0368b43006610e439f8b410062011c04780c30142177c140808b011a0224119802304a61f040be80fd150a006c00e814b0c26152c0e08279013e0f142988561044232a432b85cf07d630341bd85910aa9027e0508031008e022c0368b430bbe03f406182810e7e2d0400d86130a9607040be8a85025e052c3e281c900660b8411983570046094c57e85c9171a16842d283ff127207ec04f87e280db2d0401980a10e7e334c1b1835700da098c371406d99a60d5c1b18b410066008c061826f0e7e01b411581d91a5a1ad435786ed0d92035c4eb89d113aa273c56783af19f210fc3e140d7814e084412a406d86ae0d8c5a080330046030c050873f01ae057c0b8817f071601b20bfca6f154609f40848a1882e32a64535810904fa2852036c0a700da1a0c027870308262a620afc17f159d035e5368a9d04fa042450b4029871600a4027cb5906d1008e0198171040e2d3405b8ae9009e011c011836100d72a8c0858a0080470b8405080c30bbe09f40e482ff032a010c011873f06ae01ac00089ff02be280a035c3d70216275c02a838b01ae1a0403542e19532042c4fe420782e21cfc4e28a7d1506042c4fb8cd30d9602e4540815f06ae29fa0b8c363164a0d7c39f8edf19a6013c0268a81138a29f44fb808b001e0e2c082806b14221a0407e8cfb0dce10fc0b88a7e82ff09f44dc40c381421f04148409f813e05fc0618a030a0e2802061c0430216275c5518a3115062a7402a80c3075e2cc2050c73f02fa2724050820706be2c945478a8b07162b2c34889f900d61a0c38182e1009e0134119808b016e003c52d884085c30d541b48a8c840f1cfc548810b021227e45098cd316a61ac43e186cb0c76023404780b701722a3c103835d0fdd081e1a1833508ae0b8400182068f831cfc3e088150172201c548810b13f21fec669480795961f045928a8b102a02e4547873f100e02dc52d817d011627243488841001e1624026484181fa33ec21f867f151920563e08047005e27e40858d011521081e53d89c914d22a4c02a8206900f00c402380b904661f0439f8b430ff70d5c01987ef952227245478a8b02be2a32103c0430456081a3f0ca15020a27f23e3c00113ee009c4f841c994e2042c4f94027832a009c0ec81c88f83192c38747b993e6041450646e394c2297c4da8a5d02be298a1a3c67f15390bfe531810b13e10b3e4f881051415035e3718a99068e2a7417f82cf01ad1e5e3ea818111dd1c3e1478589009e0134669808b001e03ec2efc5df020a042450145df93d2042c50d43a58bbe03c431c80e50a7a09ac0d880e504d606a465381b30e1e040455982eb1c2e11a43098521074905de0bb89788ee72dac15641ff885207fa1d2cac30c89017602e80630749177e0b2840f0a6231c2165c5310bbe09c20fdc2cb13a6275208ec19d0f06355401d80370ee6136c61382c1167e07ec08e8c788ee71dcc3c1c5870ff91dce33584e11896355401b803b184e399a3b6c2c11aa91d4630c8dd686d30d141b447158b121ff20b4c4d916cd05460a9816902a11c3e272843a84830a9412082c88a5b099c01d81b70a5a389a0e8c63504ce07440db82648dff18d4346c68d04ce037c14482648ddf183454d46e59932398415246e1940227f4000867f13fd14b6308852d070f18ec1c3802082d305a473946df8c762a1a36bc8d509a61f62369c84b1c51031e31c80c68d7b185c58e466f83de00820e7c1cf0cdd1a36346826703a206cc13246bb98be2c1c23b46b99016132440742e38c2e0b8a346c6b90d1a09a411c828992d62c8458f8289012e03f235cc26504ce038406d8b8712d501ce2e080728d5b143473f85088d1b0b540e8c1d11cc21b5c4b541d185120a1c0e889788cef3174473466f8c6a18443694179950a05e425742e9927e038c06e8b9d05d1190e30b84cf0f71180e07b86e8863f2cf418f84388bcf238426488f287870f0c4bf40cd806e03322bbc3d914f112be26b84ae8ac7324445f451f89c625f440344ef980a09c408b8e7112ce05d438a44af881e21e2168c1e305a1031e6e880c712d512660f7841082d710640b5445d96420a2a17ac2f505e62322229c4cf11b10dce068845309ce03c431e83731da217dc2f98ed31a8a11721b9c0d108a603c431e80c506e6018c22e44718bf63b42229c45301a203c427385f91895114e31e80d101e2170429e8acd1bca114c2f6856288bb0a44432445389ce01e43b643e78c222e740908e7087cb0f9c30883e48823136c5da898687cf0dd44a443e589ce0dd41388e9d02462fcc4c54367931a270213fc5d30cdd076e2dc851e81a318f407881db09b20dd465c858f07ca0fc41c6829d15f20bac18780d100de25fc1e1867706cd03460ed80f10b822be426c837505d61b8404581db01e20a7430e86410e9e1c6c3a387050d66034466c8bd508a503460ed80f10c7a0a74359837509b214f42dc8833106e3bb421280d1080609fc0f243e581e2076c1ba853d0c7a265a14ecc51093e0a721b3c3671a4a184475643c386ea136404a85c1082a33845c78c0502ea0f0c1d280751dc6) (ReplayFast.packedGroup 6 0x14b42948e26840f103457188c280732e8401c4023883a008a0fdc2f10aed07de272842e83eb2dac45841f3882e21b20f2c5cb0631076e2e38938837b16f463f41b5818637920cec5b10765065e31a866916260a3c24d887a82b722a45f34159881e24fc622832f028a39c207ec25b01f900e60ac803880eb0acc03a4157998a25a2092c5250ea502c61be80b08233128442c40f3888a1cac68d40a38b0a0ef203ac4d30b7619ca01fc0a3007e01d44ee866b0296136404a8119024a03cc1ba8371013e00840ab8ad10a5d055e33380f1114a03cc1b2866b023617e4714807f011a0b240f088f9183223fa092c03f13ba13640924119807e277426c8119024b055c01b812482af09ac01a81258bf238a208cc0a3007e01d44ee866b0296136404a80f306ea0dc404f8021036a01d44ee84d90cd602540a5803f01e60dd404f83710042028c0928ad302b6067c5f28a730549028e01f807513ba19ac0a584d9012a171c49f80a302ae0464455851f06e21f240928b370da5028e03a89dd09b219ac04a803f081e07dc04f85c7014617e40cb415793ba13643358095007e103c0fb866701e201d447f8de5035203c40a588a511f237bc239403f80ea2774335814b09b2025433382eb007e103c18a8305062e0c2c0ab809f033a0ab40de419d93ba00fc18a830b0cce162a092c1f31bd5027e00d8bc8807f277403a85f90b8e19ac0a5803f166e32f201fc9dd0cd60bac03a814b09b202543338375007e04946d7881b03b62bac0ce819f0a9e12ec152809f01e229cc77b41db89b202546d7881b02962b4a0dec0f1013d06d625d88a6824b0db425c8125082a13ec1ba84b9129e18ec626412597820a9a04fc8a511fe23e46f786f280eb17f433581db00ea136404a81bd17e6027c0f2807b024a12dc4478b75172e04a45b385c7036a06ec60b85f50dfa162a0f2c5fb013e01d426c85c70aca0fa404d81db0cd602540de807b024a12dc5b38b970a9e04a40da82c90dfa31cc2c541db80ea13643358095037a01ec092812917e6171c0f681e90432008442585690dfa0962092cbd91d42206203ac5c709b219741b6809f00c601d46c38b7480eb01d41b8809f0972018c2e3812515da1192092c2251cee01ec0f6802080eb0dd404f84b506e20db425c806309b2171c00d800f196e361c1558c7716ea07a403a82250da617f43358701178239bc31d80f702d615341da82630f8a374204fc4d9195a027c2b68124813f13646d78cad1ada130425e8611083606f403d893b00423a3c0ed821b1676027c13241db89b2130425e841b195a06f403d85c71b5e06d432e41bd89b22fcc2e38cbd13c603f4425412589b236bc2e3836d06e217f4092812716ea06d40dc83d0836b24ec01082a3036639da092c4d906e236bc2e382ab097e354c0f6860f0c2200840dc807b04d60894400812482ff0cd431b84670c22082a0adc26504ce2bac064817e82b314ac0ac81b5037a3adc1bc802080f320640f2407382b60dd42e08cbd018a01cc03c8b9d04be07d408b4005800a09020ecc52303b503fe5e58e8901fe12fa0e7c4df09c200620e4cc83067d05d670a8a3e80db02440ba806d004106562d1868a831b003c607807e82ff03a401d8264826b2e7c28b411b8d6605fc1de86b9026a046c47884c911bd04d60bf86b3077a04d42e383750b1e162c1f8835d15ed046e2f3811b0c3a37745f4417f82fe04d20aec635051e0994133803b02ba260c20a828882ff35ac35940bf80fa31140ad83750b9e09c439e85ab0c2218340f58e71017e129c11a417b9a460ad469284e90ad9046e09a86b31cf205ec03e8c63023606cc0b8417b81c206e402f411b8d6639e42638d2882172dac03e89b703fa046c69381b30216265208dc3e907f222a408d417188e21a4a0afc8191b2600820aec28f055a1d9460b81ce82b7048420e8e7082970f9421441359cea114c466412f8b8608943aa8077093104962fb8e28808b011402d82d2817f139c06280bf0979047608f89b70fe62b62085c1ed03f2207a07ec1e9044103d6094833281af170c1fb40d381ca249c0ad40cf85762f9c12785188187047418340a7881a180c77440a19c2a0dcc779409f849609dc16482c280db1844069406b83021334286404b82f631da01cc52b186607c402581170071013e31482730d9e2c32026c1bb12a1010e2e985b1031900ce2708282805316cc6e3402786fe209a012c5c51815008e07a812480031cfc05080c304de008c0538033168201b4035809f06c63404026808b001e00040828025136a27544e7899904fa2d8c67d89b913b22744021822b03b2033c0ae83bb068a1ddc594402580021cfc05080c3004601b4035809f06c60134009800f1a02023c0458b410066029c1378135004e013c13e80fd087e00945308a5d0052297a012c211004a1a0435780cf14de29b433f8a6a819f08ac0ec8d2c809f0284011806d00d61cfc061809f1a02022c0478363009a003c0098001020a009c5a08033014e1f841678a17143200941c5804e804f0d8c0678cfb06761ee41678553004d000639f80a10186008c036806b013e0d8c0268013001e3404047808b168200cc0538253000227c44fe8a0104220e2c5e2804f13fe033c19d85530f8e33ec3dc409f84de177c17f827d039208ac0ec8d2d0d5e1b2406b89d70216))) (q (ReplayFast.packedGroup 6 0x2c209ac5b908b102c61b980b08173187408d85b90e3102c62dc853d016237540d683f4816323bc46e851b11a1029e2dc80a7035a0acc22c84cd101d029e09682b30b7203444c08dd5169e133408d85b90e8e1c842a08521154e23ba052c0b1035202942db80a701720acc5b440b9814a1f4405881a90b6e375406884cb0a3626046328bd50c7206c2053c0b10352029406885b71baa029c3dd87bd0c3a132c28d86390e3206c463240a781a216dc05881a909a62604192861d169e146c69b874f18ca148438d8cd708ee31f2052c8390b760df43fb819080a3171c5a54041987e010407d818e808301841488041187e03ec03080a6808304d40ba80fb012201840288041118203444634041812237cc16f89b101f601841028041078202e42004041887e0104523405182ea26c409a80fb0122018421f8205148a075c5238383034601060208a43069219fc52484311481010652380a500aa07945208bc5069619f45248bb308a2113469e8911140e292c51d8a3f008201420f2c2d71be1075e09a80911dc1068e46080d1120905d607d8bd2826b018471540fb81ca01842728dc510b1029e45080d1130902665e384f3072e36a409a4093858605d2048c495012206cc445409184ca01846628139092a10341a689690c660a42044cea1004101b64888b3880c301b40308093011204e431d840d15c6125416d8ac901ee326c2534089846601b60488927012201b424a80610c76103426b843510560c0c07d8cd70112026429a8c150ae102260308ba9012618ec2068cd70b920222036c4951752024c030863b081a38d40368bf719ae385c32d8313033210dc5708088812309ac2e48cd7014e10dc04980910f9214d42c540a799ae024c04885330b15026620680fb0559024e6158cd70b9a06ec21b823e8123135c6e284970c76217464d8206811314ec1da80110ac501b61818bf680c3170c31d840d0202335441e85390a5614dc044826b00c2255407b816b00da12e4048828d012616ac7548bf88127093c0948d9a8123326411b85aa8113103466a85370a7220f408085c301be1f2457380890122024c21b8ecf19b6098c1f18c2280c3103466a85370a5620f408085c30c7609ac030801501ee362c05384950676246404c8ea919322fe41464061881a04042e1863b1306018476985f10b51066607b863b069e0d6c73240fb81f603dc31d8199069a39920ccc35901f7007407d80df064103ee20c80f70c7603ec36d86df076e000a07dc41901f6363455240fb851e00945b7403d848a075c10f400f801e066474387630079003e206800f12d100f607d8cf0801f106400e800f007a30820ccc40d1842118c375846081f7003c0098e4301f500f63098549063d00ae0c0848c805300a431e81d50346135423d8469169e1d1455c866b07f614542748de10b02254a014c27108d230dc01583a30772032401e8c9b00520c0c188802103ca24ac0cc80190366117c0c841e588d20e8c1758a89034700ac2348337122a12441d182590622068c23e895c83472d3c3a387210e220e8c61b803d19360c0c1dc80c900420c4417580190366117c5cd402b841e121a014c2550052083c13481a30052097c1078b4f0e8e1cc4390863d08f618741a181e506fa193c6428d1f0766096c40f802b10a20b4445a420f88d2083a138c49104b1097e0148469122a083e2488c5104b1079601482550346121423788bd07de083c18681e4841f083c20f8b34841f107c10789148053097c12a8885005209a60128b3480532d3c3a387310c3a18f423d8915190a0e1401485811659097e23487110345096623e88bc841f108c54441a388d218f40d1820f08da0e8c12c825f08f225743fa831509a624b212fc8c10fbe0c54481425988d218f40d1820f08da0e8c175864f0c3a2d3c3a387210a7e148423e8258841f068c234820f0c3a321417583a310e1083e0d1825504be0094107425f88d20e8c3ed84d312020c5448d41a388fa068a12dcb4f0e8e095423784c707de171c2c086a90b25068e12a864f0ca611a40d1825b0afa097c30e8b4f0e8e1cc41348575190a0bac2cf858106ca371c4a142698fea13444a2425f8c9e006464387e884b7009412a41a3993630dc20783a318a2068c01e82eb06060c4400c8aa10042157c0cf861b124a096632780d1190a2a9c66c895e84ab0954234863d0e72046c1d182eb081e30dc64d8c5106060c440d187b100322a843fb855f0c36321212ac1990235094e2078d5684972d0c669826884770bdc46e82eb12da0ac43ea423589ba2fec21e41cf839e3502112c5b70e42133c17b8224834f08bc1e141a3881e1b4454b40ef86ea223c60240c1969e1d1455c861d01820b7469b81a913d602c2060cb4f0e8e1af46ad80c10ba2380c57d82c511ae03bc3b581b3034e068c73740c1969e1d1c35e8d5b0b861cf407780c115f503be3c784e909d6235c26d8873079210445ba81b9025d030627f811b10162d3c3a7871b0e8e1af46ad84f71cf6225c2db858d0c3a1e343c58d2515e62f7c11d82b907b63a4c36e85dd1b56375417782fb035206ac59781e7018203ba115c721044b10ac4c485468443188431f874f0e36160c70184eb07ba176c2ec8e3d0a11086e2bf8219851e1bfa108c4e5081e191c601812304220b6470d8c0f1c390846614814a8417) (q (ReplayFast.packedGroup 6 0x197c4dc855713a103064ed89e11336111c43540af8226051406040838b3a31fa024c113009206540898049158e015c04181ff0402026c00f81a514a60ce43cf8e81015e02ce3ca84eb0f2102be51a8a210aae28ca041c0490226015c02a859d0b4a020c4d680b3015d020e024859d02262b1c041805700aa051c059899d029226ac28187948293015c02a864b134502ce1e0839901661624200414780ae0154333857f0b1205243cf8c49133e26bc2ab89a6810701242d2859d0226015c02a8083135202be33385ff0ace2d7a041c0490b4a167408986670f2a015c02a85050bfe159c5af8aff1339012602b80591456051c0de805900ae28b402487ab0ba6054a024c05700b215e40898049144e14142808a1d145202bc0ac8149073a020c009887682b3015c02c86491445051e02b80591456199c2bc811300ae01640a3859b029228743ca85050bde289a0a9c57f0f3d051e1e6857900ae01640248a270f2a141450e80af02920e74041801306f5044e2e48c7e8217136c71080db02b900b62708ec7005903b64dd89e70aae277a016cc3b0b12171c01640c19cce09aa016c02d018213846b98152818313842358669094613841fe407f828e2b5a01dc05500b20acc33a401d82f61dfa00ac0c10b16099c01d80151b4a1a3406088fd0c3a01bc0768d630c821d3c34b810b170e0074499807f16461d9c3a1410b9ac6369406a860f0536196421a84690f2e044a076c2671b4a030447e806f08660c0c18580ed003a1e8436640ed8cd60a0c315401d814a234200ac015003a1b3411c40c18cce2c4c2c4824a8163139c117810a813f07c407a8c0e80df027c03788e70c4e03040d481bb11ea02c446880ed11fa2d3c69b87450a4a2ae416e88fa81db027c06081bb00de0862058c09f018206ec03780b1043223f2058c09f018206ec47a80b1045e23ba060c09f10ba23f402688f50162073c477406f813e2dac03088dd018209ac42e88fd0c3a013424488f5134a02c4468817b11de01bc16a898e8183027c5b581a9037606cc0dc88f5109e1484060828f11fa18740588d3711de08bc46840c1813e06e45b581b3109e184437280610c760e1c145875905ca252204fc09f11de030447e828f10ba38840cb86350c9a05dc22e40c1813e23bc41d8813169e1d1c39080c111ea3a9447d822f0b7a0fdc46888210fa9030604f802511dd027e41d8b6b09fe030447e8b4f014e1d1c47a895101da239c71389370a56027a076c4ff014e23d44a881bf036e18545aa8e03056a17446918cb70faa395c67288fa81832dac147885d0182082c0e840c190ba388401d80d50c6a0a3c5c38761050e0ad40d884150cee2372058c4ff014e20ec06084eb0161030669282b51a46144c3ea40b191ce018446e851b007e2342020c53d0c7a034407883730162030427281590b6e03b4020840f02c60bac743876302ca13c40be84cb09160f6432287470e9e1bdc38d839502ea14320bec53d016218f407680c101a20dcc020840f02c605642db82eb19b223bc06083a501a103b60ac85b7014e034406080b101da210c1798cd9074a216a076c159014e0304058817d10460cc430e80ec82fb188c0768331105d03b627480d10a7a05f46b380ec82fb132c2db84e505e6122c1ec86410e8e1d3c37b871b072a379c0bac06502fa0fca0acc0a706e620c406880c101620dcc078853d0c7a010420781631d0e1d8c0b2815909e105960b0855d1c9608c20b0c1f10b862f9c607874b0b55056606883730182103c272853d0c7a01040588159095a20aa0acc0d10c7a02c406083730a7a01040788ca7081e058c0ac87631d0e170c45b8b9d0b4e174470188ca82b303041b9853d0c7a010444686410e9a1cb4494888102b20c9c40e415981a203041b983a51261030608d80b106e603c4053863d08fe03040ac88c910d222ec2db82c70c460f6466c863f11ba1d1c37b89a1071d05661b980f101a2146c418878910ce22e42e186230c5e0bd455b863f0c0e36c446587470ca21c8436a84db079221cc619854316ea22540d4826d043d0306058863d08fe046c1b988cd0a22381446c40b18162030458c815906e6029c7098745157205840b28831088220ca0b2c37301e203440b28867186619c444a416581e2034422088690ce230cc44b4161818205641b988cd088223620acc0b106e6034431e88cb10b2238c28d88d68183059406840b1816216dc06880a7018203ec2588bc305d6336441d40c1814e056441988d9016203040784159816216dc17b8cd90a36160447740b18c7a0dcc07880d1014e14f4466883110ce024446484810c8a1d1455c8c33112a198c274821d11a219e41fa40a7969e1d1c39080b1014e16e41028185061104660728119186d029e5a787470e4218740b082050162029c29e80a50f5a1f2c6ee8cbb0fae0bac0ac4161814e081429e8161014a00fc3e541618162081429e863d16d610a40b0892701ca3694426826b052238fc182831704721ba20b0ce31016102e6108893e816302c4053820501720abc0ba816111362ebc64b41758fa22e643e6416181622c6432287470e0a08140ba88d911c605840a588cc82eb02c4102817511ae146c0a588ca82eb256c5aa40b189ee02e4157853d01620fd401f8804816302c42dc81ad1b6a148473740b18c7a03c40688205036a) (ReplayFast.packedGroup 6 0x138c1858ba911d624cc03280ab107e10ec06a88a118a611da055c09311aa2ea44758009003623cc3ec858711f2185c2dc8eaf01531c5c23b40938012006c6f787d90b0e23e430b8817012620fc0d6803b038e23f40f081e3060e23fa049c58711f2006c47982930012062c35e87170fb2024423b88ea80370024149860b0036251c41f401b8b0e23e446a85b70f52127c11a801b00221b5c3ec818b102e06b40338d6305d62a5c5ce85bd0b0223f42918c610a8a1ca41b286c5195e16b2004c0e504a6249c07284e5012607dc56a8008812723cc06988d5099603942c388f9102e0a4c3ae883f023207642b588fc80ef1da45bf407180e201dc5f388a9181e1d0408f8b9c810b00a42554083845a02ac044401d88ea007203ccd7f0a1501164508092805b01142ad40078e2a23840038783015d001e00381a90059001e05e88d9000e13ac46b84e90e2a23843c780790182025c35488df0e2a238430a80bd0236237467387470e8a1cc455c85b115520b1438e829518d2225a03cc3c3003204bc26d83c910e62dd2003c5c90e2a238405e809711ba339c57d8d250e9e174435482b50d2e2f9c39e876b000e18ec01681a903a609ac14684f701aa03ac087402d817e013446d40078e2a238404b88dd1016349415a8afb0d522f9c44b82b9017a339c3a686b70bb6236401682050c4a046c3c588d7000e131457a80a900f2020c0428d2103b90216470880b19ce1d14386874d0e5a1adc3c584490656102420581c3010a077c0d781a90183254446d40bf812e237429180bf11be16c438a8dd311c102fe05f871511c102fe04b88dd0a46187c5a78d370e8e2324390854305d633343fe40bd928e02ce3fe8025015e162447040af91b620cc2dc809711ba2c1440540978b021ff200ec01d0441022600e8684801700740054085803a19b2041c01d0d0d01e600e825680b738cc135403d9abe00f202cc40509d61992002c2c31222001202bc5b10ba603ca02acd950679014e0808ab280770acc0ec403986ea0312016c4ed0bb22bea015c5b50681007600e80250f3619ac01c877109c200ac62587a3169e2f845f1401d805600e43b88053003a06a4016803b0f3601041358beb03ce035406d878d02361cdc5ce8082807706a44a8402d803a06a43ca87a3005a1d1c3988be312a21e6a00ec0390ee200743d1803b01461e6a01dcd1f18862f8a00ec795005600ec3cd80a70ef200e43b8802b0b7a014c30e8b4f091e1d1c00e8c331a0a01543c3807d017e0dd42f98cb480ab1bdc01580390ee2016c02a84cb1a6e116c2db86bd0a461e341c983a5047500ee01c8771146e00aa01cc0390056014c01d879b12a2013401281b7037e06a43bc87950566133402b85b50f4614ac03c40578056185402a80590d8500ee01c802b00ae01545a787470d3e021401d81a904d608bc06a8795099a060409b408580562d3c3a3869f0072015c02a86510c9e04ec11781810f2900ee0158b4f0e8e1cc45f187a30daa1afc390877500ae01646ea854100761e7c304877904521dfc15882a0807304b401580190f0e06a401c8795004a1e6c2db861d1cba2d3c56280850efe1d14292877915720b743d140398f0e00ac042877900721e34240802b009a26443cd403980721e1a042c02b025a00640d487870c2a01640e340398056134c02b8055091e060401687470e9e1a7c38d813b1bce0acc3c087790122160c3c8402d86a200ae02b805b00aa00b401c80970ef20acc015878d011202bc0c78795099a060409d86a30d4e1cd432a80b312ee25d44b987a309660dd425d8084815f1e9c3ba80390ef2025c01280890afe1e6c3cf803b12963582044c0390ef21e9c2dc80c080571e9c044809700721de4159805700aa0364268813d0d421c1c01687a7143e1e4405e87950d2a00aa041ce6f0f2100e601687710106170c3d386671a1625fc3c6878700721dfc15880af018316143cd40af80b601542db82f70ea21be454a40398f4e020c057866712fe1e1c2e18d0b0f1a00b43b884cd00b6015401c82290f361e7c17b85230a8a06a41d040af8106170c3d38c410f29025e01687708107020c3d3802d00b6015402c87710f461e1c2d984d30cce3b1c2e48d0b09aa1e343ca80970f2218cc20a85890c261e0429083d90721025e3d381fb011316243c0408382d21e9a024c4db024630c40fe811d03da2064044894919d226ca016c7a7005a044c024842900a6042c486404981060a3c041804900ae016c02a89cb015e28ba041c0490226015c3bc877f0f2a1df415782b7168e1b643b78b0d0ce213a471c87908093044c02b804909d2020c3bc877f0efa0abc5a38b5d0cc5020e0418049097218d4029805700aa388406d828f10ba268c1728ad10b7d020e02484b900ae0164041828f1445020e3bf805700b20b0c3be82b7144901263bf8059012e020c02480551386051471082c30efa0adc53b4097812e054a059c05b00b216d42cb86010ca902be0a28e20812f012404b8145015e2d94710877c815f012404b81450106050c02c8e21058628e44fa8bcb020a283a04bc049010602cc319855300aa016404b89bf058612ec4de8d4708c2309424e8c48812f2d943be805500b20a3c4de40838092044c02a8ac7032a367404181ff012e048425d8b110c6618d431881031d021e7c05780ed0182)))) (q (q (ReplayFast.packedGroup 6 0x2be403482eb0392001a060c017014e20dc5a788310d7a1d1a05cc4e10cd61ff46258b4f0e8e1c840858007044a20244188ea511a5021e08587fc810b02143fe8087006a127c00c81a912c62d3c3a387211242151a043c7fd169e1d1c39080b90f6a1eb40438ea519762e9448e87d681731ff45a78747003e18f430a800709a2021c41482251cc620c41f0870907f6014449a8af8810f005c09a4085814e20da00fc01f0082029c04280870236030405c87bb09a602fc42440b9803e010404280870172046a060c11b0996133406080b9817238c406e80e30c762552060c0bf0f6d021e04380c3007e0302061c087003e052c4b14087802e1162042c53d002e021422c803f0949021600f8429023602fc5a787470e42006452b87b0803f007c399801f09c20a0c042401f803e03447378521007e2d3c3a38721003206a44b18540803f007c04380bf806a1ff2043c40f09ba034429e80190352043c31c8b4f0e8e1c843fe806f077e32aa00fc22f003e16e400c81a9169e1d1c3908c61002e185438e87fd0b021f9a00fcb4f0e8e005c29e89e50bd2007c22d87b70886211a00fc845193d005e5a787470ffa02fc3298651002e0ca464b822519ee122400f8c2f113e0bac2e383f1140a0d9458b8af918d5007e05f8017192e12241948111169e1d1c1128cf709ce1c143908653003e09ac0f380d501b6109c2018aef0559007e19481a91a3e030c6354017802e2d3c3a380bf18ca089401f8c58802f005c13581110ca206a43fe8dd501d9005e5b5811101c2036c0438263002e00846918b6104f6007c42781f30a6e1b1a00fc111010e348c13d80db017e098c31e8a6703ea12aa00bcb6b0ffa007c0638367002d031e3fe8277075a005e00b84aa810f038408886510a7a09940d481c1033e066c6aa8dd5010e01bc15a86391bf6031c6e88455157d044607880d1121a044443140bf8ca214f43fe8035022e2d3c3a38721017e2fac0c281b0822f18743fe80350ca2127c32083a30e221d1c17589610031044e2db8aba822309bc068804109c20a0c078410b893e1c42084cb350e123bd2083c4810a150016068800510dd04165288aaa81ff00fc48386f5074207c460781b3037203d2024c4db024630c469181930ada07a402484f503122ffc45440a19cee07ac13a409383721d92041c3430ff901d60d98ad280d31c54028c8eb008b1e4c31e8045169e1d1c390873100d22394028800714ce187422d88cb0ffa203403a8835033a07f403e809311d20f9c631866f022d01d63908d61012e239a028c06900a22392034c0a30089014602287fd17d600d40d488cb0b6e025c6ea88e6808b1f3c3c986150c7a01440038a670c8a1d1c3a2874915720114026883518fa01d474888cb0b6a044c47440458f9e18f40288a670c8a1d1c00380d90b2a1c14213840310a60bac5fa88e502660bdc41a88cb09b201140c784a911c639f42898713007e27bc27488ad0d1e12fa022c04500a31ff43e780350032232c02880d10b0e2392028cb4f0e9206a430a87930c3a01d441a804d0366014c47285b71baa34dc473852118e1011631e87cf0b2a299c3228747008a009447240458266251c41a402f8c7a07540c784a9169e1d3c38d869702361ab40b383b107ae04440418a3d0be2197c52a4001806a00bc0288045000100be01a802f008b001c475801b0fb1000601a8001008a23ca000c02f12ce2c240c7853d04363a2477780010d9604144f6405189be328c2e386f1183a16043358051059a2b6c0b785eb06ea0a7a017c02f00d215644794069806a1564022cb4f0e8e1c1446c88e3143e1f42017c02f0a7a086a017c53d09b203fc161804500d2063c77780a1005e1c3c082ca09020e2932017c53d09b203fc02280691dde063c161803501421c3c4f682d51d2e00bc44340a1942628fc0848a90808b0b0c14880a114262a44082810716b627e201ac589053a24cc6288b8906da127c185893f006a2ea40858d53007e03946508044821700fc0a28141008b03c41488044806b0fc401a85cf0e7e247a07cc6510d3902de2078e8105320f3c44740358c1603e45c4836d061624fc4998035007e138c5d4858701ca098c0bc8b87016e0a1207cc03f12660c2c305893f17522fac5918ce3095d02de2078b090216354c74b812a816b1844427408d8b862dac5f381f102b62b7c1e5401780520d7408e813900520d5c2348d1d01f2161c2c0801709ee19ac08c808d016a02dc4b7865b07d504760148cd5082a00a208cc6cb0eb609aa089c951052e306a087c8570ec1042e5e08173097d04160008a3e82070bac6b187fc80ef346c11580770e3d033e05880ce81e7185c33986950302120c3d740ed8b0201ba069c7a50b621e72060c01912c606e45b580c117ce303c15a82c50ba204a455840c1969e1d1c39080190352347c2db88d2817f029462c400584de03c42de80c1017e006406888cf000a302c052400597ce07c448880051671030613780d112ae2274130826f01e2188c4088ef30cf223d418381e1155a190205fc26f01a203c405f82cb11e902fe13780d1102219e401f889c817b1f9449140818b920aac135821f044609740a2803f010102be17b82e281573bd405386988127136c2e7807d06e20c041d3401b81b21aea004c2930f5200240c587d9003623cc6f7809311aa) (q (ReplayFast.packedGroup 6 0x46c1be8b4f0e9e1c6c1a18985020e005c01740058f060012014c94d001500760fe81b90031002e3c1800b006200740168459017e1292005c01d00521034016800b0006131c02380190fee390416f84930131011e05f801c80531ff400e802d001600d400c8ac1026200a4016801d006a002c00c8239008e13a474581b11606186c6aa863f054a1d1415a867a808f00b4005801d006a00645608b0305320dec0478046806300b4005800316ed0076005805f005a0074018811b0006064202fc02d170900c638487fc803b00b4005800300622ddc22f80310052327c00e84d1016500c608d800300522e145bb8c9e805b000c47b8947016203c4018802d115a1d9c023402d801600b401884cd169e1d1c001861500be018420a895708b23b143fe80d300ea335408488ad130a01e4274832d119e18ec26c862d089e14ec2b9828c80bf00a45a7874f0e361d1c001863d0c2a255c76280510636133400184eb1c06307c28485d70baa060c3cc8083011100c6018800b005a03c401f801916d613345a7874f0e361a5c0018985183e144c247804509d201ac030863b082a39bc1eb8ae300be0ad416288db0ba6036447a87fd021a03ac053405f96d6172415382a5025208542ff8659097a024c173403181e2174470185d1058a0ad4152800b007e00640f481ed03c20a9c094812716d62d3c3a28ab90e9a1cb43a387310c3a18f4018809d0bca162c037834318d2149c2cc855b0b661bea018cceb00621d92016c00b003b000c3e9400b8016021c005822f181616bc6a18b4f0e8e0074001861516561c740018bbd11b500765a787451572002c2708d410cd62c040788d2307560ad415f82bd07da004458a83c709d22d6c698400b805a05ec3fe802d000602ac058800b006a01f402f84e707e238a406a82eb169e1d1c3828d8311b5002e05880ab005a00540788b4f003a1d3439687470e621c141a1800311ee1e64467861d0b662fac0038ef504d622b4225804501aa036c26d8c171cde360c21388f50a420be417684070ba6371c1ef855b0386264c005401d80060072058c00311d902ae01685c903661d6c101893c814f06cc0dc817e8083039449389fa805b1ff42148003169e1d1c0208035165600b44764041970a2d3c3a384290006185408d8b2b0e3900b60018615094a1c7400ec4cb119d00563c18014802f13a41b540159022000e016840f005a18f4001885901a1000e00e85b7005a000c00b853d169e01843a3872102da00640d4854118c214840208c7100290106016801d0b6e2d3c3a3872102da000c00c81a90a8e0bac412401d805a000c00b804109ca03ec2e483a50f0a1e2446588d1169e1d1c3a287211572316c46684eb1c0619842e888d30e7a02dc17482eb1a36193c041801c80830344001802d002e17245a7874f0e3601843e580bb119500b600b802d01e2010406b80d0805b001c055848109fe000c0168b4f0e8e1c840d480a702261d3c34b87dd0f9502ae00b8003005a2d3c3a387210352044c4a388cc814f2d3c3a38721005a06a400381131a3e000c469802d0352005c0dc81b3000e2d3c3a387210226000c6a188cd0f12112c022809b8c7602d4046c98301b60216090816a805b005c001801917562d3c3a3870504d6079c56c80d5010a046c00382250d56109c20182ad02362d3c3a3870500061aac21682fd084e101c302860708063b6c5a7874d0e5a1d1c390853d07ea01a4468863b1306234c68f8b170ba606ac01640859a860062011c4e3164e217a006c5cf16d608a40f8815b011a21fc48c836f0bc20fa41ea4003802e173c3fe800307e21bf2001c017169e1d1c390800d1a3e06a413587310b62149460882eb0a3a1ff401a8ad3000602142e78023063a01ec01080cb174e0d945ee81e114e9008e5a787470e42347c0d48c1105d61ff4398801707e202040f08aa917ba17441b2821703b5003601f8017128e005c3fe803506e6000c042809b00ea029c03d8021004600341cd826b01962e9a011c7fd06e6000c0428017169e1d1c04d80a7006a01d403d802107e2046c032869f0e92173c30a84d9083a0e7c627855506da19cc05580230162093408a813b0fad02c625c816b09f902ae2aa811b169e1d3c38d87470d3e14f406a8e9701f213a43fc87eb1a121fc2053c003002e1ff401a8373010a026c03a85cf063a003426c85cf07e20ea2006c017037206a43fe8b4f0e8e1c1439082eb001a150c2a380290c0e193c21288de813721944a38095816207f40b8807d09ce06cc131820d02a2271c5998cc2810b005c5a787470e42173c21b81a91a3e1e92001c7fd07e22be400b81a7000500360cc80e90399000e3fe8301061e005c1178373007e13641ba8085012a057c00684d9103239c460284ef01de2f3c584860d0136000c146408583de090a00fcb4f0e8a2ae416289091629005e00f8017010a13fc0538829002e021427f80a70f6a005c04284ff0ffa2d3c3a38705014e18f430a84cd1cc60f84060803507e2001c7768af905d6214a00bc0c3015630d400b86150172171c1f0871d1816046a05cc0c3015630d400b853d0c2a129438e80b90235030e05f83a5015630d4390853d094a031c06182eb12d9031e04380a68187304443040ab8066030401980a70b7a1ff41f88035106e007c29e811b015601ce273805d00e6) (ReplayFast.packedGroup 6 0x20c0198078802f00bc00581ad002a00ec03581e304261b043918d610131001600a800b000a00dc0418017000621f4003804d005e006417b801f835a07640e5803f0069005e0038005002a0134017801900ce009400c8037010618643af86a5011e036409f4005806601e40038005099e0132002c02f002a136c005804d00c606b417b8005006a0a0c02f4015802a005c026401d8c7610540dc808c802f16dc05040158ffa00543c180530005005600b80150f06000c2d88041001a0fc401c80018952000200bc783000616c41c68040802b1e0c00185b1008200541178023001a0b0c2c083f10b5e00f426c836b09f6017400b84f916ea178c0f58250802f0dd41b58b45008500560118783000616c40208581011216e401d801f004e007400a8261038a005c027402380461e0c00185b900520fc431d85b1008216bc20a8af70c260c3c0cc8b9c80471e0c00185b1034e0102009c375180e14ac2d6824909b2154457b83a7191200cc066400d8f06008c4a3804500be011c00680128037001c03480550099004e003801b00d1003600682a702520a940f681e1000601041548415002609ac0d481b91c8e09fc04440138092004c0dc826505221ff466a85810a75012602480e8808f012400c404589ae311c00789470f06000c011809b008100ee01980970f06020c0018089006e00ec02381d9008900ee0018089005e00dc01d800a80a716e40174035824a0102007c7fd0b0e1604007849516160244041800f092a2c2c01b80030112148c01a809100ea2c3c24a840d05d6135c21a400f8b12334c029857f001d014e24b8c210b0a18cc029840d01220d347198156801f125c68c8c210b0a18cc00780538f0618ec030840d00a6039c02d800300c21ff4493840d0c76014c073805b0106185c20680610c76014c3fe892701ce037c02d8037006a01d43ab8ab90e5e01c403782ad00d901c65b5877313060224634804080db022430b8927006e19cc391804b1aca0bac68d405b8ec22172029c63b00c210343fe805b17ed012e26d808709ae001c26c80890c860132019c3bd0023012c024805307ee01b40198003009212ac234804b0cae048c2708b6b054e0aac6fc82470022382c03f814f030e06241f684f50a2901b602485c1103d018e1de800280a716f4214404b82462dac1fb84db009210a4029804b06ee35b426183d31005014e71282aa8097136c024842908422244029814f029a270401082ab176a02b4025405389b6014c6b6816f1721014e024842909b6108444880530116018c4e0802112222eb45da841d0b4a335456e40638582079a029cb8101390126091800d054d010e27d84f91dc500fe1b2858f011100de01b801909a6013201bc22f00f9008e5f3800d807e01dc00687830006027c15a802316d6040404081b300a606a4020804301123ad43b94023813e17245b5804900d9003604f85c900462dac15f800d0e7609745ba822706ee16aa006c09f00ee003401182ab16d617240388af1006e342c09485ed0b51008e04f8077001a24440118c331b7e2bc2011c09f0b92018a006c5c9006a21fc049800d02c2033c011806381fa0b22011c15500c601ec1cd8021004603240c640938b920974637407796d6012404f803f128e172403680810376000c0d981b905562dac08d80f501263ad4020804d000e1d9417b8077011101b6120806c81431e0c001409f8ffa07c402082b50f06000c04f85810111027e02185d30c4a06a42b781e10101026e034805f09d617242fd89650133025c0444003800623e2049c00301fd000600180008013000c004408f80062282013c003004d022600188fc810f000c0c540838006229203ec0031bdd01e6001875c80eb000c37a407380063852037c0030f5101ae00188a280bf000c479404d80062352023c0030f65011600187be8083000c47f4031800621d2017c003107d00a6001877a803f000c416401d8006209a00cc0030fb1005600187fe8017000c40b40058996120c0574003803e013401484ff00621964002801f0016000c532801d1dea001c32287470e0a0054017826b01aa317c0224015812e000c01484ff003a0064003800500621964532801f001600540dc81b3113a23d42258679008a026c4374029800600a44764031800a007c00585c31a0900be2e18d05005b136c43983c916ea028200fc005014600740018005001616f41fb8ef50236007c3fe83f1003201cc476401f80060064595800b0b7a00745a78747000a18541fb811b0e3a007c2dd8838803f000c467401d8016001431e85bd0ffa0fdc02040198c7a00141de800516d6002c619801903f2136c09187250eda25ea00ccc31000b00b44a3801f003200b40d9801d001600145b5809e800b000c00f802d009a1fdc00c81b3000a00745a7874f0e361d243fe800b0c2a255c339802f04c6063c4c28031021223b4285850d09d22e2c40c80470c76260c07b8352808f0f5c00187f70a1613a431e84a913de02f41c48381149e041416c8322806318f403089fa805f00b4005802f0d12326c366402f805a001404b802f0eb21bba017c04d000a000c31e8e6f1256063c4c28916805b00a400f80030f060294467401f845e1ff400580030b0e23b400187fd006a161c5a7874f0e36007c3f684770a26005c4a0401f803e000c3fe80350b0e))) (q (ReplayFast.packedGroup 4 0x1ff400d8947009a017c1f88d1101e6006200dc00d010e376c02640178082004c00289470236005c379800d00e601042928619010e017c26d8a65009a002c018862904c2015c02c808900a2105431b823d035206cc0dc8c810e3e2ae40108662802f004c0028947001a1ff400b808709b6299402683f1018a0dc404a8864802f010408d86f28027001400680130f06000c04b804a8027028417b8013008200142e4865d128e003400a806f00be005c3fe85810112346c3218727010e1c2c19e8051003a00b200bc00b05ee00140068015006201cc28780988027133c1be8005128e00343c1800305ee01bc005805f002606a40d981b91ab2068400d871f0e4e021c55c870b002e00c402b8663011200862748bb50d35005e20a863b090610b406a808500420ab417280891aea12f2009c005128e017c3c180030a4a09ac06a84830411001600280230b8e005401780070c32005c001802502361d5c39780270af602240148013008100a6649802b056a07840f182a500d5009e18687fc802f002c0178023002e00dc0ec8098802f001401180270082005c032802f007601ac0f1800b035a171c00a84e7005208bc08d40298082306401a8365191d009e005802f000a008c2e3802907ee046c0134029805e002c0118037004f0b2c0ec80888047) (q (ReplayFast.packedGroup 2 0x1aa001c0010006004403580090ff9000e0178003000a01342db80010c2e00dc00c8083000e002c081801e800f020c00c80370b6e000400780690c2e017c38e80a8800b02fc000c005001a01ac3c18003000e1ff400a8013000a251c006804d07e20dd40d380c5000100560098005128e046c00a801705d6) (ReplayFast.packedGroup 0 0x38a87830ffa0004001800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21843 : (runProg 6 (evenMask 217) (s21843,get4 s21843 0) p21843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h63 h64 h68 h76 h84 h89 h90 h94 h96 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21843 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,Z7140,Z1074,Z1074⟩,Z2078,(R u57 Z2935 57)⟩,⟨⟨Z295,Z5457,Z295,Z295⟩,⟨Z1377,Z7700,Z1377,Z1377⟩,Z2254,Z3375⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5654,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,Z1739,Z2459,Z3691⟩,⟨⟨(R u12 Z771 12),Z6888,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1927,(R u120 (R u116 Z2698 116) 120),(R (R Z4423 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5209 u32 32) u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1126 u94 94),Z7329,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2145,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5517 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u61 61),Z7783,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2282,Z3454⟩,⟨⟨(R u109 Z632 109),Z5710,(R u109 Z632 109),(R u109 Z632 109)⟩,Z1762,Z2507,Z3776⟩,⟨⟨(R u65 Z849 65),Z6920,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1972,Z2758,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7445 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2194,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z387,(R (R Z5592 u32 32) u96 96),Z387,Z387⟩,(R Z1600 u96 96),(R (R u109 Z2345 109) u125 125),Z3530⟩,⟨⟨Z679,Z5755,Z679,Z679⟩,(R Z1817 u67 67),(R Z2582 u52 52),Z3837⟩,⟨⟨(R Z913 u84 84),Z6978,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2007 71),(R u126 Z2806 126),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5303,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z7534,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2238,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z483 90),(R (R Z5615 u32 32) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,(R u65 Z1700 65),(R u126 Z2390 126),Z3633⟩,⟨⟨(R u7 Z719 7),Z5809,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 (R u68 Z1863 68) 116),(R u116 Z2640 116),Z3878⟩,⟨⟨Z1023,Z7021,Z1023,Z1023⟩,(R Z2054 u56 56),(R u120 Z2854 120),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1078,Z7193,Z1078,Z1078⟩,(R u57 Z2097 57),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z318 71),Z5468,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1390 u89 89),Z7729,(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u12 Z2258 12),Z3385⟩,⟨⟨(R u12 Z553 12),Z5665,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1746,(R Z2475 u64 64),Z3712⟩,⟨⟨Z799,Z6892,Z799,Z799⟩,Z1936,(R u120 (R u116 Z2709 116) 120),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5222 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z7339,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2160,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z343 7),Z5525,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7829,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2291 u76 76),Z3472⟩,⟨⟨(R u109 Z644 109),Z5718,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1787,(R u121 Z2535 121),Z3783⟩,⟨⟨Z864,Z6927,Z864,Z864⟩,Z1976,(R Z2767 u125 125),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z5261,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1171 71),(R Z7449 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2210,Z3116⟩,⟨⟨(R u65 Z418 65),(R (R Z5598 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1604 u96 96) u127 127),(R u62 Z2360 62),Z3547⟩,⟨⟨Z693,Z5768,Z693,Z693⟩,Z1823,(R u116 Z2589 116),Z3860⟩,⟨⟨Z940,(R Z6992 u28 28),Z940,Z940⟩,(R u71 Z2016 71),(R u126 (R u120 Z2813 120) 126),(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R (R Z5433 u32 32) u96 96),Z268,Z268⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z7588 u28 28),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,Z2242,(R u126 Z3302 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z5621 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1706,Z2401,Z3647⟩,⟨⟨(R u71 Z733 71),Z5841,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1895 u45 45),(R u116 Z2646 116),Z3882⟩,⟨⟨Z1051,Z7044,Z1051,Z1051⟩,(R u120 Z2059 120),Z2864,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z7239,Z1088,Z1088⟩,(R u121 Z2117 121),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),Z5492,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z7737 u28 28),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u12 Z2262 12),Z3425⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z5673,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,Z1752,Z2489,Z3752⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6896,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1948,Z2735,(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5236 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1141 7),Z7366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2177,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z363 71),Z5535,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1510 62),(R u109 Z2323 109),Z3503⟩,⟨⟨Z654,Z5733,Z654,Z654⟩,Z1793,(R u121 Z2544 121),Z3803⟩,⟨⟨(R Z885 u26 26),(R Z6936 u28 28),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u7 Z1986 7),(R u62 Z2777 62),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z5268,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1177,Z7475,Z1177,Z1177⟩,Z2224,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z5603 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1666 1),(R u62 Z2367 62),Z3579⟩,⟨⟨(R Z703 u94 94),Z5777,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u116 Z1850 116),(R Z2611 u122 122),Z3864⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7002,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u71 Z2022 71),Z2825,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z5438 u32 32) u96 96),Z287,Z287⟩,⟨Z1358,Z7601,Z1358,Z1358⟩,(R u12 Z2246 12),Z3326⟩,⟨⟨(R u12 Z503 12),(R (R Z5634 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,Z1723,(R Z2423 u45 45),Z3665⟩,⟨⟨(R u71 Z742 71),Z6029,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u109 Z1902 109),Z2652,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z1058,Z7086,Z1058,Z1058⟩,(R u120 Z2068 120),(R u120 (R u116 Z2911 116) 120),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5131 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z7260,Z1108,Z1108⟩,(R u121 Z2125 121),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5512 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z7772,Z1461,Z1461⟩,Z2273,Z3443⟩,⟨⟨(R Z625 u45 45),Z5691,(R Z625 u45 45),(R Z625 u45 45)⟩,Z1757,Z2503,Z3760⟩,⟨⟨(R u1 Z823 1),Z6908,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1954,(R Z2745 u61 61),(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5241 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z7425,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2186 u122 122),(R u121 Z3059 121)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5587 u32 32) u96 96),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u63 Z1569 63),(R u109 Z2336 109),Z3519⟩,⟨⟨Z675,Z5741,Z675,Z675⟩,(R Z1813 u67 67),(R u121 Z2551 121),Z3824⟩,⟨⟨(R u90 Z907 90),Z6962,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u7 Z1993 7),(R u62 Z2790 62),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5292,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z7518,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2234,(R u126 Z3202 126)⟩,⟨⟨(R u12 Z453 12),(R (R Z5610 u32 32) u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u65 Z1692 65),(R u126 (R u109 Z2382 109) 126),Z3596⟩,⟨⟨(R u7 Z710 7),Z5798,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u116 Z1858 116),Z2633,Z3874⟩,⟨⟨Z971,Z7006,Z971,Z971⟩,Z2041,(R u63 Z2842 63),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,Z5445,Z291,Z291⟩,⟨Z1373,Z7681,Z1373,Z1373⟩,Z2250,Z3339⟩,⟨⟨Z538,(R (R Z5641 u32 32) u96 96),Z538,Z538⟩,Z1730,(R u109 Z2438 109),Z3675⟩,⟨⟨(R u71 Z749 71),Z6884,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u109 Z1914 109),Z2665,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z1067,(R Z7128 u28 28),Z1067,Z1067⟩,(R u120 Z2072 120),(R u120 (R u116 Z2921 116) 120),Z5038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5092 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1075,Z7141,Z1075,Z1075⟩,Z2083,(R u57 Z2939 57)⟩,⟨⟨Z296,Z5464,Z296,Z296⟩,⟨Z1384,Z7701,Z1384,Z1384⟩,(R u12 Z2255 12),Z3380⟩,⟨⟨(R Z545 u67 67),Z5659,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1740,Z2461,Z3696⟩,⟨⟨Z773,Z6889,Z773,Z773⟩,Z1928,(R u116 Z2700 116),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z5210,Z35,Z35⟩,⟨(R Z1127 u94 94),(R Z7333 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2147,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5519 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,Z7787,Z1487,Z1487⟩,Z2285,Z3455⟩,⟨⟨(R u109 Z635 109),Z5711,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1763,(R u57 Z2509 57),Z3778⟩,⟨⟨(R u65 Z853 65),(R Z6922 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1973,Z2761,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5251,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z7446 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2198,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5593 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1601 u96 96) u127 127),(R (R u109 Z2346 109) u125 125),Z3531⟩,⟨⟨Z680,Z5756,Z680,Z680⟩,Z1818,(R Z2584 u52 52),Z3854⟩,⟨⟨Z921,Z6979,Z921,Z921⟩,(R u71 Z2010 71),(R u126 Z2807 126),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5418 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1328 90),Z7535,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2239,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z484,(R (R Z5618 u32 32) u96 96),Z484,Z484⟩,(R u65 Z1701 65),(R u126 Z2391 126),Z3635⟩,⟨⟨(R u7 Z720 7),Z5812,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 (R u68 Z1864 68) 116),(R u116 Z2642 116),Z3879⟩,⟨⟨Z1032,Z7031,Z1032,Z1032⟩,(R Z2055 u56 56),(R u120 Z2855 120),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z7206,Z1079,Z1079⟩,(R u57 Z2099 57),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z320 71),Z5471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1391 u89 89),(R Z7733 u28 28),(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2259,Z3386⟩,⟨⟨(R u12 Z559 12),Z5666,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1749,(R Z2477 u64 64),Z3713⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z6893,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1937,(R u116 (R Z2716 u84 84) 116),(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5223,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z7340,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2161,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z344 7),Z5526,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7833,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2292 u76 76),Z3489⟩,⟨⟨Z646,Z5719,Z646,Z646⟩,Z1788,(R u121 Z2538 121),Z3784⟩,⟨⟨Z868,Z6928,Z868,Z868⟩,Z1977,(R Z2769 u125 125),Z4659⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z5262,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1172 71),(R Z7450 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2212,(R u116 Z3117 116)⟩,⟨⟨(R u65 Z422 65),(R (R Z5599 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1605 u127 127),(R u62 Z2362 62),Z3550⟩,⟨⟨(R Z699 u94 94),Z5769,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1829,(R u116 Z2590 116),Z3861⟩,⟨⟨Z942,(R Z6995 u28 28),Z942,Z942⟩,(R u71 Z2018 71),(R u126 Z2815 126),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z5434 u32 32) u96 96),Z269,Z269⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z7597,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,Z2243,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z493,(R (R Z5623 u32 32) u96 96),Z493,Z493⟩,Z1712,(R u63 Z2407 63),Z3649⟩,⟨⟨(R u71 Z736 71),Z5845,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1897 u45 45),(R u116 Z2647 116),Z3883⟩,⟨⟨Z1053,Z7059,Z1053,Z1053⟩,Z2061,(R Z2877 u127 127),Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z7248 u28 28),Z1101,Z1101⟩,(R u121 Z2119 121),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z5509 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,(R Z7738 u28 28),Z1447,Z1447⟩,Z2269,Z3427⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z5674,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,Z1753,Z2498,Z3756⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6897,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1949,(R Z2740 u61 61),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5237 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1143 7),Z7380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2180,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z364 71),Z5536,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u62 Z1520 62),(R u109 Z2330 109),Z3505⟩,⟨⟨Z657,Z5734,Z657,Z657⟩,Z1796,(R u121 Z2547 121),Z3805⟩,⟨⟨(R u90 Z895 90),Z6937,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u7 Z1987 7),(R u62 Z2780 62),(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z194,Z5270,Z194,Z194⟩,⟨Z1182,Z7476,Z1182,Z1182⟩,Z2226,(R u62 Z3193 62)⟩,⟨⟨(R Z436 u89 89),(R (R Z5604 u32 32) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,(R u1 Z1672 1),(R u62 Z2368 62),Z3589⟩,⟨⟨(R Z704 u94 94),Z5781,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u116 Z1852 116),Z2613,Z3866⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7003,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2023 71),(R u63 Z2836 63),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5439 u32 32) u96 96),Z288,Z288⟩,⟨(R Z1363 u28 28),Z7639,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2247,Z3327⟩,⟨⟨Z519,(R (R Z5636 u32 32) u96 96),Z519,Z519⟩,Z1724,(R u109 Z2428 109),Z3670⟩,⟨⟨(R u71 Z745 71),Z6041,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1903,Z2655,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z1060,Z7098,Z1060,Z1060⟩,Z2069,(R u120 Z2912 120),Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5138 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z7261,Z1114,Z1114⟩,(R u121 (R u109 Z2126 109) 121),Z3018⟩,⟨⟨(R u71 Z332 71),(R (R Z5514 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1464,Z7777,Z1464,Z1464⟩,Z2274,Z3446⟩,⟨⟨Z628,Z5696,Z628,Z628⟩,Z1759,Z2504,Z3762⟩,⟨⟨(R u65 Z840 65),Z6916,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1957,Z2748,(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5242 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z7434 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2187 u122 122),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5588 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1574 u32 32),(R u109 Z2339 109),Z3522⟩,⟨⟨Z676,Z5745,Z676,Z676⟩,(R Z1814 u67 67),Z2556,Z3825⟩,⟨⟨(R u90 Z908 90),Z6968,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u7 Z1995 7),(R u62 Z2792 62),Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5293,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R Z7522 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2235,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z472 90),(R (R Z5611 u32 32) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u65 Z1694 65),(R u126 (R u109 Z2384 109) 126),Z3610⟩,⟨⟨(R u7 Z713 7),Z5800,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u68 Z1859 68),(R Z2634 u52 52),Z3875⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z7008,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,Z2045,(R u63 Z2843 63),Z4993⟩⟩,⟨⟨⟨Z292,Z5447,Z292,Z292⟩,⟨Z1374,(R Z7688 u28 28),Z1374,Z1374⟩,(R u12 Z2251 12),Z3341⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5643 u32 32) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1731,(R u109 Z2440 109),Z3677⟩,⟨⟨(R u71 Z751 71),Z6885,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1920,(R u120 (R u116 Z2693 116) 120),Z4248⟩,⟨⟨Z1070,(R Z7133 u28 28),Z1070,Z1070⟩,(R u120 Z2073 120),(R u120 (R u116 Z2922 116) 120),Z5047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,Z7158,Z1076,Z1076⟩,(R u57 Z2086 57),(R u57 Z2940 57)⟩,⟨⟨Z298,Z5466,Z298,Z298⟩,⟨(R Z1388 u89 89),Z7723,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2256,Z3382⟩,⟨⟨(R u12 Z547 12),Z5661,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1743,Z2463,Z3708⟩,⟨⟨(R Z782 u32 32),Z6890,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1929,(R u120 (R u116 Z2703 116) 120),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5212,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),Z7334,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2157,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z338 7),Z5522,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7791,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2289,Z3456⟩,⟨⟨(R u109 Z638 109),Z5712,(R u109 Z638 109),(R u109 Z638 109)⟩,Z1764,(R u57 Z2512 57),Z3780⟩,⟨⟨(R u65 Z856 65),Z6923,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1974,Z2764,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5258,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R Z7447 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2200,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5594 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1602 u96 96) u127 127),(R (R u109 Z2347 109) u125 125),Z3534⟩,⟨⟨Z683,Z5757,Z683,Z683⟩,Z1819,Z2585,Z3858⟩,⟨⟨Z926,Z6983,Z926,Z926⟩,(R u71 Z2012 71),(R u126 (R u120 Z2809 120) 126),Z4968⟩⟩,⟨⟨⟨Z247,(R (R Z5431 u32 32) u96 96),Z247,Z247⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z7561,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2240,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u90 Z485 90),(R (R Z5619 u32 32) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u65 Z1703 65),(R u126 Z2393 126),Z3644⟩,⟨⟨(R u7 Z722 7),Z5838,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u116 Z2644 116),Z3880⟩,⟨⟨Z1046,Z7033,Z1046,Z1046⟩,Z2057,(R u120 Z2857 120),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z7218,Z1082,Z1082⟩,(R u121 Z2112 121),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),Z5474,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1393 u89 89),(R Z7734 u28 28),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u12 Z2260 12),Z3388⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5668,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1750,(R Z2480 u64 64),Z3716⟩,⟨⟨(R Z806 u76 76),Z6894,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1943,Z2719,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5233,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1137 7),Z7342,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2162,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5528,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7837,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R Z2293 u76 76),Z3500⟩,⟨⟨Z652,Z5721,Z652,Z652⟩,Z1790,(R u121 Z2541 121),Z3789⟩,⟨⟨Z877,Z6929,Z877,Z877⟩,(R u7 Z1981 7),(R Z2770 u125 125),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z5264,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z7457,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2220,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z424 65),(R (R Z5601 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1659,(R u62 Z2364 62),Z3572⟩,⟨⟨(R Z701 u94 94),Z5770,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u116 Z1847 116),Z2596,Z3862⟩,⟨⟨Z943,(R Z6997 u28 28),Z943,Z943⟩,(R u71 Z2019 71),(R u126 Z2816 126),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5436 u32 32) u96 96),Z270,Z270⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7598,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2244,Z3319⟩,⟨⟨(R u12 Z496 12),(R (R Z5632 u32 32) u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,Z1717,(R u63 Z2409 63),Z3651⟩,⟨⟨(R u71 Z739 71),Z5848,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u109 Z1899 109),(R u116 Z2649 116),Z3884⟩,⟨⟨Z1054,Z7073,Z1054,Z1054⟩,(R u120 Z2064 120),(R u120 (R u116 Z2909 116) 120),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z7257,Z1103,Z1103⟩,(R u121 (R u109 Z2121 109) 121),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z5510 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1449,Z7769,Z1449,Z1449⟩,Z2270,Z3434⟩,⟨⟨Z599,Z5676,Z599,Z599⟩,Z1755,Z2501,Z3757⟩,⟨⟨(R u1 Z814 1),Z6898,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1950,(R Z2741 u61 61),(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5238 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z7396,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2183 u122 122),(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5542,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,Z1553,(R u109 Z2332 109),Z3506⟩,⟨⟨Z663,Z5738,Z663,Z663⟩,Z1799,(R u121 Z2548 121),Z3806⟩,⟨⟨Z897,Z6950,Z897,Z897⟩,(R u7 Z1990 7),(R u62 Z2781 62),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u32 32),Z7485,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2230,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z440,(R (R Z5606 u32 32) u96 96),Z440,Z440⟩,(R u1 Z1675 1),(R u126 (R u109 Z2377 109) 126),Z3591⟩,⟨⟨Z705,Z5784,Z705,Z705⟩,(R u68 Z1853 68),Z2629,Z3868⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7004,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2024,(R u63 Z2839 63),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5441 u32 32) u96 96),Z289,Z289⟩,⟨(R Z1364 u28 28),Z7656,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2248,Z3333⟩,⟨⟨Z531,(R (R Z5638 u32 32) u96 96),Z531,Z531⟩,Z1726,(R u109 Z2429 109),Z3671⟩,⟨⟨(R u71 Z746 71),Z6233,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u109 Z1905 109),Z2656,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨Z1062,Z7109,Z1062,Z1062⟩,(R u120 Z2070 120),(R u120 (R u116 Z2916 116) 120),Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5141 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z7295,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u109 Z2128 109) 121),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5515 u32 32) u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1469 u61 61),Z7778,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2276,Z3449⟩,⟨⟨(R u109 Z629 109),Z5703,(R u109 Z629 109),(R u109 Z629 109)⟩,Z1760,Z2505,Z3763⟩,⟨⟨(R u65 Z843 65),Z6917,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1960,Z2755,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5243 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z7440,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2188 u122 122),Z3071⟩,⟨⟨(R u71 Z369 71),(R (R Z5589 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1590,(R (R u109 Z2342 109) u125 125),Z3524⟩,⟨⟨Z677,Z5748,Z677,Z677⟩,(R Z1815 u67 67),Z2560,Z3830⟩,⟨⟨Z909,(R Z6972 u28 28),Z909,Z909⟩,(R u7 Z1996 7),(R u126 (R u120 Z2800 120) 126),Z4932⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5299,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1224 120),Z7531,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2236,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z473,(R (R Z5612 u32 32) u96 96),Z473,Z473⟩,(R u65 Z1695 65),(R u126 Z2386 126),Z3613⟩,⟨⟨(R u7 Z714 7),Z5803,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u116 (R u68 Z1860 68) 116),(R Z2635 u52 52),Z3876⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z7017,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z2052,(R Z2848 u56 56),Z4997⟩⟩,⟨⟨⟨Z293,Z5452,Z293,Z293⟩,⟨Z1375,Z7697,Z1375,Z1375⟩,(R u12 Z2252 12),Z3372⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5645 u32 32) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,Z1732,(R Z2452 u127 127),Z3689⟩,⟨⟨Z758,Z6886,Z758,Z758⟩,Z1924,(R u116 Z2695 116),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z1072,Z7137,Z1072,Z1072⟩,Z2074,(R u120 Z2924 120),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5103 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z7192 u28 28),Z1077,Z1077⟩,(R u57 Z2093 57),(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),Z5467,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1389 u89 89),Z7727,(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u12 Z2257 12),Z3384⟩,⟨⟨(R u12 Z550 12),Z5663,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1744,Z2472,Z3710⟩,⟨⟨Z788,(R Z6891 u28 28),Z788,Z788⟩,Z1931,(R u120 (R u116 Z2704 116) 120),(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z7338,Z1129,Z1129⟩,Z2159,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z342 7),Z5523,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7793,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R Z2290 u76 76),Z3458⟩,⟨⟨(R u109 Z641 109),Z5713,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1773,(R u57 Z2518 57),Z3782⟩,⟨⟨(R Z859 u89 89),Z6925,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1975,(R Z2766 u125 125),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z5259,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z7448 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2207,(R u116 Z3115 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z5596 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1603 u96 96) u127 127),Z2348,Z3545⟩,⟨⟨Z689,Z5759,Z689,Z689⟩,Z1820,(R Z2586 u52 52),Z3859⟩,⟨⟨Z938,Z6988,Z938,Z938⟩,(R u71 Z2013 71),(R u126 (R u120 Z2812 120) 126),Z4972⟩⟩,⟨⟨⟨Z267,(R (R Z5432 u32 32) u96 96),Z267,Z267⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z7563,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2241,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u90 Z486 90),(R (R Z5620 u32 32) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u65 Z1704 65),(R u126 Z2394 126),Z3645⟩,⟨⟨(R u7 Z725 7),Z5839,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1893 u45 45),(R u116 Z2645 116),Z3881⟩,⟨⟨Z1049,Z7035,Z1049,Z1049⟩,Z2058,Z2863,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z7229,Z1087,Z1087⟩,(R u121 (R u109 Z2115 109) 121),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),Z5479,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1424 90),(R Z7736 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u12 Z2261 12),Z3390⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z5670,(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,Z1751,Z2487,Z3722⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6895,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1945,Z2729,(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5235 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1139 7),(R Z7356 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2164,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z362 71),Z5530,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u62 Z1509 62),(R Z2294 u76 76),Z3501⟩,⟨⟨Z653,Z5732,Z653,Z653⟩,Z1791,(R u121 Z2542 121),Z3801⟩,⟨⟨Z880,Z6931,Z880,Z880⟩,(R u7 Z1984 7),Z2772,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z5266,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z7464,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2222,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5602 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1663 1),(R u62 Z2365 62),Z3575⟩,⟨⟨(R Z702 u94 94),Z5772,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u68 Z1848 68),(R u116 Z2602 116),Z3863⟩,⟨⟨Z958,Z7001,Z958,Z958⟩,(R u71 Z2021 71),(R u126 Z2818 126),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨Z286,(R (R Z5437 u32 32) u96 96),Z286,Z286⟩,⟨Z1341,Z7600,Z1341,Z1341⟩,Z2245,Z3321⟩,⟨⟨(R u12 Z499 12),(R (R Z5633 u32 32) u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1718,(R u63 Z2411 63),Z3663⟩,⟨⟨(R u71 Z740 71),Z5858,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1900,Z2651,Z3886⟩,⟨⟨Z1056,Z7078,Z1056,Z1056⟩,Z2067,(R u120 (R u116 Z2910 116) 120),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z7258,Z1105,Z1105⟩,(R u121 Z2123 121),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z5511 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1455,Z7771,Z1455,Z1455⟩,Z2271,Z3437⟩,⟨⟨(R Z621 u45 45),Z5678,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1756,Z2502,Z3759⟩,⟨⟨(R u1 Z817 1),Z6900,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1951,(R Z2744 u61 61),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5240 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z7413 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2185 u122 122),(R u121 Z3058 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z5544,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u63 Z1566 63),(R u109 Z2334 109),Z3512⟩,⟨⟨Z674,Z5739,Z674,Z674⟩,Z1805,(R u121 Z2550 121),Z3823⟩,⟨⟨(R u90 Z899 90),Z6955,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u7 Z1992 7),(R u62 Z2789 62),Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5272,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z7508,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2233,(R u126 Z3201 126)⟩,⟨⟨(R u12 Z444 12),(R (R Z5608 u32 32) u96 96),(R u12 Z444 12),(R u12 Z444 12)⟩,(R u65 Z1689 65),(R u126 (R u109 Z2380 109) 126),Z3593⟩,⟨⟨(R u7 Z707 7),Z5796,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u116 (R u68 Z1854 68) 116),Z2632,Z3873⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7005,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2030,(R u63 Z2840 63),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,Z5444,Z290,Z290⟩,⟨Z1372,Z7657,Z1372,Z1372⟩,(R u12 Z2249 12),Z3337⟩,⟨⟨Z535,(R (R Z5639 u32 32) u96 96),Z535,Z535⟩,Z1729,(R u109 Z2431 109),Z3672⟩,⟨⟨(R u71 Z748 71),Z6325,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u109 Z1911 109),Z2657,(R Z4143 u84 84)⟩,⟨⟨Z1064,Z7119,Z1064,Z1064⟩,Z2071,(R u120 Z2920 120),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5150 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z7298,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2136,(R u57 Z3020 57)⟩,⟨⟨Z334,(R (R Z5516 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1470 u61 61),Z7782,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2279,Z3452⟩,⟨⟨Z631,Z5708,Z631,Z631⟩,Z1761,Z2506,Z3775⟩,⟨⟨(R u65 Z847 65),Z6919,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1971,Z2757,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5245 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z7444 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2189,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5591 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1591,(R (R u109 Z2344 109) u125 125),Z3528⟩,⟨⟨Z678,Z5754,Z678,Z678⟩,(R Z1816 u67 67),(R Z2581 u52 52),Z3833⟩,⟨⟨(R u90 Z910 90),Z6973,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u7 Z1997 7),(R u126 Z2803 126),Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5301,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z7532,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2237,(R u63 Z3231 63)⟩,⟨⟨(R u90 Z476 90),(R (R Z5613 u32 32) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,(R u65 Z1698 65),(R u126 Z2388 126),Z3620⟩,⟨⟨(R u7 Z716 7),Z5807,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u68 Z1862 68),(R Z2637 u52 52),Z3877⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z7019,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,(R Z2053 u56 56),(R u120 Z2852 120),Z4998⟩⟩,⟨⟨⟨Z294,Z5454,Z294,Z294⟩,⟨Z1376,Z7698,Z1376,Z1376⟩,Z2253,Z3373⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5648 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,Z1734,Z2454,Z3690⟩,⟨⟨(R u12 Z765 12),Z6887,(R u12 Z765 12),(R u12 Z765 12)⟩,Z1925,(R u120 (R u116 Z2697 116) 120),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z1073,Z7138,Z1073,Z1073⟩,(R u120 Z2076 120),(R u120 Z2928 120),(R Z5071 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21843 ok21843)
