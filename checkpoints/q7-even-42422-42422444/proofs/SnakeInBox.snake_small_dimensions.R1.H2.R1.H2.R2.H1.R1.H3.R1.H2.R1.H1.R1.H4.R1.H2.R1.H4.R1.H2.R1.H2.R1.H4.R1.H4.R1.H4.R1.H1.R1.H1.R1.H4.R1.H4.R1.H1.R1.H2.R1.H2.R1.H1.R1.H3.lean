import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043600165833586163756) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1130534357749841932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448519) (lf 747685505382268960) (lf 14027448519) (lf 14027448519)) (lf 3359031)) (node (node (lf 614411) (lf 954862084565925940) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1103489671583268896) (lf 16040452263) (lf 16040452263)) (lf 1126020867820175514) (lf 3457393)) (node (node (lf 12147925139) (lf 1008908577824047162) (lf 12147925139) (lf 12147925139)) (node (lf 34638576050203) (lf 16846094384) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929895) (lf 98963563118603)) (node (node (lf 120957017735316) (lf 123153356210272) (lf 120957017735316) (lf 120957017735316)) (node (lf 14564253893) (lf 118756383375368) (lf 14564253893) (lf 14564253893)) (lf 3187075) (lf 9060679782))) (node (node (node (lf 1335429) (lf 8043735273822407524396) (lf 1335429) (lf 1335429)) (node (lf 101166211170440) (lf 134700107284500) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027432081) (lf 891813892429758502) (lf 14027432081) (lf 14027432081)) (lf 3195211)) (node (node (lf 385055) (lf 98964100431924) (lf 385055) (lf 385055)) (node (lf 12148170915) (lf 138001058660388) (lf 12148170915) (lf 12148170915)) (lf 778331) (lf 3416479)) (node (node (lf 711652314142883974) (lf 954875278705459276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 1130512370872401982) (lf 4228309023) (lf 4228309023)) (lf 62129856716849) (lf 102263641948218)) (node (node (lf 10805829783) (lf 1130484879457419272) (lf 10805829783) (lf 10805829783)) (node (lf 14564335753) (lf 666609716973174796) (lf 14564335753) (lf 14564335753)) (lf 3293449) (lf 774702706844860440))) (node (node (node (lf 4630618117) (lf 94565114347564) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1130511268676403222) (lf 1417261) (lf 1417261)) (node (lf 186922681647124) (lf 909834889216999492) (lf 186922681647124) (lf 186922681647124)) (lf 3359063)) (node (node (lf 5435957261) (lf 954863184614424630) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 1130507971215212582) (lf 34638307680295) (lf 34638307680295)) (lf 1153045214430691488) (lf 954846689523597323)) (node (node (lf 119307280507029) (lf 981901274113589332) (lf 119307280507029) (lf 119307280507029)) (node (lf 1597507) (lf 1130534361642156102) (lf 1597507) (lf 1597507)) (lf 2056403) (lf 1008922871206674439)) (node (node (lf 15100813471) (lf 1130511267736879112) (lf 15100813471) (lf 15100813471)) (node (lf 119860593516738) (lf 675621314274443284) (lf 119860593516738) (lf 119860593516738)) (lf 3162391) (lf 918817894920978456))) (node (node (node (lf 581639) (lf 8264979113515059462196) (lf 581639) (lf 581639)) (node (lf 129753983254668) (lf 1130507970409906202) (lf 129753983254668) (lf 129753983254668)) (node (lf 188021991850006) (lf 1071975471858434118) (lf 188021991850006) (lf 188021991850006)) (lf 3391845)) (node (node (lf 1812111379) (lf 8043699252721969889338) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1130517867088445482) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 195719848296484) (lf 94567060553772)) (node (node (lf 50031738740763) (lf 1008926170412744794) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 7231754255613330292744) (lf 55531042021381) (lf 55531042021381)) (lf 2056429) (lf 123154362843232)) (node (node (lf 15235113123) (lf 1103469879031496716) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 118759605059606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260711) (lf 83570937643032)))) (node (node (node (node (lf 548869) (lf 819749698234925100) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 1103472078591655956) (lf 12282290339) (lf 12282290339)) (node (lf 16040714439) (lf 1071957877122252832) (lf 16040714439) (lf 16040714439)) (lf 3277119)) (node (node (lf 81000834017446539126980612) (lf 981883681927544884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 1103496268653133856) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1810651) (lf 3424627)) (node (node (lf 14295441557) (lf 102261427306554) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078634) (lf 138001461477438) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7584211023) (lf 100064618659894)) (node (node (lf 1302559) (lf 7517028452) (lf 1302559) (lf 1302559)) (node (lf 1712327) (lf 5903624713299868942348) (lf 1712327) (lf 1712327)) (lf 3260675) (lf 8053932039))) (node (node (node (lf 1597575) (lf 954857686519414828) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1103469879702585366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 696403) (lf 101166210596902) (lf 696403) (lf 696403)) (lf 3391821)) (node (node (lf 1695889) (lf 8043618185729653817398) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1103496268921569316) (lf 12550824099) (lf 12550824099)) (lf 778271) (lf 3441023)) (node (node (lf 1253401) (lf 1008918473831350348) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 138001460740158) (lf 12819325087) (lf 12819325087)) (lf 1657386792661942320) (lf 102262634921995)) (node (node (lf 12819095703) (lf 1130491476527284232) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 3244301) (lf 810731502924365848))) (node (node (node (lf 10000343173) (lf 94565517017132) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 1130517865746268182) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 108863999950918) (lf 117112149942421) (lf 117112149942421)) (lf 3359067)) (node (node (lf 3288604689) (lf 1008906378800791606) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 1103496269055787046) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 83571944226840)) (node (node (lf 101715631349909) (lf 1008922871877861460) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 1130534361910591562) (lf 5033746499) (lf 5033746499)) (lf 1728691) (lf 116557293076564)) (node (node (lf 1843361) (lf 1103496267042521096) (lf 1843361) (lf 1843361)) (node (lf 42336231399437) (lf 118759605043220) (lf 42336231399437) (lf 42336231399437)) (lf 3408153) (lf 981868289704280088))) (node (node (node (lf 1630343) (lf 837768494254080052) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 1130517866014703642) (lf 4228259887) (lf 4228259887)) (lf 14564368537) (lf 3539301)) (node (node (lf 14161191059) (lf 918836586081779770) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 16443179056) (lf 101717107974297) (lf 101717107974297)) (lf 1612349146651181126) (lf 918833285130780679)) (node (node (lf 85232590957989897410068490) (lf 119854284439642) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 7231799291609604079624) (lf 117111747289283) (lf 117111747289283)) (lf 2105565) (lf 123154362990688)) (node (node (lf 55528894341157) (lf 1103473177566429196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 882787996645490710) (lf 1695823) (lf 1695823)) (lf 3195179) (lf 7527082324569524437036)))) (node (node (node (node (lf 286731) (lf 837764095402262572) (lf 286731) (lf 286731)) (node (lf 1368229) (lf 137998641790996) (lf 1368229) (lf 1368229)) (node (lf 53331750395921) (lf 972870989006585892) (lf 53331750395921) (lf 53331750395921)) (lf 3178821)) (node (node (lf 11610988677) (lf 1008905279691817012) (lf 11610988677) (lf 11610988677)) (node (lf 1369155862660497424) (lf 1103512761327796256) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 14832804045) (lf 3408249)) (node (node (lf 14295408773) (lf 102261695758394) (lf 14295408773) (lf 14295408773)) (node (lf 483381) (lf 134704134553680) (lf 483381) (lf 483381)) (lf 7449927759) (lf 100064618807350)) (node (node (lf 6375612447) (lf 8053981284) (lf 6375612447) (lf 6375612447)) (node (lf 1630345) (lf 666609713886167052) (lf 1630345) (lf 1630345)) (lf 3482023) (lf 8053981195))) (node (node (node (lf 873787397950718084) (lf 981879283612598316) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 1103473178237517846) (lf 102816082665643) (lf 102816082665643)) (node (lf 679955) (lf 118758664699946) (lf 679955) (lf 679955)) (lf 3211601)) (node (node (lf 1433759) (lf 8265060179407863906358) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 137999715909668) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 193520556818464) (lf 123154362793995)) (node (node (lf 18143619751945) (lf 112157703045196) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819308705) (lf 134704671522884) (lf 12819308705) (lf 12819308705)) (lf 679987) (lf 112159246549068)) (node (node (lf 53328528744465) (lf 1130494775062216712) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385788735498) (lf 118756651433996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162383) (lf 837753100285984792))) (node (node (node (lf 11074183301) (lf 94566053969964) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 1130534358420930582) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834406036) (lf 118761215950928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490139)) (node (node (lf 10805715085) (lf 100063075139638) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 137999850127398) (lf 105015642841239) (lf 105015642841239)) (lf 7181492323) (lf 837764092583575559)) (node (node (lf 101715631349897) (lf 116555346903124) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161600707) (lf 1130534362313244752) (lf 14161600707) (lf 14161600707)) (lf 2023606) (lf 116557293224020)) (node (node (lf 2885984291) (lf 134699301978120) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 972865490508840982) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277083) (lf 1008889886931681304))) (node (node (node (lf 1188959098322862084) (lf 8265060178308352278580) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 1130493677161185312) (lf 7449468971) (lf 7449468971)) (lf 52232909905995) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 954865382698156090) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 134703328297008) (lf 1515701) (lf 1515701)) (lf 61030076604459) (lf 1008905279020367883)) (node (node (lf 14698373275) (lf 119854821326938) (lf 14698373275) (lf 14698373275)) (node (lf 117111747289221) (lf 720650713478463496) (lf 117111747289221) (lf 117111747289221)) (lf 1153058959936815324) (lf 7114358791)) (node (node (lf 12148121765) (lf 137998104920076) (lf 12148121765) (lf 12148121765)) (node (lf 7449747535) (lf 118757322899478) (lf 7449747535) (lf 7449747535)) (lf 3211569) (lf 810742497637990444)))) (node (node (node (node (lf 548899) (lf 837764096744439852) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 1130507970007253012) (lf 12416491657) (lf 12416491657)) (node (lf 12396716473473078771728) (lf 828755801064947750) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227975)) (node (node (lf 139271) (lf 98963563511860) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 1130496975964553252) (lf 3959857203) (lf 3959857203)) (lf 6510338139) (lf 3506553)) (node (node (lf 3691192343) (lf 102262635315258) (lf 3691192343) (lf 3691192343)) (node (lf 4228341815) (lf 16443179102) (lf 4228341815) (lf 4228341815)) (lf 16040706222) (lf 1008908577555300359)) (node (node (lf 4228112407) (lf 8053981290) (lf 4228112407) (lf 4228112407)) (node (lf 1777861) (lf 7305577262904345001996) (lf 1777861) (lf 1777861)) (lf 3178761) (lf 7822194189957278826520))) (node (node (node (lf 2483101701) (lf 1008900881242652716) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742114) (lf 137998776008726) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698569923) (lf 14497022000) (lf 14698569923) (lf 14698569923)) (lf 3391829)) (node (node (lf 1187857) (lf 918834387595395126) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 137999849750566) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709622460577) (lf 810731499300257803)) (node (node (lf 1261025489527668744) (lf 112157703094348) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17181425848) (lf 1130514570432561222) (lf 17181425848) (lf 17181425848)) (lf 2023651) (lf 112159246647372)) (node (node (lf 10625756950164884619280) (lf 134702523547656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982156300482) (lf 118759604977676) (lf 981897982156300482) (lf 981897982156300482)) (lf 3293455) (lf 7822338305145354944536))) (node (node (node (lf 1105927) (lf 819754095744565300) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1130496975293464602) (lf 130303739076749) (lf 130303739076749)) (node (lf 5570617367) (lf 972886383914434622) (lf 5570617367) (lf 5570617367)) (lf 3440993)) (node (node (lf 14027071633) (lf 100063075188790) (lf 14027071633) (lf 14027071633)) (node (lf 135801968320663) (lf 138001058709546) (lf 135801968320663) (lf 135801968320663)) (lf 195719848542276) (lf 981879282806915079)) (node (node (lf 7969822186296669536392) (lf 116556286476372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8338874188302428700867) (lf 138004682965102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3080313) (lf 119855828107354)) (node (node (lf 11208532131) (lf 1103463281961631756) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871693) (lf 765694406333644822) (lf 130305886871693) (lf 130305886871693)) (lf 3277089) (lf 83570937593880))) (node (node (node (lf 1253513) (lf 918833288083767348) (lf 1253513) (lf 1253513)) (node (lf 11745452199) (lf 1130496975696117792) (lf 11745452199) (lf 11745452199)) (lf 1558297154224209946) (lf 3244399)) (node (node (lf 10182836929063844724740) (lf 981886980059775034) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 138002265882672) (lf 1531963) (lf 1531963)) (lf 1630361895557480490) (lf 98963160465415)) (node (node (lf 10403094669) (lf 123152416669792) (lf 10403094669) (lf 10403094669)) (node (lf 6912860231) (lf 118759604944904) (lf 6912860231) (lf 6912860231)) (lf 25636356158) (lf 7517011979)) (node (node (lf 810742502000967812) (lf 1130507969470382092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6375989319) (lf 118759605092378) (lf 6375989319) (lf 6375989319)) (lf 3326257) (lf 810742498980167724))))) (node (node (node (node (node (lf 90117) (lf 8264961094718503436332) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 1103464382010146836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 101165807566880) (lf 16040730831) (lf 16040730831)) (lf 3424567)) (node (node (lf 1155085) (lf 954862085102796852) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1130512368859136032) (lf 16040583343) (lf 16040583343)) (lf 9224362949183415074970) (lf 3482023)) (node (node (lf 14295408787) (lf 1008908578226700346) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 16442441776) (lf 105015911276715) (lf 105015911276715)) (lf 7584211051) (lf 98965107179572)) (node (node (lf 120957017735308) (lf 123152819372128) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630405) (lf 1071931485487611912) (lf 1630405) (lf 1630405)) (lf 3195139) (lf 8053899275))) (node (node (node (lf 1597573) (lf 8265096202707324796972) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 137998642167828) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 909828290939273254) (lf 15101206673) (lf 15101206673)) (lf 3260747)) (node (node (lf 81605370723245044590002182) (lf 98964100481076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1130507971080994852) (lf 12148170899) (lf 12148170899)) (lf 6376087631) (lf 3359103)) (node (node (lf 819738705199775878) (lf 954875279242330188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11732412989545260630046) (lf 1130514569895690302) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 202317723713616) (lf 102261695397899)) (node (node (lf 12819112095) (lf 1130485978969063432) (lf 12819112095) (lf 12819112095)) (node (lf 1712265) (lf 8781316788803793485836) (lf 1712265) (lf 1712265)) (lf 3326217) (lf 6862999526919656341528))) (node (node (node (lf 4630683653) (lf 94565517000748) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1130512368188047382) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 936856486981271620) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408215)) (node (node (lf 2214731785) (lf 981884781036519478) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1103489671985922086) (lf 34638307581975) (lf 34638307581975)) (lf 1153045214430625952) (lf 981868290710913048)) (node (node (lf 101715631349911) (lf 981901274516242516) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294659) (lf 1130517869235929162) (lf 4765294659) (lf 4765294659)) (lf 2056371) (lf 1008922873824018516)) (node (node (lf 1319065) (lf 1103490769484300296) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 720657310548230164) (lf 1679437) (lf 1679437)) (lf 3227927) (lf 954846691940007960))) (node (node (node (lf 1122439) (lf 837768493448773684) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1130511268944838682) (lf 1433647) (lf 1433647)) (node (lf 188022797156374) (lf 118760812560458) (lf 188022797156374) (lf 188022797156374)) (lf 3424613)) (node (node (lf 1812127763) (lf 8265060181606887161914) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 138003206193194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029808365639) (lf 94565113888779)) (node (node (lf 10404224882845061103626) (lf 1008926171352268890) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11953868503918561476612) (lf 666607517949919240) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2056413) (lf 123152416636939)) (node (node (lf 8338730055520019054755) (lf 1130491476795719692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 101165136855062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3309863) (lf 83570937692184)))) (node (node (node (node (lf 286727) (lf 7527109346167288709164) (lf 286727) (lf 286727)) (node (lf 12282355879) (lf 1103473178103300116) (lf 12282355879) (lf 12282355879)) (node (lf 1071971074416656582) (lf 891800693458386976) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3309887)) (node (node (lf 9887797121270329483274) (lf 981883682330198068) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1369155862660497452) (lf 1130517866417356832) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 15101305045) (lf 3506547)) (node (node (lf 117108257235077) (lf 102261695742010) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078618) (lf 134703463465030) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7584210991) (lf 100064618692662)) (node (node (lf 2214846491) (lf 8053899364) (lf 2214846491) (lf 2214846491)) (node (lf 14027382921) (lf 6051198665889813790732) (lf 14027382921) (lf 14027382921)) (lf 3318163) (lf 9060679786))) (node (node (node (lf 1335443) (lf 954857687056285740) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1130491477466808342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 1071957877524906022) (lf 6107603027) (lf 6107603027)) (lf 3457357)) (node (node (lf 1302663) (lf 837769592960401462) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1130517866685792292) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 3473791)) (node (node (lf 18143619768341) (lf 1008918474234003532) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292335) (lf 1103512763341062206) (lf 12819292335) (lf 12819292335)) (lf 202317723467824) (lf 954875280248963148)) (node (node (lf 855771900802187414) (lf 1103472077786349576) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 58829979623499) (lf 972867688861040652) (lf 58829979623499) (lf 58829979623499)) (lf 3260685) (lf 810731503327019032))) (node (node (node (lf 10000375941) (lf 94566053888044) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 134704671146006) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 936859785516154954) (lf 121510599237781) (lf 121510599237781)) (lf 3391835)) (node (node (lf 5436088337) (lf 1008906379203444790) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 1130517866820010022) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 83571944243224)) (node (node (lf 119307817394325) (lf 1008922872280514644) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 134704671621200) (lf 13356277955) (lf 13356277955)) (lf 9224480056518695862450) (lf 116555346771975)) (node (node (lf 15100813465) (lf 1130517864806744072) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 891794096388620308) (lf 44535388872717) (lf 44535388872717)) (lf 3490073) (lf 1008889886126374936))) (node (node (node (lf 1122313) (lf 837768494790950964) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 137999044821018) (lf 7449485359) (lf 7449485359)) (lf 15101272217) (lf 3359079)) (node (node (lf 10403111059) (lf 918836586618650682) (lf 10403111059) (lf 10403111059)) (node (lf 1515703) (lf 16845832240) (lf 1515703) (lf 1515703)) (lf 1612349146651181094) (lf 918833285130780683)) (node (node (lf 12550660251) (lf 119854821310554) (lf 12550660251) (lf 12550660251)) (node (lf 14295867589) (lf 972859992011096072) (lf 14295867589) (lf 14295867589)) (lf 2007277) (lf 123153356161035)) (node (node (lf 11611185315) (lf 1130494775330652172) (lf 11611185315) (lf 11611185315)) (node (lf 5436465227) (lf 7674737329858134196246) (lf 5436465227) (lf 5436465227)) (lf 3260715) (lf 7822230229749414133804)))) (node (node (node (node (lf 548875) (lf 837764095536480300) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 134702523645972) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192721) (lf 118758262046756) (lf 62128917192721) (lf 62128917192721)) (lf 3195205)) (node (node (lf 13758472325) (lf 1008905280094470196) (lf 13758472325) (lf 13758472325)) (node (lf 1369155862660481040) (lf 1130534359092019232) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1810645) (lf 3424633)) (node (node (lf 14295670933) (lf 102262098411578) (lf 14295670933) (lf 14295670933)) (node (lf 483373) (lf 138002669437008) (lf 483373) (lf 483373)) (lf 110620845065368920025317422) (lf 918836583665713159)) (node (node (lf 2080595991) (lf 7517061222) (lf 2080595991) (lf 2080595991)) (node (lf 14564335813) (lf 828743704692031500) (lf 14564335813) (lf 14564335813)) (lf 3514795) (lf 6641602569237720039448))) (node (node (node (lf 1089541) (lf 981879283881033772) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1130494776001740822) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 118759605223466) (lf 14698586323) (lf 14698586323)) (lf 3244369)) (node (node (lf 1695903) (lf 918834386253217846) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 1130534359360454692) (lf 99517816152213) (lf 99517816152213)) (lf 1585320401457250336) (lf 9060679691)) (node (node (lf 1261025489527685140) (lf 112158239916108) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17248542881) (lf 138003206406212) (lf 17248542881) (lf 17248542881)) (lf 203416228479026) (lf 112159246565452)) (node (node (lf 1297054836638023696) (lf 1130496974085505032) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 120410416455883) (lf 882806691430170636) (lf 120410416455883) (lf 120410416455883)) (lf 3211535) (lf 837753100688637976))) (node (node (node (lf 13221666949) (lf 6863008549512073887796) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1130491477735243802) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 14497022046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 14026940557) (lf 100063612010550) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 1103512761730449446) (lf 105015642742935) (lf 105015642742935)) (lf 7181459491) (lf 837764092583575563)) (node (node (lf 119309428072601) (lf 116555749556308) (lf 119309428072601) (lf 119309428072601)) (node (lf 15235342531) (lf 16443441246) (lf 15235342531) (lf 15235342531)) (lf 3080313) (lf 1008926172358901850)) (node (node (lf 2886000675) (lf 137997836861448) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 720658410059857942) (lf 114912724082885) (lf 114912724082885)) (lf 3293467) (lf 1008889887468552216))) (node (node (node (lf 1188963496839159814) (lf 918833286741590068) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4228243495) (lf 1103473178908606496) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3441003)) (node (node (lf 1220629) (lf 954865383100809274) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 138001863180336) (lf 12416622745) (lf 12416622745)) (lf 1630363545429098570) (lf 98965107015732)) (node (node (lf 981886983952621714) (lf 119854284488794) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 954875284410613892) (lf 828753600028393480) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449862207) (lf 9060565092)) (node (node (lf 11611185285) (lf 134702523580428) (lf 11611185285) (lf 11611185285)) (node (lf 5302214727) (lf 1071975468637208598) (lf 5302214727) (lf 5302214727)) (lf 3244337) (lf 810742497772208172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828888695078956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 1130512368053829652) (lf 1515685) (lf 1515685)) (node (lf 14027448525) (lf 101166210220070) (lf 14027448525) (lf 14027448525)) (lf 3293511)) (node (node (lf 253969) (lf 98964100382772) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 134701180649508) (lf 3959873587) (lf 3959873587)) (lf 794719) (lf 3539321)) (node (node (lf 3691241495) (lf 102262635364410) (lf 3691241495) (lf 3691241495)) (node (lf 4228341807) (lf 16845832286) (lf 4228341807) (lf 4228341807)) (lf 16040706222) (lf 1008908580172857402)) (node (node (lf 6375596055) (lf 1103458883646619656) (lf 6375596055) (lf 6375596055)) (node (lf 14564237449) (lf 7453151215494289850380) (lf 14564237449) (lf 14564237449)) (lf 3211529) (lf 774702705502683160))) (node (node (node (lf 4630585349) (lf 1008900881376870444) (lf 4630585349) (lf 4630585349)) (node (lf 102266259734699) (lf 134702523662358) (lf 102266259734699) (lf 102266259734699)) (node (lf 14698569875) (lf 12348801072) (lf 14698569875) (lf 14698569875)) (lf 3424597)) (node (node (lf 1140957193) (lf 8265096208204882935862) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 134702523793446) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 141302345441441) (lf 837753097467133959)) (node (node (lf 88520954929301) (lf 112158239965260) (lf 88520954929301) (lf 88520954929301)) (node (lf 140750240546976) (lf 1130517868967493702) (lf 140750240546976) (lf 140750240546976)) (lf 2023635) (lf 112157702848523)) (node (node (lf 1297089471455625232) (lf 138001058430984) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 113263389532354) (lf 101164465766412) (lf 113263389532354) (lf 113263389532354)) (lf 3326223) (lf 918817893578801176))) (node (node (node (lf 73735) (lf 819754096281436212) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 137999044444186) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375923735) (lf 118760007254078) (lf 6375923735) (lf 6375923735)) (lf 3490145)) (node (node (lf 936836693155217544) (lf 100063612059702) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 1130507971483648042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 195719848542244) (lf 94567060504620)) (node (node (lf 7969822190145161576584) (lf 116556286525524) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 134706147213406) (lf 1613893) (lf 1613893)) (lf 2056411) (lf 119854821228555)) (node (node (lf 11476967587) (lf 1130484879725854732) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 891795194289455126) (lf 114912724033677) (lf 114912724033677)) (lf 3162407) (lf 83569998086168))) (node (node (node (lf 106507) (lf 8265096207105371308084) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 134700912214048) (lf 12819226795) (lf 12819226795)) (lf 1558295504352788506) (lf 3285391)) (node (node (lf 10182981044251920580612) (lf 981886980462428218) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341803) (lf 134704133701680) (lf 4228341803) (lf 4228341803)) (lf 15906480301) (lf 98965107064884)) (node (node (lf 10805747853) (lf 123153356193888) (lf 10805747853) (lf 10805747853)) (node (lf 12027736546106338197510) (lf 101164197330952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 210014103650366) (lf 9060679780)) (node (node (lf 1368103) (lf 1130512367516958732) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 101165405290522) (lf 7449731143) (lf 7449731143)) (lf 3375413) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 155653) (lf 819749697295401004) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 1130485979774369812) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198023) (lf 118759605141536) (lf 13893198023) (lf 13893198023)) (lf 3522871)) (node (node (lf 9887652990688889487364) (lf 8265123228703135580212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 1103492970118201376) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14832853205) (lf 3359091)) (node (node (lf 10268876933) (lf 1008908578629353530) (lf 10268876933) (lf 10268876933)) (node (lf 105015911211163) (lf 16845094960) (lf 105015911211163) (lf 105015911211163)) (lf 7584211047) (lf 98964099989515)) (node (node (lf 120956615032972) (lf 123153356243040) (lf 120956615032972) (lf 120956615032972)) (node (lf 13356277897) (lf 5534689831825006821388) (lf 13356277897) (lf 13356277897)) (lf 3219847) (lf 7517061127))) (node (node (node (lf 1204359) (lf 954857685714108460) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1130534358286712852) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 936849888703545382) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3342667)) (node (node (lf 1302673) (lf 7527109351664846848054) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 1130512369127571492) (lf 12550856883) (lf 12550856883)) (lf 6376087583) (lf 3383707)) (node (node (lf 819742003801809030) (lf 981896876067078220) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819325111) (lf 1130517868430622782) (lf 12819325111) (lf 12819325111)) (lf 202317723713584) (lf 102262634921991)) (node (node (lf 10671579287) (lf 1130488177992351752) (lf 10671579287) (lf 10671579287)) (node (lf 1777801) (lf 972859992279531532) (lf 1777801) (lf 1777801)) (lf 3178765) (lf 810731502521712664))) (node (node (node (lf 4630814725) (lf 94566053871660) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 1130514567211335702) (lf 3288703019) (lf 3288703019)) (node (lf 186922681532436) (lf 118760410644548) (lf 186922681532436) (lf 186922681532436)) (lf 3424599)) (node (node (lf 3288473609) (lf 981884781439172662) (lf 3288473609) (lf 3288473609)) (node (lf 1396149973036711958) (lf 1130512369261789222) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1153045214162190496) (lf 1008889888475185176)) (node (node (lf 119307817394327) (lf 981901275053113428) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033730115) (lf 138003206455370) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 1008922871206674443)) (node (node (lf 15100813465) (lf 1130512367248523272) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921925) (lf 828753600833699860) (lf 44535388921925) (lf 44535388921925)) (lf 3277079) (lf 8265123213309972791320))) (node (node (node (lf 1237127) (lf 837768493582991412) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1130512368456482842) (lf 3288719403) (lf 3288719403)) (node (lf 15101272277) (lf 1071971067906211920) (lf 15101272277) (lf 15101272277)) (lf 3457381)) (node (node (lf 10134659219) (lf 918836585276473402) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 138000118562858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 56631493189671) (lf 94567060602924)) (node (node (lf 10404368998033136959498) (lf 119853613351002) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13758931139) (lf 6051207670890045292552) (lf 13758931139) (lf 13758931139)) (lf 2105589) (lf 123154362925152)) (node (node (lf 1351717) (lf 1103472078054785036) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1071957876451164182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326247) (lf 6715425585324827770924)))) (node (node (node (node (lf 548871) (lf 8043618180232095678508) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 1130496974890811412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 118757993988128) (lf 1712209) (lf 1712209)) (lf 3350935)) (node (node (lf 11611021453) (lf 981883682867068980) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795126800) (lf 134700912590880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101305037) (lf 3252619)) (node (node (lf 117110136316053) (lf 102262098395194) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998013082) (lf 138001998348358) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7449960551) (lf 100062672109579)) (node (node (lf 2214846487) (lf 7517061220) (lf 2214846487) (lf 2214846487)) (node (lf 1777863) (lf 6124985642184786214924) (lf 1777863) (lf 1777863)) (lf 3350935) (lf 8053932043))) (node (node (node (lf 1597587) (lf 8265123224305089069100) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1103472078725873686) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 745555) (lf 891803991993270310) (lf 745555) (lf 745555)) (lf 3490125)) (node (node (lf 1433735) (lf 837769593363054646) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 134704671260708) (lf 1482805) (lf 1482805)) (lf 53332689952801) (lf 3506559)) (node (node (lf 13745439023113) (lf 1008918474770874444) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 1130534361105285182) (lf 12819292319) (lf 12819292319)) (lf 811091) (lf 1008918473160097799)) (node (node (lf 1318945) (lf 1130493675550572552) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 828753600296828940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293453) (lf 810731503863889944))) (node (node (node (lf 11074117765) (lf 94565517049900) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 134700241502230) (lf 3288703013) (lf 3288703013)) (node (lf 119311307415701) (lf 118760813297738) (lf 119311307415701) (lf 119311307415701)) (lf 3440987)) (node (node (lf 5436219409) (lf 1008906379606097974) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 134704671277094) (lf 101717107859607) (lf 101717107859607)) (lf 6778806339) (lf 83571944325144)) (node (node (lf 119307280490633) (lf 1008922872817385556) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 138003206504528) (lf 13624713411) (lf 13624713411)) (lf 2007253) (lf 116557293109332)) (node (node (lf 1335331) (lf 134704671031304) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104516) (lf 118757188681748) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3195163) (lf 1008889886260592664))) (node (node (node (lf 9739988966106397196292) (lf 7822338320538517733428) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 1130534358689366042) (lf 3154468903) (lf 3154468903)) (lf 123159866671256) (lf 3457383)) (node (node (lf 12013723795) (lf 8265096210403906191418) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 134702925594672) (lf 12416639129) (lf 12416639129)) (lf 1612345298024710182) (lf 1008905279020367879)) (node (node (lf 12550627475) (lf 119853881802842) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 675614717204676616) (lf 13758931077) (lf 13758931077)) (lf 2007261) (lf 9060532324)) (node (node (lf 12148056227) (lf 1130496974353940492) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 972886381230080022) (lf 5436465223) (lf 5436465223)) (lf 3309867) (lf 8043591158634331406380)))) (node (node (node (node (lf 286739) (lf 837764095804915756) (lf 286739) (lf 286739)) (node (lf 1515687) (lf 138001058529300) (lf 1515687) (lf 1515687)) (node (lf 12396644407632502292496) (lf 118759605174308) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162439)) (node (node (lf 13758734477) (lf 1008905280631341108) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 1103473179177041956) (lf 1466419) (lf 1466419)) (lf 1810637) (lf 3449251)) (node (node (lf 7822230218758660702340) (lf 102262635282490) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434221) (lf 16443441336) (lf 434221) (lf 434221)) (lf 1958094) (lf 918836583665713163)) (node (node (lf 4228112411) (lf 8053932134) (lf 4228112411) (lf 4228112411)) (node (lf 1712325) (lf 7010429357724455305228) (lf 1712325) (lf 1712325)) (lf 3547567) (lf 6715389545532692463640))) (node (node (node (lf 872488965) (lf 981879284283686956) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 1130496975025029142) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 101166479032362) (lf 14295916739) (lf 14295916739)) (lf 3342673)) (node (node (lf 1695919) (lf 918834386655871030) (lf 1695919) (lf 1695919)) (node (lf 101716973625493) (lf 1130496976098770982) (lf 101716973625493) (lf 101716973625493)) (lf 1585320401457250336) (lf 810731499300257799)) (node (node (lf 1261021641035644936) (lf 112157300408396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17248493729) (lf 138001863393348) (lf 17248493729) (lf 17248493729)) (lf 2007219) (lf 112159246598220)) (node (node (lf 10625756950164884619280) (lf 134699301601288) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410282221763) (lf 909828289194442764) (lf 120410282221763) (lf 120410282221763)) (lf 3244303) (lf 837753101091291160))) (node (node (node (lf 13221798021) (lf 819754094939258932) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1130493676758532122) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 130856380727406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375457)) (node (node (lf 10805715081) (lf 100062672502838) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322663) (lf 1130534359494672422) (lf 135802505322663) (lf 135802505322663)) (lf 15235301538) (lf 954857684640038919)) (node (node (lf 6789122479188201341064) (lf 116556286427220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161633475) (lf 16846094430) (lf 14161633475) (lf 14161633475)) (lf 3080313) (lf 119853881704455)) (node (node (lf 3422871587) (lf 1103512759717183496) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082829) (lf 828753600967917590) (lf 114912724082829) (lf 114912724082829)) (lf 3178785) (lf 83569998069784))) (node (node (node (lf 1122437) (lf 918833287144243252) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 1130494776672829472) (lf 7449468967) (lf 7449468967)) (lf 1558297154224275530) (lf 3457387)) (node (node (lf 46732801122323) (lf 954865383637680186) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 134703462531120) (lf 12416622745) (lf 12416622745)) (lf 1630363545429098538) (lf 98962892029959)) (node (node (lf 10805797013) (lf 119854821359706) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 747672311242735624) (lf 1630279) (lf 1630279)) (lf 25636487262) (lf 7114358795)) (node (node (lf 12148056197) (lf 138001058463756) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 720660609083113498) (lf 6375989323) (lf 6375989323)) (lf 3260721) (lf 810742498040643628)))) (node (node (node (node (lf 1106053) (lf 918828889097732140) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 1130514567077117972) (lf 1351817) (lf 1351817)) (node (lf 15101206735) (lf 855785095410728998) (lf 15101206735) (lf 15101206735)) (lf 3342663)) (node (node (lf 647185) (lf 98964100399156) (lf 647185) (lf 647185)) (node (lf 12282405043) (lf 137999715532836) (lf 12282405043) (lf 12282405043)) (lf 6510338127) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 954875277900152908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 134706147819630) (lf 4228341791) (lf 4228341791)) (lf 16040706222) (lf 1008908577555300363)) (node (node (lf 6375858207) (lf 1130480481410842632) (lf 6375858207) (lf 6375858207)) (node (lf 1613961) (lf 7674512144379207122956) (lf 1613961) (lf 1613961)) (lf 3227913) (lf 774702705905336344))) (node (node (node (lf 1409392645) (lf 1008900881645305900) (lf 1409392645) (lf 1409392645)) (node (lf 102266125508770) (lf 138001058545686) (lf 102266125508770) (lf 102266125508770)) (node (lf 1744981) (lf 14496284720) (lf 1744981) (lf 1744981)) (lf 3473749)) (node (node (lf 2214731789) (lf 954863183272247350) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 138001058676774) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1153045214430691536) (lf 837753102634795032)) (node (node (lf 84122774184073) (lf 112158240014412) (lf 84122774184073) (lf 84122774184073)) (node (lf 17181425824) (lf 134704671539270) (lf 17181425824) (lf 17181425824)) (lf 2023603) (lf 112159246712908)) (node (node (lf 10805829785) (lf 1130507969201946632) (lf 10805829785) (lf 10805829785)) (node (lf 119860593524939) (lf 118756651810828) (lf 119860593524939) (lf 119860593524939)) (lf 3195157) (lf 918817893981454360))) (node (node (node (lf 188423) (lf 7527109350565335220276) (lf 188423) (lf 188423)) (node (lf 129753983303844) (lf 134702523695130) (lf 129753983303844) (lf 129753983303844)) (node (lf 188022797254726) (lf 936857580453101638) (lf 188022797254726) (lf 188022797254726)) (lf 3514795)) (node (node (lf 1204243) (lf 100063612108854) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1130512369530224682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1603336999258325028) (lf 94567060521004)) (node (node (lf 7969822190145161560200) (lf 1008926170010091610) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55530505150531) (lf 138004682096734) (lf 55530505150531) (lf 55530505150531)) (lf 2056379) (lf 123152013983751)) (node (node (lf 11476983971) (lf 1103464381473275916) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 118757322522646) (lf 130305886822541) (lf 130305886822541)) (lf 3211559) (lf 83570937610264))) (node (node (node (lf 221195) (lf 954862083760619572) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 137999447097376) (lf 16040452267) (lf 16040452267)) (lf 1126020867820241098) (lf 3375473)) (node (node (lf 10268876947) (lf 981886980865081402) (lf 10268876947) (lf 10268876947)) (node (lf 4228341787) (lf 138002668585008) (lf 4228341787) (lf 4228341787)) (lf 15906472108) (lf 98963160465419)) (node (node (lf 14832378005) (lf 123152416686176) (lf 14832378005) (lf 14832378005)) (node (lf 13893165251) (lf 1071957875511640072) (lf 13893165251) (lf 13893165251)) (lf 2105569) (lf 9060565094)) (node (node (lf 56628540137507) (lf 1130514566540247052) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 118757591334938) (lf 7449862223) (lf 7449862223)) (lf 3391797) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 286725) (lf 819749697698054188) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1103469879568367636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 101165807943712) (lf 16040714443) (lf 16040714443)) (lf 3211583)) (node (node (lf 9887797105876965343236) (lf 981883681524891700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672337) (lf 1130514567882424352) (lf 62125695672337) (lf 62125695672337)) (lf 14832853197) (lf 3391859)) (node (node (lf 12147957909) (lf 1008908579166224442) (lf 12147957909) (lf 12147957909)) (node (lf 102816351084699) (lf 138004682096688) (lf 102816351084699) (lf 102816351084699)) (lf 62129856897071) (lf 1008906381149601846)) (node (node (lf 120957017686156) (lf 123153356292192) (lf 120957017686156) (lf 120957017686156)) (node (lf 14564335815) (lf 5682263784414951669772) (lf 14564335815) (lf 14564335815)) (lf 3252619) (lf 7517061131))) (node (node (node (lf 1335431) (lf 954857686116761644) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1130488178931875862) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 118759605190694) (lf 1728595) (lf 1728595)) (lf 3375437)) (node (node (lf 1433745) (lf 7822257256844736544822) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1130514568150859812) (lf 12282388643) (lf 12282388643)) (lf 778319) (lf 3408255)) (node (node (lf 819742003734659206) (lf 981896877006602316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325103) (lf 138003206357054) (lf 12819325103) (lf 12819325103)) (lf 1657386792661942320) (lf 102263642062906)) (node (node (lf 12819095707) (lf 1103469878763061256) (lf 12819095707) (lf 12819095707)) (node (lf 972891882010476680) (lf 8781343810401557757964) (lf 972891882010476680) (lf 972891882010476680)) (lf 3195149) (lf 810731502655930392))) (node (node (node (lf 9463472261) (lf 94565114363948) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1103496267982045206) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 118760544862278) (lf 119311307530389) (lf 119311307530389)) (lf 3490135)) (node (node (lf 5435957257) (lf 981884782378696758) (lf 5435957257) (lf 5435957257)) (node (lf 1396146124410372118) (lf 1130514568285077542) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 9445746396616225063072) (lf 83569594793991)) (node (node (lf 119309428007063) (lf 1008922871475208276) (lf 119309428007063) (lf 119309428007063)) (node (lf 5570601027) (lf 138002266046538) (lf 5570601027) (lf 5570601027)) (lf 1859763) (lf 116557293060180)) (node (node (lf 1319057) (lf 1130514566271811592) (lf 1319057) (lf 1319057)) (node (lf 44535388921869) (lf 747678908312502292) (lf 44535388921869) (lf 44535388921869)) (lf 3293463) (lf 981868289167409176))) (node (node (node (lf 1368199) (lf 837768493851426868) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1130514567479771162) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493337) (lf 130856380121182) (lf 123709622493337) (lf 123709622493337)) (lf 3506533)) (node (node (lf 10403094675) (lf 918836585679126586) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1130534359763107882) (lf 12416639157) (lf 12416639157)) (lf 61029808136231) (lf 94567060668460)) (node (node (lf 10404369013426501148682) (lf 119853881786458) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14295802051) (lf 828744803935240200) (lf 14295802051) (lf 14295802051)) (lf 2105581) (lf 123152819290123)) (node (node (lf 55528894275619) (lf 1130493675819008012) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898083468) (lf 972881983183503382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162411) (lf 6862999537914772619308)))) (node (node (node (node (lf 155659) (lf 8264979109117012951084) (lf 155659) (lf 155659)) (node (lf 12416508069) (lf 134700106907668) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192781) (lf 828753601907441700) (lf 62128917192781) (lf 62128917192781)) (lf 3547567)) (node (node (lf 13758505101) (lf 1008905279289163828) (lf 13758505101) (lf 13758505101)) (node (lf 11216124826914795126800) (lf 137999447474208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1843421) (lf 3375481)) (node (node (lf 12147925125) (lf 102262635266106) (lf 12147925125) (lf 12147925125)) (node (lf 1126002723126591642) (lf 138002266783818) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7449960527) (lf 100064618741814)) (node (node (lf 4228128799) (lf 8053932132) (lf 4228128799) (lf 4228128799)) (node (lf 14564253833) (lf 6272559594774731063308) (lf 14564253833) (lf 14564253833)) (lf 3449251) (lf 9060679792))) (node (node (node (lf 1597603) (lf 981879283478380588) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1130493676490096662) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 680003) (lf 118758396641318) (lf 680003) (lf 680003)) (lf 3178833)) (node (node (lf 1695879) (lf 837769594302578742) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 134701181026340) (lf 3557072917) (lf 3557072917)) (lf 193520556818512) (lf 83571943604235)) (node (node (lf 18143619768329) (lf 112157300392012) (lf 18143619768329) (lf 18143619768329)) (node (lf 860289795624386718) (lf 1130517868833275972) (lf 860289795624386718) (lf 860289795624386718)) (lf 811059) (lf 1008918473160097803)) (node (node (lf 53328528793625) (lf 1103473177297993736) (lf 53328528793625) (lf 53328528793625)) (node (lf 99740291179273090748661770) (lf 972870987395973132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326221) (lf 819738703118647320))) (node (node (node (lf 13221601413) (lf 94566053920812) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 137998776385558) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 111063023206474) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473755)) (node (node (lf 9731940489) (lf 1008906380142968886) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 134701315244070) (lf 105015642841255) (lf 105015642841255)) (lf 6778806307) (lf 83571944390680)) (node (node (lf 119309428007061) (lf 116555078467668) (lf 119309428007061) (lf 119309428007061)) (node (lf 13624729795) (lf 138002668699728) (lf 13624729795) (lf 13624729795)) (lf 2007221) (lf 116557293158484)) (node (node (lf 2617548835) (lf 138003205914632) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 828747003898052630) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3244315) (lf 1008889886529028120))) (node (node (node (lf 9739988966106397196292) (lf 8043699249423435006004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 1103472079396962336) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3359083)) (node (node (lf 14161207443) (lf 954865382295502906) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 138001460478000) (lf 12416639129) (lf 12416639129)) (lf 61030076801099) (lf 1008905281637974068)) (node (node (lf 14698111123) (lf 119854284456026) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 828750301493461000) (lf 14295801989) (lf 14295801989)) (lf 1941725) (lf 6845923339)) (node (node (lf 99517413499043) (lf 134699570036748) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 891795195900248086) (lf 6376005711) (lf 6376005711)) (lf 3178801) (lf 8264952087519248678956)))) (node (node (node (node (lf 548883) (lf 837764096207568940) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 1103486372243030036) (lf 1368201) (lf 1368201)) (node (lf 12396716465226540220432) (lf 101166076379172) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211591)) (node (node (lf 918828891648401540) (lf 98963160858676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421747) (lf 1130494776941264932) (lf 3691421747) (lf 3691421747)) (lf 6510338139) (lf 3473785)) (node (node (lf 1237015) (lf 102262098444346) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 16846094520) (lf 1564735) (lf 1564735)) (lf 1958062) (lf 981886982408585274)) (node (node (lf 6375596059) (lf 8053981286) (lf 6375596059) (lf 6375596059)) (node (lf 14027366537) (lf 7231790286609372577804) (lf 14027366537) (lf 14027366537)) (lf 3383707) (lf 6862963498122637312024))) (node (node (node (lf 1409359877) (lf 981879284820557868) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654370) (lf 134700241125398) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916691) (lf 118758665076778) (lf 14295916691) (lf 14295916691)) (lf 3375445)) (node (node (lf 927837191354318982) (lf 918834387058524214) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1098979476296319140) (lf 134701314867238) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 193520556703776) (lf 810731504870522904)) (node (node (lf 1261025489527685128) (lf 112158239932492) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12752191648) (lf 1130534361507938372) (lf 12752191648) (lf 12752191648)) (lf 2056439) (lf 112157702848519)) (node (node (lf 1297089471455674384) (lf 137997836484616) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 120410416439491) (lf 936849886958714892) (lf 120410416439491) (lf 120410416439491)) (lf 3260687) (lf 837753101628162072))) (node (node (node (lf 7231862348606289805445) (lf 819754095341912116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 1130494776270176282) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834291348) (lf 130854232637534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408225)) (node (node (lf 14026940553) (lf 100063612026934) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 138000118186026) (lf 135802505322647) (lf 135802505322647)) (lf 55531981545509) (lf 954857688062918700)) (node (node (lf 7969714099905612644488) (lf 116555749605460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 134706148081774) (lf 15235375299) (lf 15235375299)) (lf 3080313) (lf 119853881704459)) (node (node (lf 6644097059) (lf 1130534357481406472) (lf 6644097059) (lf 6644097059)) (node (lf 112713566560397) (lf 747680007824130070) (lf 112713566560397) (lf 112713566560397)) (lf 3244321) (lf 83570400722968))) (node (node (node (lf 1187977) (lf 918833287546896436) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 1103475377931894816) (lf 7449600047) (lf 7449600047)) (lf 1558297154224275482) (lf 3506539)) (node (node (lf 46732801155093) (lf 8265123232001670463546) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515673) (lf 138001997414448) (lf 1515673) (lf 1515673)) (lf 1630363545428901930) (lf 98965107032116)) (node (node (lf 10805797005) (lf 119854821408858) (lf 10805797005) (lf 10805797005)) (node (lf 6912794691) (lf 101164196954120) (lf 6912794691) (lf 6912794691)) (lf 25636487230) (lf 9060614244)) (node (node (lf 99517413499013) (lf 1103486371706159116) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 828753601236353050) (lf 7449731147) (lf 7449731147)) (lf 3309873) (lf 810742498443296812)))) (node (node (node (node (lf 1204357) (lf 918828890037256236) (lf 1204357) (lf 1204357)) (node (lf 1515657) (lf 1103496267847827476) (lf 1515657) (lf 1515657)) (node (lf 15101206733) (lf 882806693175001126) (lf 15101206733) (lf 15101206733)) (lf 3162443)) (node (node (lf 647175) (lf 98963563561012) (lf 647175) (lf 647175)) (node (lf 12550840499) (lf 134702523777060) (lf 12550840499) (lf 12550840499)) (lf 6510338079) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 954875278302806092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 138004682702958) (lf 4228309039) (lf 4228309039)) (lf 16040706222) (lf 102261292744711)) (node (node (lf 10805829787) (lf 1103463281693196296) (lf 10805829787) (lf 10805829787)) (node (lf 1777873) (lf 972858892767887372) (lf 1777873) (lf 1777873)) (lf 3260681) (lf 774702706307989528))) (node (node (node (lf 2483134469) (lf 1008900882584829996) (lf 2483134469) (lf 2483134469)) (node (lf 102266259726498) (lf 1130507970141470742) (lf 102266259726498) (lf 102266259726498)) (node (lf 186922681647172) (lf 118760007991358) (lf 186922681647172) (lf 186922681647172)) (lf 3490133)) (node (node (lf 3288473613) (lf 954863184077553718) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1103486373450989606) (lf 1499191) (lf 1499191)) (lf 1013430876934635680) (lf 918817891967762439)) (node (node (lf 101715094462613) (lf 8265123246295321624660) (lf 101715094462613) (lf 101715094462613)) (node (lf 17181376672) (lf 138001997611078) (lf 17181376672) (lf 17181376672)) (lf 2056419) (lf 112158239719435)) (node (node (lf 1319071) (lf 1103489669972656136) (lf 1319071) (lf 1319071)) (node (lf 119860459299010) (lf 972859992816402452) (lf 119860459299010) (lf 119860459299010)) (lf 3227925) (lf 918817894384107544))) (node (node (node (lf 319495) (lf 8043618184630142189620) (lf 319495) (lf 319495)) (node (lf 129753983303820) (lf 138001058578458) (lf 129753983303820) (lf 129753983303820)) (node (lf 188022797254678) (lf 118760544124998) (lf 188022797254678) (lf 188022797254678)) (lf 3375461)) (node (node (lf 1543675923) (lf 7822338323837052616762) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1130514568553513002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603336999258325028) (lf 94565113888775)) (node (node (lf 1269787) (lf 1008926170144309338) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 5460866824533992112136) (lf 55531042086981) (lf 55531042086981)) (lf 2105595) (lf 123154362826848)) (node (node (lf 12013887651) (lf 1130485979237498892) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 891813891356016662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227943) (lf 83570400772120))) (node (node (node (lf 352267) (lf 954862084163272756) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1130507970812559392) (lf 12819226791) (lf 12819226791)) (lf 1126020867820241050) (lf 3408241)) (node (node (lf 99516071190675) (lf 981886981401952314) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959775259) (lf 16443441200) (lf 3959775259) (lf 3959775259)) (lf 1957999) (lf 98963563118599)) (node (node (lf 14832377997) (lf 123152819339360) (lf 14832377997) (lf 14832377997)) (node (lf 113263053914246) (lf 891787499318853640) (lf 113263053914246) (lf 113263053914246)) (lf 3162371) (lf 7114375179)) (node (node (lf 56628540203047) (lf 137998105296908) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 828753601639006240) (lf 14027448523) (lf 14027448523)) (lf 3522869) (lf 7822239236948668891180))))))
set_option maxRecDepth 524288 in
private def p22878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x278e424850d1099027e36c8d1701e233bc664827f00ce157404f81a306620cbc1698aeb13ea002c1f483f107fa02dc06c8b4e813f157c19f827100fe33bc664827f0aba083c1648213065e06a404f8cb50016278c4ef89e71a02267265aca7d153a26dc6808a38801701fc12380bf0015027e2ad809f07ee0ff41fd8cb51a33322459f4d1781e233bc6648cfe9a2b038c6784d1380da001408e4d11851e028a687c0bf007e343604282890b4e342e34f85f09a130ffc05b4cf199e2028a683c68d0b85341634685b499e316dc662cc83023903c610880f0851f16e414785f78b1617da550caa114d6066c5134aa18326065c527400980120dea005c26b0ab60a2465e85ef001601740308581146a290c2f38c89045613c45224a8b80fa01fc52c453f819a03144e540f184fe32ac03386d90ac2157c2ae85430a8209746788a8b065e0b241698cc5067e02dc0bb817b01e22a8456c8a3d15d6297c138819300fa0fa42a0853f00ba32f406680c5162626ec02383ff0802025c63f83db06b1340e52d819314712a865758aa104862b62675c621075d170634e85c0951709fc65586d9031206a40d381a319fe01fc1388a8b153a28bc52a8a71156203241fe8ceb025e2a8410989ac95171b6413f8cab19fe09c403f81a3035206245458a7d14722c141fe8d011a0626da675c05d19d5340e1098aea9a03017401c80c3025e33ee03680a3197332e42cc4a8b8db209fc6558cf119fe07440d181a703520624059856104ba019c1218a8b05920832545cd010ab6026406480cd19f62a2c66d8a869a0309c403f8d010bde16042d88a3d163601741fe80a29a0309c42ad828d0a4228f4589805d19f6336c5874cff842a2b6267ec67b0ba133ee138807f0ab60fdc2788833045617a42c285b3014603245298473151d33c613f855f0aba082419781a3042a0cfa662c55f01a20cfa65ac27100fe2be45538a87168e090c06483fd197932ae2ae8cb48db315842ae86d91956028413f825d196b077411f40a199562acc56a81cf00be1b6412085610aba32d404d80a103122c1c12e827b065e0afc67b4c85990a0a2265acb0719562b5436c82410ac2157412e827b047e00ac6748a6d00fa32d467380c91989339e133805f197932ae655818919e21b641298ae700fe2c1c1328b5d196606a4528805d03462a4c06480a30b6216046734cf984820a2265bccb70bb533ce0c9811c99cf0904671c5ef051132ae6628cab19f2275a655ccf304fe2b540568b0719ce33c436c8b0704a62b9c0e98265057e338c6554cf984322c7a67bc289190a080267ac69d0bb533ce0d6855f0aba0cbc175833e99e31b64677c5610aba097c130827b19db076c11f4cdf8d3a1852660c5cd0d3e16ca36cc6d9163d280606481b3014632e42ea46818a8614dc032806705c21a0236cccc915ce1b6403180ad13ae0cc45498cc1160d1b661988b0719922b9c36c824315662804549821913ae330602d80c91982099403f8cdf0352069c5ae8a5114da32cc0978ceb81c6028c2d885b30b0216142ea85cd036a125c0b24cdf8aba0cbc16582c914a22b540978cde99d3069c6564a018db2332457380b104fe2b545838243156628041988a9319ce08644eb4ce799be04a4098812f144a2944672c0e5023d337e0648cc100be06cc2eb85870b3a01ca500ccc915ce1b6458382431566091c500827f15aa074c13182bf0596294410c89d719c62a4c0bb817b19bd338e02f82010bb616042cc80c51982338c097800500d9338e02f812f023a0804670c5c50cf6178266fca6d01c6064c02f8a250432275c0968037018a334e08e806d198f170465bc69d0b3116f634f85bc8db33324573855b0aba334c4068833044e1b64663807f160e32dc6624cdd8d4a1a1266dc3d5077933660bb8a0099af171c0e9820119ab162c2f14cd389422d72668c6a70ce31a843384ccf819606ca666c5e30146162c2dc4ccb8aba156c65f4cc98aba09ec11d4cc7998233165498331163d33060c4855d0ab6062c0c68cc09987074c1004cab99562942660ca5114da32fe0758172997b0a240518cbb8bde32e634e85b0996f032414485ef0b0216c40518cb596ba32ce2ad83f907ea32c65a08c8916911a062ae80ab015a0cba2c8c5910d0132be24c84ae995b15742ad817299570b2c58f46058a9a0dac248844e8b2b16543024c99892a3262654c4410b2718fc2ab85930d311a8e2bc85978b2e1a8a2fec6a10bf9329e2a78ca68b2f165c3478556994f0a7415c46018d4a1802652c4af0c721a8432b4ca382120602650c42d08ed327e08c82c48d131a24299463b8d2a18ea09cc1390b97164c2e54c9d8c6e192635286488b1f163c30182c4993718dc320c6a50c8132660e3808f0305325e08c845e992b09e411c461186c6006c308869d0afd324e2a984af0cb31a4c34a8658992310a421f4c8f86160c3c646c1db191709ec11c4c89880a0d3c1e04c878a9e0bc415b4c858bb61a742f7430f8aba0c3a641c67b0b89320614f82b698ff02bc01844b3893212ca63ec69d0c5d31ee4e3847313a50f4e1a683d307fe0ee263cc4950ae131de2aa84db18eb1a44330c6a10cc131ce2a4853b034a069c16f4423875611ea20ec41d084602da638c5550aee1a3c637c6a50d4531b621a8437006131ae0ee8279041931a624b842d08e9) (q (ReplayFast.packedGroup 6 0x8b452b84e714ca29ac3aa84a112e51d56290838914d108b636c8287013a026c3aa84f115a2156c69341618b62179c115822d03a2058454b80a3043a03144d847558db20a1c0d48ccb1516027404f82450ea921262d885e701460584117478598de197a3aac1d309e209ac11585e70b0217bc282828a8bbb136c2998cdd0cbd0e2e17f88fa850f06a46658a8b013a1b6404f826b0136156c55a8a5900be139c56e8c8907162b7c57283f7032e028c2d885810bde1414148409d8352332c36c809f04d6026c2ad809d19120a1c2898ab515ca296456f83fd15ca11cc0cb808100be1774051838b819a0314570838b13651776040805f0b6616d42c285870b9a177c101801502c9144e1c88848850f06a404e8ccb0db2027c135809b050e0f6c278839714ae144c568439780fe017c0e983970456177433cc69f0bd1144e36c809b013e02740d4828707b613c42ad847312d90f6e03f81a90ab632246658a67158e2d1c0cb83fd19ce03340628b430716271a143c07f0ab63224665826b0482090c12385130a420a1c1ed8a67158e2d1c0cb805f072e0ff466644a59a0a177a1edc55b07ee13c41ed84a500be2bdc3aa44a587ee13c41ed807f094a161c2ef839707122b2a2c6c1c9067d12962ad85b50146065c24f8191094a25840e48a5287b701fc4ff8ab115a22d3c026805f01a6025c1cb83c307b6177459a8585068a33aa289cccb04d616341fb84f10a2619e42c385df0f0a2b4402f83968f0b156c3c28973072e2bde2398a568b1b091c03f855b191209ac4fe8ac7168e017c1cb83fd0bba177c2c285870b9a16d433c8513044a156c6448ccb14ce09ac5a383fd032e028c0b180c901c22a1c0bd8a1c875f090c120807f169a09ac2ad85210c2a0a1c112896d0b1a14240698af3075e028c4f1c161094a29aa1d7c07f169a16cc2da85850b0e18842ef8397158a2b1c54b8349075e013457b458d80fe2d345658b3b14d20e5c1fd858d0bbd244e28189e29223013c04b48498aba09ec11d8d2f19dd18562ae850312210a3e02380490309027604d8b4d0352332c36c809f04d6158c2ae855b051e33bc6648a8b013a27b455a8add017e0fec2c589b30c2a2b84290896f12262ccc6928331030518561d08ae28b1700d400480710406166400c85810c2a0dea04ec1a919960a3c677809b0db2027c135809d1a36162c12388470a0621222c5cb4d13d627ec4ce839707f6002204ec0c5017e02744ce428f813606a4665809f0db234746978a8b1a66162c29f828e8b17162c579c3ff15e5162e135855b196a162c06289a5138e31ec278896c996b0fdc1fd8b388b172d342ae855b0b162b145328b39072e13c42ef891112da16362c381611a61162e2c683970bc600242c589c70c3632d22c6c55d0ab6295c56384f1069224444b6837b02c21874051858d0b7500262ed85e30b02162c2cc861b001134ce04d8d2f169a06a466586d9013e09ac55a8add13660fec0628d2d1a6602d45798adf06920dec30a861b0b02162c2cc85e300e2001c1014d338352332c52c8a8b0aba0cbc15f820515ca177c0cb85871a6316d40514d2f8352157413d823b065e094c16582209a5b14fc135855d0ab62a2c52c8add15c226cc1fd852112de244c0b08d2b814616c42da85810b0e166430c8009801201c2694c68d0c31349613d8ad8966706a4665855d065e0afc14885ef0b0216c42ed80a3040a2cca68ec21f074a2c5a68dc3a3051d343e1cb837b1a07178c329861a851f01fc5a6826b051e0e5c2ed85df0b02161c2f785b519b6148459d8a69169e0fec0cb80a299b715744c98913044a0a32147c07f04d615745658a5715a20fc429081971326244c0518225051d2d3602f806115892cce0b08a56965f073411f4a8f951e0cc458d409d81920264135809d072e29d41988abc872f074c101409d819a032404e80990bc6162c30d839715060cc4586439786f60d0c597839707422cca597cb2f07362d3265ac34906f52bde1e1809695e7156c66d409f813e2bcc4db80c31a392bce10f8aea81e3157c19f409f8db2343c04d8ab904ea027c0c481a9034e068c52d807d1969027e078809b15721b646928af315ae027c6818d1a813f074c13a805f0ab6332c52d809f0406139c57b8c8915f213c45828d2788e614144b9409f9996296c687827500be177c2c385b5013e028a579cd0f157209d402f855d04f608ec129832f047e0bac15f81cd044208042f1858b073a0e4430d8af315ee0d0c273837a9a4b157403e807f14b62b5c656827b1a4700ac11f4d1b9a1e09d468d8cb595d6086c10f8cb49a43017c2ae82011986073456b8d1f84f608fa681cd231a06345e0bb8a7c81e31b64687809b157209d402f8cef13e2332403d8ad71a3e348468b80a301e228e40cd8b049a47062c0c68a5b199628e2690c1d300f609d402f855b0b6616d42c285870bd2177c10184e715ee322457c84f10456092c54e821b15d5347e4f880bd1a3b29f468dc33115d5345e03d81890346028c05e8a7c9a1f156c1fb83fb15432be46448af681e3332c52d809f832e2c1204dc6d90aba09fc0788cef1a2e027c0c4832f05d60b4c575855f067e062404d827100fe019c4fa8247051217bc2f885810b0a179c2d38d0f01b22a8405b817507fe0214003803d045613c450e4d0f93c614841088d0f1555) (ReplayFast.packedGroup 6 0xce417582f70e1507062ad81a10382289c53582c3118a1264465470b80be296c2f08a6104d22a5c2ad8721115a1c2c38688c5154a176c34e85ef051202e405b89c5155729b42b98a6a915b1c842f0831914c11c862f08a61152e15842ae88150e4222b41618a27023e00ac11f8b34954b017c2ae8cc304022cbc52c4a998632201254bc3130bc22a1c2ae82f1062a219a543c55f06712a0e0e4833c94eb126c2bc4a698aba29a2538c1a7065d29a611e823b005602c46564a53807601c251ec1a5199528be01a803713f205e450c49f5850627ae201851a93cf29642788a6693c731ec4d249c587d2101c20189e3197a03345a78b4308e629a24e0c4a1106d262613282671569235600380708bc3002c14185168b17144c1fa8ae48b0f01940d482cb023d1606662805f0b6e17840518511040d144e2ad8adf19122b721edc68d0bbd0f4e096811c875f031405f899c872f175c145c68d0b390a1e2ad89c719122712078c05f152d027e09781b2813b116c568400b872e026c1458ac70db2027c04e800b075e2ad403f855b19122b141fd8a3304d60cc41438a748017156c6448ac507f628cc02e83db04d603c40b0827b0a262ad4005807f13d6028c57985b1159616042908af6872f027436c809f04d6026c2ad805f072e03c40b080b504f60f4c64483c1005a0d046748587148628d41fd84e71a1d161e545855b1912017c1358ad9161a297c0e983fb09ce064c101800b0bbe27d42c38af30b6a2c4c06680a287a70e5c1458b0e872f086c1cb43af8aba156c13d823f005e28f21cbc28b013a1b6404f826b0ab6087c1cb8c89148a2a9c4e380c500720ebc144805f0be6161c2ce806d025e0cc454343af8482090c6648ade872f087c02f828b0db2027c1358397154e2a944d6853f07f6139c1d78aab0a4200241018989132e075c63b43af935a2a9402f8af30b16279a1cbc6d9013e0a2c02f826b0136073c1cb89c7045a32d459c80c5075d0e5e36c809f013a23541cb850d013e14fc0e7805f0db209ac10185db0b0216641e989c5007201b40978331150514fe06280bf0a7e2bcc4ce43d38db20fec2ed85810bde169404f855b0012294c57983ff07a626741de89c100f6093c0208a2e94a71b6404f826b139614841468cdb048233244d94a2f8786022246ac05f04d628bc4d18a43039e03141fd84e7075f002410143978516027404d855d0ab60e5c1d78a4514a628d21d7c3970516027404f809b0db215742ad83af11aa2ad4529c27b047e058401780f1147b0f04175899381660cba46ac5430a6e23541708d25132523562ad8c8905ee0bac4c9827b15ba139c46a81190fb5264e2ad8c890aba0cbc05983c1005e08fc56e884988b62b921d7c55d15be2b1c13d823b047e0584120802b150e33a4064818d14ce01f467383fd168d0e5e1458849161e026c04e884901e2058405a86d9013e156c1e0802d19d22af42ad8c8904d628f452184e713260e5c1d7824713bd28f6111826b161a297c1fd84e70326002c4c98397075e27d2424c331109127ee2ad8c89077a27ec1ea8b3a909301fc145809d0db2027c135809b0ab621245638a3314ea322414383fb1589212604f821f0b0a086c03f828b013a1b64135855b19c6090c5178aa714e232240c68aa507f62a622c2c0c9018a26a2145c09f0b0a0a2c06480c50662294a145c6d9147a13c4424858505160fdc040809f04d62a640c68ce304860cc4538c21b14e1338e0e98cdd84562d362f3858119c52a661228ce6947b21242c286d907ee020404f826b147a33245a68a791532087c4d94a99831a340410d8a98969b0cc42c24a3d8b0a158451e8b358436097251ec2411092161414586d907ee020404e809f0136157413d823f02c200ac6748a3d19ce03240628a53843e26a251ec18d0326294a424c58505161b641fb8081013a027c04d855d109228d413d823b047e0584120802b145633a40648a270316339a424c08104d613c40e9821f0436268c51780c504860e5c11585050bd2342c1464585813a28f42c2819b1635161604d809d01e2058413d828b0db20fdc040809f04d62b6400589f502ee297c0718849163611cc2c280c513760e8458b458580be028c2d985850b9a0592424c6d901360274078816104f62b64278828b07ee020404f826b1626033429088488517026c1458abc952f00dc036451383362b42145c09b05160cc453a428b8db2026c04f809d14660fdc040826b050f063410f821b1362340454b41618aba150c29b81a306620b84197409d81361b642ae81a9013a058413d8513065e0b2c58684e7157908b656384e71671058604e81a919961b6404d8a8b050e08b43aa828b158e14340b04b338d3e169a0b0c09b013e0f6c36c850502c10f6e06680bf15962bcc4f541618db2026c2ad8c89158a0fec5a6809f04d60f6c14685ef0b0205844b943db84862a5c10d8abc85171b6404d81a9199602741168755050e2a2c04f855b051632241ed8243154e086c587428b8db2139c0e9809f04d62ce45998b350456179c2c085ef05160a2429080bf16762bcc4fd4b358a1a1b62599c6d909ce027c1358243048e2a944fd821d15e62cec29f83f10a421434424c1d300be156c4b988490b022bde2f782908eab156c52b8a6709ce3224532422d850e06a4665809d013e026c36c855b09e2))) (q (ReplayFast.packedGroup 6 0x2d1428b49f1818a02ec4f84b45816a145256ec55d047e009c2b0855d047608fc05b81db15b92ce60948120964f101c28d4ae38506146a56ec0d304c127ee201861984fa146a1a0c27d047d05866758619018a296c30c80c7017602cc058855b0aba32cc0d1834113f62ce428f816115ba2ca45a38b5d060206aa56ec1611672186405d80c701660d044fd8cb30346156c2ae8add11f62b8c2b98c7c95c72ce42ae855b15ba02c40598619018e147c6598b5109362d6425c88f695bb058465981a306022c9c65981a30c32031c1a0816106022c941c38b2082c3058430c80c706822c3456e8ae315c12ce630c80bb018e02cc1a089fb16aa2d141a080b30c3202ec06389fb16aa2d0c1c38b3896ab0d042398b3f16aa18640638387169d334e5ae845b14a132d64ff8af3169d0d0665981a10c3203141a0845b160932ce669861895c70e1c57145bb8b76028a545cab3151509b602d826c9963156c6584c7d89e22c8a545cadb04e22cb252cca8b18fa05a40718a5898fb0c045a4c84914692c7e1e183bc963704b403749e78382279c5364aeb89e20ec2559c26f163d2ac62568c7c95330a2c3194a7f845e00540b146198c32058410a8aea8c3302cc058851f0c3128fe02d8d2a8c332d246758161161a2a2c0c4805b013633345588a7f14c22cb456d8b290342186451f80a301c616cc54c869f08e6173417f816895630584586809b199a2acc558861987ee1862558c16101362c346668ab319d62a2c0c4805b014616c434e85ef0ae62b9458d820f196a2ac2559cceb02c22c34545818900b62b9c5ae8cb3014616c434e85ef156632d612182888c33156c1fe86189693157c0d68161016602c428d8b4895ef04bc57b4b4981360cf25a0ccb516820fcc5a44ce78b62028a2cec59d0d1a17cc1484ccd9a0a09a456d4cbb83a6185a520c0a319760a42515c55b07ea0fe45918c891641277e4ef827504ee2b024efcad504e62cb230cc3fb071734645a3416182c206840d48ce884db028c2d8869d0b3201c20d5c4f111f505860b08ceb031202c402d855d144e28cc527807d0356339c1368a35047e00bc69a8a5104ea0e2c05980ab09ce0dfc5214617999a080a136c161016602c4136851f14a10e2e10185e30ca616e40518341818a28e2136c161146609b45278ce719d6289c2ad855d0682291423984f107150d060d58ceb144e01f40c480b300b6156c64483c114860d041a684e7148200ec1bd86170c321a7c34685830b6a006c05180e1018602ec5028a2b02f6277a0d5c0b10aba07340e9823f146905860b08317022e33ac0df81aa82c3058469381bf14fd34d605980b10a3d058605881171a4e058405980b11a6a147c5494d3589fe002a343c6a10d0e14ca693cd27025e030c0c481b29a27016c6894d3386020c8a697c28b0be5349e2eb868d0b3a34960978d1d8186346e02d80729a2700e40364d0f825e030c13385c68a2701fc040845b0a25334e0358cd29a0f016c67d4d0584de099457749c580b62712680c05b007601ba58fc27715cd2a662ad8b2319122a62559cab3041e2c7a677c4ad0831334e061858514f9171e02d85c70ca6178c1008015000e334a2e3c05b0b42171c68944a587fa32ca102c4a5040933b624b81b48c1319ec3044ceb833e069c674c55f0679339e2ad83f507f229146448a4299c72bbc1618a388bdb194c2f64a9d8aba2a746768ad699b729b41808ae69997076c12f4cc581ca161a30ec60d0c3933062d980a299730c040518cc102c531f6051841918fa16c2656cad706022bba655c397036532a602d80bb010a01bc63dc28b0b512d36071811c966b0c041144b2f885a2c4e24b8476961f01fc1144b0d8aba2a5a57bc05b018606340d9811d1a0e175a2d7c6350c1a16ba552c5ed0ca616b2551c1c303012a5e0ee8279047d2966527857314a1271665c806e918b10ac654470d8d4e192e350864a8d271a5434946478b72028a31cca61147a28fa2f3c6470cba1ab2115c6a10c7107062ad855d152e17840e08a3d0e1a2bbc51f805d0bce29fc0c689c5016202cc594822b15b608fc655802f03b62b041e08aa304ce2c8c04083f5118908ae115851b165908ae1fe822a938b28f43868a3f0bce29fc0c6805d15de158c2ad855d02e600ac01680e7030e271456d8a59154a2cb411583e907ee0f04591422b84ca01fc06480a30b662c2434f85e9042a08ac0e98ac0954b28fc28d840916522a6622d8b2094b302d428a8285042a2c224e2ca3d147e06342ad855d14d208fc1298095016a098c13e8aa3077a2cb4591808107ee231668087219612087c4de45e78e1a28f451f805d15de156c2ae819f02e605dc015802d01ce27e450c807b017e00f404285a70b4a1a7c34e85b30bce1c8411f80b504c609f41e08b2d16460fdc05188ad83362ca2390c9f900f62bbc56d82650456074c0e88ac11546083c584470d947a157c2b087210e1a0ce419e817704360982390c5430a6e0bac16f41c1952e178453088ad0e1a296c134855f0ac20ce40e08a5915161c8412e8a570432074c4d2822b018a2d320e0c5e114c2070413e8aaa915b07042f085430a6e082c385c2eb05b907062f08a61152e157c4568a570e160ce419e82eb038122b62af8cab0e420bac19c472194c21584386825d041e297a386c55d15322052385c5e10abe) (q (ReplayFast.packedGroup 6 0x100c00b80c7018a06ac57783010aba09c42ad80b90e2e02dc14085b88137005c06380c515f9005e04d800b0136005c1f48ae28137005c138855b0aba162c04d84a50c420c0447d850f16b9188600b809b094a2ca204dc09b0c420a044f54621802e18845158b288c4318842ae855b04e2162c180871702c2157c56885b911520b0c19c8a4f0e170bdc09246218b160c042ae82710ab6005c24e88f70abe2a0a2dcc5430a6e1c2a04dc0170136156c2dc8b3b19122d0a2dcc01701360fe45a7458b802e162c2528b5d07f60fdc1c5c55b0715162e00b832f0b160fe4572432f87d218620d5cafd15ae09f456e4017802e002c00b809b02c21574141832f035627ac56582d30a3e2924693845b167d06ae4fd81ab04ca058400b855d05060cbc15f809b00fa016c66185e30ca616e40518197167e146a0d5c9fb0136005c14189f502c2157419782bf00b62b845868cc9047e2b2c12081cd04ce33da00bc9fb04e201f402d855b19d625cc5868ccd014616cc34f85cd0c422c1c0d589f914b21b645908c891646005c5754a5999d62c7a4fcc1ab160e026c675807d00b627ec4b98b0d199a028c2d9869f0c4216c434e85a504e2156c52c8b250db234645918af307fe2d644fc4a59835633ac03e805b13f625cc5868ccd153906ae5838973161a09c45738adb15b229642b981aa94b325cc5868adb160e33ac03e805b13f6333405185b30d3e1734033827102be05842af8b2d067a29640a18124965b2c341668b48960f026c675807d00b627ec4b98b0d199a028c2d9869f0b9a0a045838b2d13d62c92596c271163f01f40b34b0785022c344f58ae0954308f41208d10953b028c2d9869f0b9a09c40b349fb93f6002c4fd809b13ea2bf24fdcb0515de065404d8afd13f62ce456b409b996a026a11dc301058622a2050c55b1541026e5a2800b168a026c13880a1047625ce675897294a714841484973968a277c03e805b014616c434e859900e201f402d80a30b661a7c2e68271000a059211dcb0d151625cc0ca823a92e7156c36c8b2115b614846448972847701f402d80a30b661a7c2e685b10d3a16645868b45013609c40af81ab0ae608ea4b6c05b197908ee66d8cf881432d14582409b84e2156c54e823b013602846568a531572139c281896c847733ac54e8b07161a2a2c1388b2d047601f402d855b014616c42d9869d0d3e18bc3108d210db22b6c2908d19082e2c7c5914d21953a2c1c5868a8b00fa016c05185b30d3e17342d8869d0b3228fc1808cf8960f2a74138807d00b6277c58380a3032a1b646568aee960f277c2d885b50d3a1a342cc85df160a32b46698065160d32b62908a52960f058402d8ad519a601c403980070252080415f8124960b2bbc583857316092ce603e805b1a0a028c2d9869f0b9a16c434e8599044609c40b0855b0aba32b438b816901ba0014071806f167228e254ec23b0a29145e13e8516847708ec695809b19d62a724b9cb2309e225ca54ec23b161a34ac04d8a8b00fa016c05185b10b661a7434f85990b9a2a7417f8cf984e201f402d8cf8965b156c2ae8cad160e23ec28188fc953b2b6c51fcae70ae62b9248bcb0508b628e211dc2711a56245c11d81950db2294c2908a3f15dd294e2ad89730a1a25ba51fc05b157234842738008847734ac0058d2b122e08ec1118a53147e2b42529c223122e28fc560857315a928fe03e805b014616cc34f85cd0b621a742cc827102be2a3c03884e7000a1b6466d8168922f277c59680a08477158405a855d02be10346958a3f047608fc0ed8261005e0dd403e805b014616c434e85990c5e245c205855b077e0f0c1eb84170a42294a51fc375147e2b9a48bcab9153a2c1c0e789169a43058405a855d065e0afc6908ab89a5702d428b4d278806102459d4b3f88062d3a0d5c55b0aba2cfc5728b5d19120c040d58b469a330d245754cf982d200140384ceb832a065c5944cb587da32d2102c20501452d0e5a783f5168532ee34f8620996b156c1f783eb071532ce03e8273151f016c05185b10d3a166403880070c2d059e1808166802f005c0b24a7f84c6146a520c2d3065d1a0634080b6947f016c0358ad7156a139c696451f8502147a1cbc397037108b61168cba93ff33e411e491780b628fa30ac2c30b8d176e1348273157109c62ad8b45094218546448b3f0bb627fc48b8b2904e2062c547427196ba290413883fb00fa016c0e98a3f89ce185a48bc9ff00fa0654180891693ff02ec0638cb4922f2d74138855b19122cfc1fd805b014616c434e85a5160a28fc48b8b4f15e60ffc5ac89fe922f1574290850d122d176e5a284a116ba156c30a8c89167e0fec03e8ae5161a2b4413a84e714fe176c5948195196529fe2508a7e9967156c6448a3f167d1856250861514ff0314582461589422d1c30a85e11651290604d8ad08bb7058402d855d161a09ec6648ad1047e0cbc1208275039a0afc10085db0d3a17bc1448b048c2b2d142508b5d07ee01f402d819504ee028c2d9869f0b9a17a430a8b0d15ca13c41808a7e8c2b12845688b4516ba0fdc03e819500b62c145208521169e18541c48b3e8c2b139c17e8614948309dc5204b59848e2d6263ec421016d2d6658f8b5096ab031451f4b2d84d609d455c46d98db22cb259bc09507cd294e02d8a53166d2d4601a8088968b) (ReplayFast.packedGroup 6 0xf40e680850b4e1a7c2d980a307ea274a0e6c0170482091c53489b28383037c095811c82cf00b41b94161802e26ea0a8c05d00be28ca050c017014205444d2821314bd0546050801702c202842af815104260ce20a8c1670602028458680170382054410789ba82a3005c4db855b0ac215744d6825d02a1070600b89e282cf02845868cfe82c326f41098b088143028400b81cd1349028605080170e4102862af83390142087c0b0415184862032078c05f0405028628b8d350bb6065403e80a1158e2b7c02f81d3060233a40788301158e176c0ca81670d3e181c00b89c700c606542af83391a66054415f82c3024a29120b3c07d0b9a05ec0e08a1c81e32b7c57c855b0ac2157412f89fd048e02fc40682290bd21a7c2d980a309462d1a050c16719d208ec1a583a30bb6065403e8017136203c44f189d303a62a1c05081430d3e181c0328301032a01f400b8d33057e047c06e81690ba219ec2f582290486086c4d6434b802e26dc1d08b008477005c1d189b2845b16dc051416782ce073610f8a8682cf176c0ca807d002e26c44e589b3136e017c06683eb0602074c05185b30d3e17342f48229048e26740b3817b13420706070816282cf0c040b341ab88d6131a0b3c55f0ac6130c00b855b0aba278c4e989cb135212b447b4161802e275c2b989d281e3150c29b82e5002e156c2ae89b1134626f44f1823a81431734239801702ce26f204ec283164d005e2f0801702c2016c2ad855d013a29845778639147a05cc4f3802b005a02845918c8907820efc59080b507d2101c1ff83c3035608fc54586d9165201fc0cd834b0145028600b809d0c7229842ad855d02c205cc0738a19025a279c51781c1010202845608b0d15b625cc27886d901e222b468340f187d2147a050c017013a18e4456809d15de005c31c8a610ab615740b0817301ce286409689e701e2166434e85b104ce020402d80a307ea2ca204ec017013a02845868973039a026c1d4822d196215cc1c5422d8ab6058402d855d045a0f4c0b989e7005a039c1e083bf07d20ffc1e1891708160d2c051807f146a144c572434b8b621a74317834b0a42105a205c05b15ce29443408a2487a7005c513845b14d508b651e801715550736203851e8143005c04d85db0ab6027464483a9002e05842ae81cd0142299456280c5147a05cc07385c6839b02740e6855b02c215741168a3d02e600b41e0840b07fe0d2e524845b169d08b62ed81cd0752005c02d8a6d14b6295c3aa83fb018a2a3c0048011040507362038514813b005c0e08b45013a2c3438b8a3d0c422d1404e8b0d0e2e156c2ae816102e6039c4f38a3d1566016c0e68a45143a2b7c01b812d00fe271405184a5168d07365a2809d161a1c5c2ad855d02c205cc07389e7147a2acc02d8081039a160405141cd802e0704586822d00b616c434e8599039a13c42c58a0c839b16c434e859900b6162c512409d802e026c5a2809d13be07342ad855d02c205cc07389e7147a27ac5a289df013a07341a583d30b030fd41fb8b5c87a729a4040855b0aba05840b980e701ba279c51e805b014616d434685c307a602044b643d380b628e450883d315710d2e2ad855d02c205cc07380dd147a171438541cd802e29b438b8a5b14ce299452b808107ee026c06280170382016c2ae80a30b6216d434e868d0b3217bc2ef834b144e0b0c10282010a020734550434b818a15741a5802b13fd0d2e034801700b61604689806d14aa00cc01d81db00620d2c531458182c201a402d8129023e0afc46a8200813b2d1404e8b0d0e2e28f400b81c10b7208b442484f119a508b62c08a50813b005c04d8b4513be27b451e809d168a277c4f68a3d1152279c1ba8b41045a245c534896d848225b2454c0810b73291422d8b46845b27b44f383751682016c4548a3f0b7201fc11649ed86ea2d0400b8a6d14ce295c04d84e70102005c5aa8a5a8b8f290c2e38a1a93d72b1c5228a1d0b8f0b0c09685c693cf030c0628d1713e122a61a483f30102176c51e805b014616c42d985b50d3a1a7c34685990b06177c45489e7013b027451949e78ab615740b0817301ce037451e805b03a6006c01b8a050586330a454c55b0aba05840b980e7147a283451a88a9156925ce6828ccd15ad22a609680f08e17016c5288ae715aa06641618cd70e1517162ad855d02c205cc07380dd147a005c0e0805b01020fdc2788ab5141a28d409682c3023a171433d85b70146030c05d8a7902ee27b22dcc0170136156c2ae816102e6039c06e8a3d00b62b9c5ae870b00fe12942e2867b0b6e028c06180bb0b711c5e00b89e68e17016c5288a2507a62b52340c07f006e04b467d462183322944522858189e228d21e9c2c307a5102e51e83750aba02d42ad816102e600ac11f8ab301ce037401680c7081a0fa400b805b0136102c1df83c30b022d2403f80a30b621a74317849b082916e666c8a928b03005c04d8ab300b62d745728ad1149e288c03f81d3058604b42c0458b806e2c6a138ccdf0b3106ae00b81610ab615745308adb1a4605ca04dc199033a293c51e8a6a802f058400b80b901860314063809b14fa2bf4005828308060cc4340409b802e0314582809b0806005c0628161017215742ad8271018e06ac57783010e2e02dc1408ab90abe162c45483390e16338a2c5c1610136)))) (q (q (ReplayFast.packedGroup 6 0x994545435786ae152a09dc13b02412cd6175833a965b1a4433084d8965315742b8452f8a5e0ac2593c4cb09b1130e24784c285d30ba46534b2589322c9429684f319a215d2592c49914ce2c8a51cc503099628e42794b23893211d2590c50109a213ca58fc4fb012a097a0b3c01f02cd2c6e2fe82b09613190422f4b0781e61102582c11917c52c060e5833e95fb31bc2bb4af98a662bce2ef843e95df177c2994aeb8c82325a573c49507c52b9626584da95c30eac23a4adf8856110256ec3ab09f12b6e219847c8b1f163c354469b858a16562ab85950d352b6630f86a895af331c08e4ad583be07842a54ad1892e192c32b84b0959701fc13286468aff017c0e7857e958f02041fa860a958b09cc0ce8d309583068c05b4ab983b608da55ac42b08ed2ace2708aab98ea155226fc4cb09bd2a9e29285910d2d2a963868476954303640688b9c953b11cc1d64a8b848e2a2a549c05102292a2e0428aa5161d2a1e13d80b694fb03140374a7981be038c5c345838b06166a1c5c26505120e2c5874a71834a03ac0934a6d89ea29ae18b8223050d299e2f186ad14cb140c2ba450f864a0a9414344a38946143c2ba4a6386321a8a530c495012a061a52fcc6f0ae9296e26484da94b310a42204a5789d6170c32f4a51885229422eec4c90bb9295624d8a75096217a43564a5194ea1104527c63b0d5129160838a4494930434522c2f305711e0e28185768edf1dbc3c14a438866181251fc1c9098128e626c8a358c1e19ca519c0d3012d28be24c84b08eff121421984508edf27ec3b786710efd28ae115866109b214b421f4a27885208ac21f4a2588660c32511c29f057528762438095143705c40c246278c4e13da50cc49b096128462a7857089ef140c27b4a0d83920cea4ffc48913fd189e2e28626940b195c25749ff82e211fa4fec49908f127ee348855693f3044418649f5881a12ba4f8c113057527b6084845093d7053c0c049e78b9a193a4f1c29f050d277e0ed823893af020403d83ce8eff274c3bf45b385e216ca4e9c08100fe26f24e7c6930ce50f3e20783ce93972cbc4e3c64d138b1a4c2ab49bd899613e24ddc57d0ae111ee215847a936f09ec1828a708c37017c30d8d2919aa34c400880f09367034405b427186f609c403849b1818a01c24d6c64704760c8a4d4c48f030d269601d837b04e201ba262c4fb07c912fe2628569097d268e0c7806c93430664161811c933b030402083cb01110d4e249857086a30d4c1a8854a92e701fc1378cb892db187c3268474922f32dc10048f787de182a46ac065035202da456c035079601bc454cc7b010d212605d803500dd1d5607281268e4300ec03647178796021a385c59900e1081e67082068db3320c00d459d8b3a01c2352c59d1a351a862b3833e8d3f00ac0fc469d85f2058a34ac03900e11a361a1837a8d17132463b4689851601ba342c28b1a351a0e097806c8ca3091c132807f0c8a001c328468180fe090c0e886508cf7331c0374675809a09641ee80968cdf065c305448380de331c241466d866615c2335c5e9095d19961338663817e00fc12786448cbb194c2f942e3825e120a16dc2db0a7a0b8a32dcd0306f5194e145807080e7016c03940a380be028a328c26519b9191603d8d0c8c2f017c30b420580be0812004c061001118fe03f8b348c73031c20a463587de33ba316c0811a3118ae03d8ca88c53157464741c1831a0702312c18d1a1d188603d8b5080e3016c038406f80b601ba0b1c07d02c5080602f8200811301ec044416580fa05920b4c07d02d10dee030837a810b01ec042420780be081a08ec05d02390eb604083ac810f01ec043408b80f6022a1e6c40f079908be03f822e876302041d8461f8d2a1a22309c6950c89180e34a86028c1f1a54331460d8d4218a22dfc68d0b7d182e34e8ce68aff1a742bf46078d3a187a2ffc60f0bfd17a632e865a8bc7197432845df8cba18fa2edc65d0c59176634186748ba31a0c33645cd8d0618aa2e3c6830cc9162635285888b8b1a9433745c38d4a19aa2dcc60d0c6916de33d85d88b071a7c2c145b58d3e184a299c68b0a65162634285328037162400d45838b06006a2bfc57f003501b6061805b00d9120e071805d19e50aee2a782ba841b019c106430b8aba0c2a228c54d08a111fe2ad847e8903156c240447d8ab6120a22bc55b08f9047e032811e824b0194092412780ca049a091c06502450486032812088ab153422b44538a9a114a227c54d089d0c362a684548573153c15c42bd8a9e0af215bc54f056d0c262ae830c850f1574184409b832a026a00bc017050d04fe09f8cc48b67153c64045b180ce31aa2d6c01713ad169e00b89ce8b17005c4e54581802e26da29bc0171361147e00b89a88a2f005c4d14515802e2692289c017137912962eb81b2881701940d08143023d01b6655806c87a70684032813b19c90efe27d825c875f09a406482888717342c2f4437f832a017c1618b4c80e70314039434b80d20dfa11dc6530c1508a62b483388407183431240a39986089464240a1950e028451e80170146271c5918af9148a084c10c85db00ba2b1c55382c3039e08042f186530b5a33a40bb89fd039b01ec05f824f007e0212051c21f002e157c4de833d010205d40bb8a3d002e26dc4d183af133a2684134805d0332) (q (ReplayFast.packedGroup 6 0x366e0158d9a9afb0a5c30f482f905e221a155ca71024600ac1558c8a8d3f014434f4a5f8f0a2b92293c499164a140c1d4857b14be149c353840d0cc235f41ef4cdb83860cfa543c30f0616322c0138cdb065205c464c8a871b0b0ecc66f4a5594aa36145284dc99b0233442bd4dc78932299251ac4cb0a4a09141268a351b0133e667c8d81899613d266dc48902e2336c2404d5f876a0aa21ecc3d9030531f66c0845e8837106c63e4adb892605c456d447b87560d7c587847b0c7a057c2ec8d5f061d184e21684970c262cba6d0c02100563682025c04b02292be62148af89b8b05e415c4dc381de048a59fcb3f095d37061ff83bc9b7f140c55349c58932271432686a91b7b36b42bc815f062e32da6d0c1151b4136ee24d8d0e9b73013c0c24d6f8bc635ba4f5c15313d5297e52f867c9b6f03cc0c04db5862e367e6cf85569b07057c6c14d6381ee2b7a2e6c2231ac5058e2e6863c8037058c67e801a9b4306046d081849b6710ac2114db1881e36be28185229b5b10ac5894823862a208a11ac2a9050d078e01381e3046a02da59dc49b167536ae18a8d9890af355c192816b02420b6a3d4c7a910ae36946d4c42d192d369e268850109e9369624b88889b47322c0c08185004236860e380969b3f1a3c6378a749b3b0aa41854d9b82da322a6cccb2f106d0aa615482ab0061352e6a583e486b30d640184d97869a0eea6cac3ab1649364e18a883e9b23125c5028c689a2b017468a4a6d89a2143453685769b1f140c6c6c40f0cd7126c33585749b17124c084846908a935e60848d7899930c9415282e519920bb409044d38756134a553caa70aa9362628285229b0f126c56544d3885a128453384748947140c2aa8c710d221a5c347831f064219c42c88c6f09ee13cc29285230946134c06685ec9a9f10b46a74d8581e6360e0d681808c2719343098c969b03184c3264d7f82be355a657c5550d3217a46574c8b861e322c1854d7d86b6137a6bdc46908a1348e691857899c7143467c8ce295572aac5934af399c633446b6466795e6199a3cdc3150f3535e60e181869aef03dc220483d862a20f26bac833062a22226b9c315109d35c62ae8c789adf1ab46b6c50d0ae935ae14b8d698d0e27ea6b3c315105935961af8a2a905f0c544174d63852a0c3a6b0c45b1741357e11189bc9aab35543334d5d893615d22e1c5c30d1d356e4278ce5862a228266ec827062a21fa1abc48919b90d561aa835699c7134428684f299b7338c6728cdb02e2060c0c281c30229356618a88249aaf0a94192830a99c700ac0168ce29aab177c2224d5386be32426a8c5490615353e25084749a9b046434d4d4b87820ffc1f34d498962196632c855293f312441b889f89a8f0bac16d4d45805600b411f80b50781350e0e18a609a830c444814d3f8afa34f60e4841f098528163258a04804700b401181149a7714344b24d39852e0ac269bc0f7118934ce0b581829987330c5904d2d8b2e343a695c50518e1349e29884409a470c5c0af830a9a4319c468cc67f0a45343e282857492df12644b7447b8856343c23d4d1788562c8c687cc9d087d34364c2849912e91d563aa815a9a1703dc3d94d058a062b2a681c50318e10db61b683e68843108406d4cff89ee140c67cc5d90d5615da67bc5050aed28d651a84da99e7273c27b4cef8bbe29625b1c31706792ce62f486768ba7031c2e9401584d200524b9c19512e5191605f864494a703345294ac580be2b12328c0bf0ca100fe01f8b62964b140c59248ad832e2ce238bc0c10e2d021601e80848c6b0304456462d819618d21f9c3f30c59337e2448cde999b12146664c8f87d6323a59bc495166d04ee0d0813a8b5706a42d54ce9850208320e0c05d0381188605d862085d3041c1744cdb99b6339404b4ce7809a07e2672c0210046338e11c80b507753386273800899bf05c42404cdd82e211fc2a4830e99b7029c0548239005e0eea66cc40f095d1d5e0408c690ead335e18b8a748da70c4418a86d28b27164c5454cd38392130a666c1711935332615282dc998b020403f84f6938f271c6344cc3939e155a65cc131006e268a65bc29f06151d56092875502b90ebe12183ae996b101c30c400984e20022658c35f09bd32b621484609953122c228462b806a18aa64dc43308fd325644d8311121d323e1a283c50759320e0ee8c9499032b5411f458781d6161a53ec03714f9295e2648a5b0a0a295a596c4c9165918fe273863e961f10ac21f4acb8b2e15d22f6cb0f0bda2b2a627cc57189e13c461a4c6b83321852344c6890bad2e0624a830c96e30e5c0374b63849e02225aec1cf04012d6628284e896ab074c30b41b9831a06e25a8c3110e4d07560eb81d50b1118561398614965b2cb42ac4b3789f62cda520c1cf14811b9e373870303d21dea138c019000e09c25a7c4c909b12d3607b8444934b0d0c4d245b59a5e0a321b1c5b506c52d260318b80968f04bc6034b4380ca018c5b68b7102562d8a335c66b0d592d06244817103012cfe59f8c968d7b0c4435e4b3f8c82195259dc4291516326c64b4a8b81ee2962520c2670c2d002600480f08ca708fc152830a8c7f09d407845d3882a194c31945ab84fe29021dcc34d0771005618082470b56058c0028015151516ae2e98cfd0bda16ac31f800701092ce623981689517) (ReplayFast.packedGroup 6 0x1a3c325868718de31a4277857483c3078c0f08ccd01ea006c2cb882e83c720ac0f0c0f50036078c0f088571aae057c4e5882e83c3006c0f180f503c2126c417824910fa10a46b74249862a155c41284291a4507860f1801b01ea29140f0846d0556126c5f886a3062e0b0c4f18c83185d078e57580f483c322f44e288c281eb006c4228ddd053e20ac0f0401b83c60a7c00d80f5107a224207ac0f50492132c00d81e3054a1e544014361899635ac68284710945092600d81e3053e374a07ac01b03c60a7c6c2401b83c6092400d80f50c3e0a9418a88330dc61b7c40284990aae1a3c34c8c6f0c8217a42ba8579096212bc18f832101960fc411685b71b5206ca07ac01b049235ca00dc01b0492078c14f88a10f2a0a7c44484930f5204240e18ce50301006e0f182a503c2092417c88010f2a0c5441986e30dbe209c402842b093235ac2ab84cd099e1a44347822b0c9631bc58784411b5a15e41b080f5003520060f181e104920a7c14a82f90dfa1be443f87951112369421585550d221a3c115864b0d0e28ac63784411b5a133426783610af2038400dc19500351e560f1861f8a9227fa15dc8010ffe34dc3ca42498576078c152829f0a9227fc12483151062132c24c8d051ace201a124c1e3053e15244ff849b0c3e0a9415d88231a0a124c4e5885904922c4a411c49b1931187e0f1854913fe0aec152829f052a126c30f8d050fed187e24d84cb0c3e334441d8495104520ee26589c7105b10ac6b448239396220442c8b1302be10ac0e181810a6603cc677461f99a2222a15dc1e10926132c0f182a5052a15244ff82bb101220dc24b842d0d0e187c321864d192e366412487a08577078c14a829f054a132c0f0854913fe0c54249885b111a125c21686870c3e190c3268c97165e1eb4124c15f02122a8a0f1c1e3057620f452a84cb03c6208c66682bb1aea143c1118d7f105a20ec250850d049215d26bfc315057535d62658803862a20b44018d67885a35aa52ac2bb03c6364a411c2bb03c620f452a81e10576078c4118557055a35d46b34a5594aa078215dc1e3057635fc415889085770aec0f18d7f112225246f0852712c135fe6bf8d9a9b5705c41854d9b83c636163f78cd1112535fe19482ba9aeb10ac56cc4a11a4529560b88489061e088c56c45e786d20c3215dc1e3057622522d9c5e708bd0aee0f181e102260aec24987691b3629520f1c5b30b2e078a6b7c5571a471a44347864b18de348c23b47a98aae11bc348868f0c9619045978d7f0f512c4e3d5842d1625271e4e3886c8b2f165c53a8317061633960af89ca961309a40668cbc8b67078c2d98b0919ca20c66ba8315093635bc4184ce5893633926b7c50d159533964448c998b2e29944454b0983c62bae0b88db506152b662ab86910ce226f41d48480909f2c2434741e395b211bc2d981e31aae057c24c8aeb109e178c6d5484f8d5a0c544278d6d10952bae24c88a1113a35bc59741e395b216cc64c815f15d612646e68317050e088c0f14c9989320c2c1878317044629d435481e3062a213c40484cb085a35f20f1c8a10996078a575c46f085a373a56cc1e10b663334463cdd7106d16ce41581e1118e16ca415c113105529560fa81ed128231b41b3830c928307b40fa8030918f0bc415c80f3118b155c6e58690907f05c431482bb01e6155c348822b1bbe11022d9cde103c2321c0f2862902be155c4a086908a4f2bac462432998ea09160f28c8683c307844228245053e3772122c1e112aa21144bd824512d6377424c898f118e18dc56f80f3057618a40af8dad0bc61ab45328990848b07844228de31bb907860f0883f0b6637420f0c5b3048a07843fc884f09960ca42a482a5101227fc41b842b1afa1aa46e388508653213c194883708561264293815f1b5a193c2f185d90d5a29b442545279aae0c2c4048317052e2b642bc432982e21224185831714a9078612285b303c20a542a483151142132c4ff888d0856187c3548dc71145078612285b303c2339418a888d09320ca40af8dad0bc61ab453288a286531264265830f0446078e29388a283c305c41878c8306160c5c6458629091207846d180f314a107860b8830f03c20c2c1948c991b0a078a2d9c5b3130e261441f8cd18a0628d22d9c5b310af0a7c5228d9b10ad231e24c8c6f0c9236f22d9c245053e231c2d9862902be36b4326863b15be2bae079882a918f09146f1829f118e20ac14f8a450f9203cc52c8637093610a4575482b85e20ae2122c82b1baa25346f182451289215e28782e71906215a122c49912b2132c4158de5048a0c5c4f1822312b6149e2818a650493334427a424582be126414f85790d4e192c4fe83ab124612544ad85031b920924122852705e237126f2c499053e256465b830f062e088c6e4850312b5378e14f8de182e218a46434ddf884e27fa6eec3151135376e2d784149bb303341c54dd7862a223251aca350cfe19843388ae5049236022f6c2650bd9375618a88829ba720fc6e8c3151129373e6e784cb1ae5373e18a8d99101235f43264c758aa631d457249c78756271a589c557192e190434749418cc2192c63b8ae50a5a2c4c4a04c7d823231f423b46678cce32c257ec315111d19f657e867c95df2bbc2214d679ace22126e6c42d09422a942bc4dcb845629626a7c3ab1a9d))) (q (ReplayFast.packedGroup 6 0x3c405780ad0f1e126c3c0851d0a0a315a0adc2f702b503c6078876085df01a403382c198420a7622d8c28836f151c29c82e081e303c438387690aaa1a44330875f14b607940fe81b70ddd07f614e8c86836f06dc188871a836f019c03283251a8d03c607881190d8a0bdc0db806700c608820dbc76903ca1554348866114b61d7a078c0f10b2a1da42a986910d2e1a3c33085910c8206dc2348743085232b422f83f903fa1d943b0875f09ca139c52d84d90a4600e441e41fd8ed201940318b6705de0bd410d83990e0e1bbc5b28b690ebe135c6b541b78ed216540db876106f2139c0fe82c118e107f63b0837906ee165427384e5036e07f4078846d0d8a1da42a986990b961a5c2c886910cc21a1c2138431085a1d4c24285c90d36198c06285290ec9198e35880590cc51a6e358805908c2198e3318583007613743af4663807215fc38545c9826a03cc274c3990619118606380cb026d06de0db876086f31da407885530d1e190434b85d100d20194230839f0a5a2f6c5f587650a4213a20dbc7070ed21654175806900ce01945ef82db09ce2012078c06900ca2fb441f82f7107e0bc403180650b2a20fc2e486ef16d62f4406186b100b20bac3838663031e09cc0db85d70baa0a2c1ed860b00e20de40784663852e1a6c3b445c980ca018c5b586c50d620cc417882eb17ce1bbc3838bdd058209cc06285c9177e00dc038828b17e20fe456245c9835a03cc0bd8133174a17243318b1a907f01945f0483d86be174a2cac06500ce2f542ca82f10ddd16563b4859505d61c1a2c1c58300e1165614b8595058d20ee6c081e504460972329ca270d2117b606685ec8adf09f456a8652897f09ac52944a3812a12fa238c48908e102f62be8cd2807f02fc01f4085817a02121f0c489094504ee072813a844f017467840a3844e028a1efc3e10ade0f7a32dc4e70cb618fa41bc06f01e3001c078483585460ae2419cbc916f204b45f04831893215e228dc0a70152146a417c45b188d20b60678096802b02fc00a482b839226a2414c42b088505ce219843702e5209e1618be4904b067c0b94823830e060c0738a929043014c08a481d8942126c4b1480f806205b46ce4105820a015a403cc331872091c5dc424b900e30c45d8824b1825201e4038243049e2eba403cbab048e3042251c16f0945201618b8c7090070694090471780821c5a14fc29f057120060d280eb023d1ff60d381728f530d340184795862a0c4440746e3862223fa36fc2e105ba06a409046d58876122425e847f077605bc63f462597c22de461c8c270c4a3012333c49b120d193607089728c7b10cc25e463b85c203bc2a54637820200c2314c2a1054600c230fcc2916f630ec5f18625180d133624d84cc8bbf124c6368031020611422cbc09515cd14ce2a482dc899b128449f44c7893612843e244bf892a131225ec48908ad02360468182894710ec23f43d987b21e0a0d5c1ab0036119400d847d891e15f451f42bb8a9227e40b882ba883f123c1b5841f08aa11f42b383e702f612fa23ec48f097911ee2508a648653088c194447182e211f21b0c24f0c550ca61d484f8857715246af847c84930f142e941e3899613ca0d5c1ab03c60aec2a9869119ba0924515835f103a0c5443a42bb803615f4247855d142234fc27e4245894236a20d5c55d0036123c2be81ab0a6a15c4152829f052a152426581c903c60be427e824506c20aec41684a2857715f40e484710856132c6b441ab8652131c265801b0afa07240f1848f05f2149c1b084cd094611ec21585331ad61ff40d582ba8a6715f469e87e8899b0be4263852706c2006c2be81c908e211ec18a8cd11a7e21da238c31508e2222a1b0c4cd104220a436a87eb06c21ffa293c01b09df15f40e484cf864a2cd2266c31519a22202263c171150d0ca619481e2894720d4238cb631a05110608c8be087b329ac6c041e383c614d400d848f0aba092427e89ba848b05c41ec847c83d3198468c41e38036123c12481c9094611c40f4893b12ea10a41af84a1087e18dc324847702be355c26388db148a078c3f041e9803615f40e4848f09960914263815f088211ec1af883703d22232220c92710f210b425084770882193445c863b064a2a2c19d82ed0f81091600d81c9091e291442b84cd06be10a421f863d0b8e091465844cd924e1f0445c84a103c5131e00d857d0392123c64581831b420084519833f13d6131a238c01b049215f40e4848f02e211c2251c24912b2248c26584a302be05c44a2842d09420eac211864d0c9e17644de82230a1e230463e8d7d0f86291444144a3803615f40e4848f08e318a46458da303060084519833f098e053c6438da083d310a40f48666888335f414b864d0a6611dc2ef815f1b6e1102155c5b30ae9092669f801a83c710a408c8c7d08be057c321818104562c1a0f0c4a1085a2a942ba41ab883e06aa07ac49308a1006e00d80f51072078c00d80f510722bf4415801b01ea20e40f081e3853e2bf20f0c01b01ea20e457e801b01ea251c0f0895d0a4e25ea0f0c01b01ea25ec4a3883904922bf207ac01b01ea21040f081e3053e20aa0f1c01b01ea263c4a8884103c6006c07a898f12a221040f08249853e20fa0f1c967138a078618a889681eb078414f82950a9203d400d89ff105e126c2ab842d0d22) (q (ReplayFast.packedGroup 6 0x26960cf8b8885930b245c9497380fe2d524a2c93f1179006600c863e927f0334461c2750d6123061fe8ba0917b2d7c10cc2191725216e5c38859832e2e8242bcd1b16bd213e4008b928bf312fc29080cd07da17e42dc841909362e822cecb9104d603343588b8d0b3a20fe1078b928b3b2e441358521019a2e2c01c859c907b08545c9480190022e2420580eb170e06541988b949003062c5c382f7100120ee10f8b92905b0c4c3db44ed8aa6170c26484ec813f030c04f480584d209b2401c05506e516be0c98cfd0b6e33b40b244178b5e105a3c2c40f096d1da62328ca88ecb033430d476189f631e21f1c3e707c60d6c1d48a38857715742a681710576060c336830a8c7715342a788a30c76256a3afc0c7018a2bea393c1711aad1c3e04a87c08e17031c6804709878e174a383c11f0df700ac10644c185ee070c0ae41c5838a130231dc0f70fc50d4e52f878285c315341a942dd85ba0b840d4863b02411b6651589fa861f08cc18746cd806a09b211ac1930316065c5e94027805e009c01082348ca3194468945b38b6615e2230c49308c1011e023882c8d9710b457046c38a0613d235ec61b1b011ade249830c8d6715b40c045338a7614ca358c3fb19c11abe05d80708d13063c06585ba8d07124422a465b87f6073c1a1865a8cc72de40978be081c7038c0b2465595aa08da0ddc6890375194e0c686828ca334bc14446438fee0c4440b461b83a2090c1c5461789e219422e4c07f04ca090c65e45c781d6200a2dac04902290d3e202834f0695004e30d837b0026006430b458f87fa0fc4257458980ba017c16345758a1212742ba452981ca048a288c0c50b6a01c207fc629006203fc15c44ff821a11a422944e592020c6446444e38a062aac0f183c50a45135e24883e6896b06741f789ac88c331b4227445987de0674584437f865a0cda1bcc503044d0dde67b878514b50bbe17681c3066d0b9e1738ca685cb03341f78cbc844f132c2e385d91076136a103cd2109e5075e02a87a88383194c2ab41578cc208ac27082af088505262c78578823b08c400d40ab890a326a02cc0f10156155c3478c6f00b2126c37b8d6d0df50166055805901e204740a481d702ae04a40a78153093607020abc05901560ddc08e814903ae03c42ab868f18de126c68781570e1d075e175870882af155c34c85e90d1e1904637806900ce019424d8a7515960c5c27f82770a220b9414a815709ce1ac45f7845d073e06642188c5d018e198c357822683831724033806500c6126c56581d717ae30045ba81c1178d075e034806509ce1ac46058bef1796070606181c1006e19ea0a4c0ab023a0a5c17b814882af01a40338065185a2f5c27184590b11052605580f10936155c3478c6f00d2019403181490d96343c36641498aae1a3c6378a75063e126c56586990bd2172c3008119058e2db45f7859507f6002423081b10969047607885570d1e31bc08e80f10aae1a3c637806900ce019424d8a75189230a418b859505b61c2208ec067093614a453a40ab8e060474055812900b203c424d84d70732075a055c0ab023a0ddc078849b0e22081c033806502ae0cc40a482e4840f01945a18207178604bc5e04207825a04c45e940ab81e2126c02c8025003a04740948115089a0ddc078870303ae1c445a880ab00ce009466441d78e0601a40338065052e04645eb8bef17d20d0c0ea83190e4e33343ac842d048a0aac32183fb0cb6075c34341d58b1e29d20abc06502ae2c1438841578e06019c03281d4823b01641bb80f100ce01943678157029e0de4381811d0e2207561708149854a2d4208ec14f01e6052408e8a5103aa0b0c17741578d9e0bdc0ab41d5885201a4033806500c6117c1558b6d17ae2fbc32183fb09ce030c11589a51921055e367805901e201940318155035a126c08e814988d21d4208ec4b10cae08ac2728a5880b30524078806900ce019402c85570d1e31bc24d8a751692317c6178bf1179a1c1c13984590b2a037c0cc812d023a07541034059829203c4034806700ca018c02c849b1692317c6178bf1179a1acc01b8459025a037c3678157035a1adc3a8877f0eb212c432b86550c9631bc0ea8c69165e29d41a486d906fd1ade22c849b0962195c32a822b18de07546488a7506861b644d0461593fe14e60b88d50829303cc078806700ca009400e8539022a04a424d8b49185e2fc46298149181a030c0c6861509361a8c52887508a5314a461445398d6e0de429c806518a604243678bf102320bac388453981e2019c617806517e201a462f84590a722d2408486bd025e030c0c686c30d4609cc3af46bd9a9203c235bc433090a11fc1bc8b490d7a01945f8870b02ea1adc0978c0c8d7b2d24219848508fe1c2c0328bf113fe05d4606812f0d791d7e2ab86990bd21a3c32086910c9610b44e58c69095e117c03e83eb1a291d4e06f843108bd1d0e5f18b4716f51c6e1fd81cf0cb51c2e24989ec8e0f019c0328c2f05862fc21bbc55106f20ddc03380651a8e0c5c35146ef831a1b166558d1a8d6301a40318b7f09ce2e0a34dc493021235ea331c12f0961172627f8aca8b2b139c56545398d460b0c42785568a5301941618be289cb019403180f30386055226bc0f109361d44012801d0d9e045423680f717990de624d80f086ef0ddc175855086ef) (ReplayFast.packedGroup 6 0x16c007800903ba182c698859907b6346c10081290586080e0908b8483bb20ec5af8b91107a2e341338213001e00240cc8b8503ba080467a85991a3604a409041dd83322e1415f884e834f19745ce41a384820a320cfc3ed0d1901ce5cc8b8d00e62e2c0cf85f9174501ce133806103ba0fa40078009128a2e8c2038b9b174202040a186470c1633542cc89c5057e01cc45e41438322066c5c481431709067e133840717362e8404081dd07d202d4004883b16be00e42ce826d03222e220b4c0b900e1050e007800902860482007cba1001e2e1441f838d173d01ce039807082cb26c4039c007040100960cd8ba080330b0c100400f8032003c5d1827d171e2e441418b95172603ac5c383010426086c30d8b8a801f2e440078b8d01d62e1c00c827f172a09e45c783010426186c0cf400f842600940758b8700fa2e841fe800f16be01cc10984e714820862007c02500be03ac5c3807d001e191c66a800902ca2e64273863f040a001c15f8cfb025204920b2c02501d62e1c03e800f14a609b2012c0eb10b500660b48165174600940048019016e069c5c6800f017220ec3588b5e82d32e6400c802d0695059628c8019834e2e340b28019171e0fa402f80eb170e01f40078169173210142048ba117362e8c0cb847309e216ec101822e82d3069c5c6816500322e3c1f4805f01d62e1c03e800f01ba05a45d1840717422e6c0cb822d19fa0bfc456416987d203ac5c3800f09ce21644b94165907619445af401982ca2e5400c8b930596200200cc3e9034e2e3402f80eb170e01f4007822d0c8e34c467e8cd51a52068c5d18169080a2e64273801907d20dea0b4c0eb170e01f400783e9034e2e3402f822d19fa03740158168845f0fa41d88349068a29445cc41ff87022e7a0d1c0dd0056101c0b4cba103462e6a0b2c0eb170e03b406e802b062e05940b48cfd045e101c0ff8ba0845f03ac5c3802d01da03bc0b48cfd062e03740158ba1045e07fe5cd88ad060207fa117c3c10776121c23f416982ca05a40758b87032a069c5c6805f00fa003c1168ba107de0fe44f58b9882d3009400480b903ba02dc2018b9c82cb03ac5c38195062e03b406e8025005600245d181690172077405b8b9d08020ffc5cc8ba1173611cc0b2862307e607fe0ff8b8e82cb07745ce8ba107fe2e6c2398cfd02c905a65d180eb170e01f40078195034e2e3402f88c10b76080c5d0816909ce2e641a7838917360e0c5ce8473191e2e5a0b4c0eb170e065418b81a7171a017c076800f005607fc5c781d3060205a411784f1173625cc016802500120fa41f883bb08362e720b4c07d001e03742f5867919fa33040b483fb07ee11bc5cc8c89173507fe185823e834f26a437d41a3915a0be411f419f84222e2a007c00f14be2e8a007ca7f08122e645d0819f00562014131820d13b6276407580ef05b20b4c5ca856f001d067e22d8b8483130cc45c4406d832227b2002c12f031a0014036400f84de2e3a004c65d173a1c1c0078b5f001201ce5088b98801f067c5c4865d173a07740398b8d031201f4001800f170e06940d38b85172a04bc33d89a08313067c5c4865d173a07740ff8073171a06245478ba104e62e540d481a709062e145c38a791a3616bc2cf419f8cba2e740ee81ff00e62e340c4883b033e068c5af8b8719662e520eec0c703b907fe0048b9903fe28445af41ff859a01cc5c6827303fe2e5424185c104710b365cf8009173206241c08b97007609b404082cc801301cc5c68d61170a06a45ca82730cba2e740d08b89019620ec5af83ed0012139c69a8ba2900b20145c6483f88b62e6232ec39f173d17066638d1a8907068c0d48b89025e2e121d7cba107f20b8e4f18b98859b0d3c5cd4073831201cc5c4883b033e068c5af8b9f170e2e845ca807d1726083c5c88b8b018a09a401c8a8b059901ce0398a86859b2e741c38b9907f209b2039c073025e2e145c982cd041e2e2c01c8b9103522e54061865d075e120a039cb9100e6084e06281dd90762d7a039cb9304260b8c5ca826916be01cc2d085f703ba083c5c582890486120e2d88b8e85c707740d48b8505c62e8c5198ce880e701cc5c841dd907e2e2c5c88a2716be00e415f80c500de16642e0823917260b345c2848303ba26945c34239834606a40d38b8904722e12545c3ef04d929561c38b9c85c729540d18b8905c604bc543ca2716bd29565138b5f14aa01f45c3819f171204bc0ee4a5596be2e5413b81891726083c5c88b8b1742031401c83fd04d919460628b9085c7289c5d083fd034e2e1c0c48b5f0186297c52a423985c62e1a0eec0b117222d7c5ca8269018620fc5c586510482090c5c781dd0471295622d8a551731297e1358b9094ab01f46838a53807629465cf8381172d28e6063826c946700bc5198d61173128ce204834a945706a40934a2784262e4a508c38f173d271622d89c493db0fbc55849eb973a278e1c38b9e843308645c54147828e2e7a0a1c1431725051e0a38b92900b099c5c8470787de2e822cec0611722033401c80710b3233d42ce8b8d04ce073c49f820117460afc2038ba117362b1c0cd8197170a29c45c3459d9722033401c83e90b3a2e8c2038ba11736020422d8b85173e051438385c705a62e1c5ca81951009271e01c89ac938b049c5c249ad818e01c24d4c2cd1725))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc2fc87110a3a17ac67b45f980ce01942fc45e780ce019403182f1044207943c7877b0f02179c38885f99a8e0c5c1bb45e78f021e3c031806705e208840f280af015a01942f3851d0bd714144138a568bcf0bc40338063044207941bb458d8afa16322f2c11313e2152435b45bb80ca018c0e185ba890b121451245c199ea16644d84307815e02b428e8505060e2b2a2dfc501154d08be04a822e8b77041c0aa45af832206d22cec46500b110ee08986b70a920ae2202c5010a450c1e034806518c2116c5f9408d838e023213dc0531b7104362a583070ca903fe08682f301fe018c032815881ff29242a482f30b3a03fa085c27b080903fe08580ff06ce10ea2cec2a11491165e280856f88f2148a2a1c3c70c4114d624d84a1110914be2b2833e8917119424584548a3331b418644ff98b6116c62c44f392f626444c78b2512d510ee63684fe887310ec21c8030846b045c0c6823503362fd2278c3f10a421062273c5550d2219c4553824309e91366280855308ea1a2c55386970c3616440668522897f101c1dd44a580fa19ba241c0bb0d6111e61e284f288eb154c4e78da6879b0d7c1e64473908a21441bb884a88bf00dc061813100dd117603f82651a61067e62a8c1518a2311c0cf8c2688a70d7c6aa823e883f103c295440983d607cc018425b952e096a202c53d0a6a150c2a48c8087f703b4515437b863229d21a5c3111119004606c8010803309cc00c41a38056068a0cac465083d00560ca8014821711a40854073834201ca0fdc4910bcd073e01a86ae834b069465f41a3803e1b520cfc1cf0c7e0f6c2f985e50c3a139c13a83fb03ca07ec0cf8c4506962ee41bd8349189a0f5c0d1434b839e18fc13a834b1871068e61c8221019a14840d1804688070d7c36c43c1803613ec6b843af8926328a0e0c89f11420f04448849b1596154c34c85e90a12142c1d786f90dfa324c25884130382063c30584030baa04a40d943af87822244444840510ea154c6578691081a192c63483a907820eba202c3c11122227c2078404826704640994405878222446578888875f036c1d741d582320752095c4290aae3524348868f0d3208ac32085e914b2324422f8753095e010c0c6812b01f2032c2df84a483ab0c6414d81d48807100c450889f0aae1a642f483c1112212bc206840f10ea0dac59b83ae88070f0423641c1878222442ab86990bd212bc1e088910aae1a3c3208acb0a1614142848d9f0df21bf42078875148621fc21481c11a921174344861d033d042e085836f08a5100614d8c9e87eb13ec17043c18afa22841fa85550d22225c69f83c110e90fde4118260878335941e043f5891e28fa1f9c4fb16510f06232887e8023100c00843af8fea0c4c00d886686eb0dd44cb850d13310dd6281850513290d666048be5025e2df21a5c24f017e32120c7c191031e1a8a0f4c50303d22c9a1a2c67d0a450c06248844e85ff2ffc5ea812f16e509fe13f820c85c70c4440c405d80ba016c09b42df91460c4448d42d9822211341ac42d3856a2a4a166c57d16510b2e2818d8085930fd454e404d80a201340c2428d8c322b8c1434283805e08f213ec40f0a4509e633085fd0a5e136a137cd3b12cd08660878218847f0d7c26c42398ad20f9a099c5590266172c34c422f89f6098210cc1f71445084e2b38338840b126c4af42018a76152416f41ff8afa28320eec3ab14ce11e20ecc6631809074e1b58682834f10b456c418989422c3c23a816986b60ea4251416586320a6c6a64147862621820a1c4fb0035036e27d8596804b0fbc0ce860a80230a0c560400f819623da004cb91001209a45ca8265171e099c5c682c90b6100260128009001e1c1c550400f801220ec01283af01b50026007883b16be00245c28011172604bc0c44011801e00245c2883b16be00442cf81430b6e2e2404fc18d013d050e1988b928023009405c883b10ad003e5c88025017220ec5af805b00122e145ca8199001e34c41ed860b0b3200445c682c302c90046008883b16be050c01c8b8b03b20094053820c828700245c28b95033220ec5af805b004a02e4007860b0b32050a007c009170a2e540cc8025017220ec5af814717122a8441e8b8d05862e7c0078399172d051e41d8b5f000600245c2812f13450046008883d1719050e41d8b5f02d20092008c2bf00122e145ca8199004a02e441d8b5f172207740018011122e26c2007c03b040609b42cc801119ea0802004c00f0012051c0904025804a050c5d0402583a62e740d38025173201a45c8883d171a099c41d8b5f042600241028b8f03fe2e5c01d820304da168404085f71736101405b827d097e2e8a102c1a7172220f45c6826710762d7c109805b00fe34c441d8b5f03a62e741458203172e07fe01281ff1731080e01d89ac83a7009417141a7973e00945cc8ba107de2952039c145024100960d38375172220f45c6826710762d7c1098009127e01cc1f68ba303a62e3c13e80b700ca2e1401281dd010232d45cd41dd80b6182c698826d0b320f6c0038d1b023208020e9c83d171a20ec5af8b91127e2e8c1ba807303ba2e5414181d3004a23545c241d3907a2e340e9807f07da20ec5af8b9104ce084c02d800f0012182c698859907b6346c10081290232080a0eec83d171a074c03f83ed10762d7c5c882670426) (q (ReplayFast.packedGroup 6 0x762023c339057a157c1aa40158a9e0bc405881ed056607c40348123056e15440808441002a02d43fe85eb15c6002c27e817d067e07642b48047030500562a88113024601a415980f30a9e0cdc050817502f60d4411e801509fe2f9a00ac015103a201c0f74015986e30f45fe8015177911061aa821d0b4d0af624a8213066e05ec1f242b7822611b2125c24b14b617e42bc411f823e24ea150c81f062623aa14dc81d18a50a0614d83368497254c56f8968841b24f44c88997088a256a0fbc17508fd02c632a82f108da02c410b83a307222d140cf411f92b22654222898e81630bc415b81fd0542152415e80f3044209fc2d8820d066e084c114825d0caa02c4140811f02ea05ec236824b08fe07bc1ba89c118cd07be462844082fb05f4336410f821e07bc0fb86508a2f0c4c487411f87a620d408f418d8316063428a8a3d0a2d170e34d87a08633006c2e14011867e004419c429b82ea32da0b2c90d0fae0594468414986320a6c0a4469b8f3a340c3cf468d8b8e0b6a344c4a10f9101666138bb9188e016462a433b947209b405d8bb682b7056c19d4683818a099c14485f305160f6c41b45c38f6e0c4c3d04009806e00d400443458a060d12229c3df09f902d605a8992888b132422943e18b8615520ebc22f163e2cdc06d81db00aa0d340eb844507c2351233ec3110381055e45388ab0806229207fc0ff02ad14ae207827d0f0a3364295858f04d60644500432989962aac1948ae48cf70c6468145e58bca2c5a21fcb37087e036a2f2c3a502c111662818dbf1a06299422c85228b07242c20188e689e3140413e44498b620882194c1e506b60ca213ac49504e90c0e06684f081d3112407441a38912286a016c02d0345042e181810a87f70b441fd41fb886a07ea16cc44705b10aee24882ba877f016c2c141bb818606ea007c191001d0ca61df8329094511063ff84410f31048e29488350245014e029837288af15541bc8696876f0edc22b41278bca049c4f8467991020c44479466f86260c5443444c38a06361a180c3010985198e232847c85eb0bcc34d41558a063572083ca4505ea041c03c81c3066e0fec0aa465d8f0e274c3bc415b8eaa06a40ad451184ce14422eec49b0bb9196657e8838840b1284102465585e210ee089843b0572049e1b783670835042608484690d3610dc09346298c520c4c18887e4821f0adc15e810f08351946034841b0571137631184dc82c7058c1e8463f8c36187231bc6190fed18a642983150ff5188e18883151021149e3fb83130a4e21a2166c48f059918763f983130036219230dc3150622006c40945fd8bfa1fdc00d8619862621a22fec3150622006c40b45f992de25fa158c5570d2208ac2fe8d27056103a607488208bd7131c62945e7884e1a6a2efc36708391776250895c8b8b04ec16d45bb811e02da2cec069030d165e24d82eb1b3e0c5c6a48539835a0cda095c49b02551476175858c817b0cb418080bc898301e4084846909811466081801c89bb218c18987f086d30da40fe44b58a4609a406684b4844b0bdc11244d9812a12540c14149823212840a444af8afa2a0a112c57d160106f61128d8082bb05740de83c7078a2eca0decc4107962ed20aecbb718960f2462140af815e06120acc1b11979049e0ae8159037a049a233c11305cd071624984670389007600e85188873007421c4409803a1022008c01d00210b6600e82d88907007468441d7803a075a15dc01d0575118600e8460888b0074407443f803a1ea220ec01d0bbd106e00e862887e7007420d4369803a2502154c01d05510c1e00e89b2816f007405b4301803a1072018c01d00610bce00e8c6c84eb0fcc0d540ff8a5a08fa07ac53908e103c600e835713fe08cc21c40af904a061a056c369060101a600e810f0c6d019e072812080cb0e7c05e405984ea120a014c57d03960cea00ec01d073e00a423e80588053018c00e85e701e2103432c849b095d007600e802900c70bc42c6401d80520074034806700c603c405683a706b60bc411081e5015e0dac07f806500c6154c34886990cc217a427087770d921cc43318784815f0bc405780f515661d1a07ac06500c6154c3488661045610fc222852d01e6137441986c8815b0e6401480ad015f0bcc2dd40ad88da00a4178843a8053007401480ad015e0bdc2ce80bd08d902be0348063074e0d6c3798b2d0ded02b6033806304420794379868b0ded00a600e802900c601a41d3835b0aae1a4433080ad164e2d3c3be40ad8eee0c1c3b64029803a155c348859d0d2e16443388661073200a43a3874f0e920c5452d84c90dae2cb40f2822f0e56165c3a640298aae1a4434b8591005202b459b80af062a1b6a057c3150dca1b7418884d90dc102b639c87330e620c4426c8734805319c41158d650eee1db4014821b0b1a0162014c06700c6088417b86c901ee35dc222852d0b2e1dca00ec06900c6179c38180ad05ee1b3c3bd80f50f1e07943738781099200741d3859d0ea203dc2298b370e7900763bd87810bce1c0c1ad8b4f0cbe171400e836b16a21cf405780290f160eec5908adb07561d6200ec029003a08bc1b940f58bce02b4175871105ee1e0438182970d9e296c2ee8669084e17fc69c80f301ee1d442ce80f4815b02bc056806700ca018c11081e50f1e1dec3c08a5b0cbe) (ReplayFast.packedGroup 6 0x34fc000400d85ee336a000c2830aaa1a4409980ff0d3217a434786410c0231bc34b85910c1a198412080130aea00040068045116a0a5c26087bd1b0e046424d8c97058e118c296842f0e36136a022c3110131003614182410aaa1a4430686970b221a642f4813300261a3c637857500021ba43758280800333643c2841f13ae36c413e8499093e03241358289197a17c4000800d197619141d883ce802703fc21e801310ee22dc39d87371272132c5558c751ad601140f3834708621842009c2830aaa1a4409980ff0d3217a434b8671020213040ac81350aaa1a3c320860111b21f7c14b8d9f0232126c190831f058e118c6498d490b2a032c00941598aaa1a642f486910d2e04cc1418671038204d65558d9f062e07ba099c06501fe15543478c6f0d2e16441418241039604cc09a872f0e5a07c209ac06501fe072c099813502b2155434788cb0c8213043e78245199a258209ac1591a8104ce2aa86990b9624ac4668983099604cc6b585e70fa104ce466876709962aac63a8d6b008a0d740f382af023204cc218813501860efa0e5c0650aaa1a3c63786970b220a0c12088930dda1bc414041598aaa1a5c2c886910ce2138a07fc0ff039615543478c6f050601940ac82f703860cdc18b8a7503d9056617c85550d1e31bc12081ed03ea056404c8cd70c2a247c2aa86910456089a04cc5550d1e31bc34b85910d2219c46df8c7513a60b2c0f3845901320e2a113c7bd1ac624920acc5550d1e31bc2ba86990bd21a5c2c886910c1a35946d8874b02b107d62aa868f18de335c2aa8691045607d449087bf01ee0df20fac5550d3217a43478c6f0d2219c434b8d65117e255c2658aab1ad6109c0f7883113fe250a0f7cc7503ca132c0f78567067a06b425884b70ae611e20f7c4cb044e09742b9822319260f1427c41ed8aaa1a3c3008691048207d414b858903da15543478c6f0d2e16440f784030e5e07c622c892883df1d1422c894883db24ac6b2894a81ff072c141806501fe0bdc0e1833f0ace155434b831103de0de40f641578d3217a434b85910d2218344eb852a81ff090407f85550d3217a4347860118de1a5c2c886910c1a040418881ef02ae0a5c2c481590e2a11640f641598806107c4eb827d19b21e140ac81f081ff03fc1bf41cb850609040e5837682b309ac24f815885070e9c032801b05d2051c14183150622203440582f1102d0a0e0a382830c520d443f387ed0932298a1a8c3130cde0bc442f42e98aaa1a642f486970b22051c174831506221b4c080880b102e1b4420f8cd904fa1e14064849f0a1632f2174c5550d1e31bc314828305d21a5c2c886910c1a19bc20f825106a218f21d3c06500360a14221844506220e9a09fc13f0b0e0602224c2f700f2112412e44458aaa1a443308ae509961a5c2c88671102e1f9c2818dbf0d86079c6ec8522888715543488661062a07042658ae50c6e110628184e68877126c66c443586be110a20dc6910d2e19c42c8856e85f733440e041cb85f607020adc1cb05ee15f403c846b02b50bee265855518ee140c6df86910d2e31c433885910d86148c17d81d11bb1051e3ca8146815b10d405642d982060b621f3c0150a4d0436534810c80db032c036425b8422096a0c3c183030e039c3fe437786ee21da1dbc68b12f90e9e3f484030fd50dfe18888e281ff155434880ff062223b207fc66101fd0df652c892086ef100c44043698a0615ba1a8c3a9079d0bc62078cae85d30dec3f340ff86be03fa15ec35f09c10416048810483ef10cc0fb84848573124c6bc4285850a070208fc2a5064a143c641811e8547006c2ac86970b220a8c2fe42b7864a347a159c1bf06fd03f607e818085470a8c18883150f2a186c40a84f110150a8e0e08147050613c430e4285862a0a1214fc31110190a16188881485071fa4189885c828f051c3f7428188b20702032c06508f909fe1f983e684971f241d587c0847b24cc4b583ab131d08361ef83b3016d07d646488bb080622c20f8c6c10a561ee20f7c8e9121a100c47941ed8b0623c20bec439076a12f209cc48507321dfa091c36f0909047e346830a820f0e7422741018b1e127456540b586d6135a058c7650a4901a63f187dd06ee1f6202cc8af0626202200ac01505d20162031c37518ad01660838014808f066c5fd401580c60bc400a80b103e20b9c14f812300b20c5c21d846d043a20cc2e1804710590166178801505720a8c05881f103ea106c2a4829f03da10ec19b8229037e071c11e8b4500b20844142405988da02dc0348097076e02ba00ac01505e20164192828080b302c407980150202044c23680b5065a07c4195831703ca0da40348059016207c41788015022611b4196832b02020da403484fd0242178418b80f303ca153c023811f091219b40be406986ca0fcc034834f06fa16ec1ef40478aa61a3c6378a75008d047e2a9868f18de1a44115866104961a8c6958204816b0bc410885c5066d01a610e83a680b308341ba8473023e28d428b40478fa61f4469587cc802b02c40f8801b016207b403482b303ea153c00a855b087215441aa84bc802b0bc409180b103e207b403482b301e6153c15b8551002a0d94141804704fe02d42f58ae300160d441aa817d035a05ec02c8139187a318c5de8c670c2e30da09cc81d0aa604e434c417d843a))) (q (ReplayFast.packedGroup 6 0x27460c4067984e03645ff80d3175a306c0428bc5070e019a042c59b16660944042406798420294614845b17aa0504033418d81ae2dcc06c8bff014a05f609482ff0262019c5e24169832230a20aec4cb012a0f8c206816882b3005443e413b831a147a059c99702b2057405984af130204ec48a8231163e24dc184817112e236544ca40b382b2265c09d891502ba2d140be80a5016605ac0df84af1302136449b8425081e06620bec159132a12bc0cf8549132e26040c983a902f9067e0ac813b122a0574143830b1b5608cc0b6897101fe24dc1d5819f0afa064a07fc4fb07e603fc21f419f82b204ec48a8dab12e20eac0c981c90601066609d891502b205ac2578981061615241ba89ff18ca12644b8419382b2265c09d891513022c9430a897082b305644c5417d827624540ae847112e2365449b817387e6036a0acc99702b2235c18b8015113a0a5c0ae899506ea132c3c18cf90d4e088c338868703c6109c0b98b1f126d05ce1d4813b122a0eac238897081631e0c355859119f20d4c058834482770c4409d415d90960c5409d415982760564188891482b30bac19280151aae1574015802902e2018a09dc015113904e62268820826f030c362413391ba00044684121885a12844b641179a5a14142918c7103962a9a004c00900dd041e18887b68203099c5ae40ef8ace08e205ec81d011e177204ec1db002a07e2034c2f7067d011e1f583c50c7100ae002802b065602f2015c2eb03fe00161758005008e11b401585b501ca2f846298391105d00ae175804708da2f2458a800500d600ac02b806905d611b4196809d00ee0cac05b821d07460e440cf8407097902761068c5280d32c5402b8229066e0b6c0d681170b8e11fc14d8c530aa6131c34c85cb026d011e1758005092600ac2a68057008b0e94083402b842e001617582bf01de0cac1968325000a0884022846d18722de40238067152618945f0802b0271011e1758b7918720c94195810117920b5c01b8133136234bc0fa404585d6001411081e501de0c94196832b062e153402b813b01e6019c0db8493008e1a8409080ab008a05e40348159054501a611081e5062e01a40ec8399071a0e7c04e82d902ba07ac150409d813a0dd41ac4121857e048430f85550a6a1a4413c85dc808f019c0ba81c702f602ac05b83e9008e05cc40e82050d1617720b9cb7b185230ec5dd8267018a01ec366413b892607da02bc53b02f900160778325065a0cac17582bf041216ac02b846d18722de45f08101027200146024139818a05d40bd81c717f22ee405b807d032600d41f4826d04d6099462a83411865040661c8be10402066c629405781de0c9416a82cf04120bac2a680570d420404088810300620d5454b821104ba2d140f8849b028d048640e874300d1040607782eb00ae0c94249818102e607da02bc0ef05aa0b3c1048325065a0cac1998057020205ec12d4063968a207403141018a9a05ec1708111038e040c08080b718fe0e7c226835508a5015e07783330a9a0b541678209064a0b84249812100ae0bcc00e854b06ce1352090c493041204e40fb843705e602bc04984fc81df0bac19b822901de14cc16d82210b8e04ec0f28d5708fe07dc2368c531792207426382050a6a03dc188868b11dd03be1758337041603bc090846d187e30e45bc8be1018a09a40cc8201038e05d45fc82b3016e05ec03e83e90d9a2ee2100cbe116f20afc4198bc914fa037c56b412182420bac19b8213045203bc100821103ee05ec130412185d60acc1758337045203bc100820903ee05ec1058213020605d40888d5700620d9c13f82a3026903be1758229066e171c09d81a1024203bc23f820708da314c5e4820d898e14d407b84cc840f0bac114833703420484077813b03ef13a4228401f8056007c0fc41f5984e30e41338b790442031414482411572339c40341f196f630ec0628c4f187630d43408c1683df08f42794005800a2bda0f6c499194a2b7a0f4cad1165d05ce639817283cf2cdc06d835b0752345a03ac36b166e128c206807482d307a40b4820682b3097c13081db056d01161b5843302b2082416d832b065a0fcc23f81f702f2011410641cb86360c7417241238222048a0bec5450a920b720acc485086627e4081817d006102b6056841d06e2044422a4135826a1fe4189886a826b0c54171407587523642013c233004d015e04881f300ea0dbc0888056826700ac15382090dbd04062ef84608133025424a8a610132060a07fc49501260db207ec1eb03e6146420440e798f6073a047c0150001004e0b680fc8003000400981950002004c1b580e7038e06fc0d68001092a004c04785590d3217a4348867109462cdc1d48483163e08bc111811d03ca26f40e081f7076e0c4451788fa81cf0004009836b0002023c2ac869109460ea453080f30ce22c7c117822303ca26f413c81c0808b01dc022404781ce011c5e740e78326065c5f1409981ce2082009c0010026023c04c8495038606fc27d809504c22c7c0f281f303d61564348866115ca070413c80f3030a03fc0b6811d07e610fa07fc66115ca070413c83111a1623c204cc001011e025424a8183013200040478095092a13ec130833705ee208a04cc9b7163d023e009801b011e17f422184450cf618a2047c01b0509011604784208027) (q (ReplayFast.packedGroup 6 0x1260718c20808b012402b8097078601141ea8bad0152307c02080d300ce2dca069c849017622a204bc049008a0ffc0018424808b02a460f8045012e00fc5b9803b1846015c0698bad109202ec1e488a881a7025c61380e50282011400a804a812f2f546138097009102a6024806b8726309a024c06b184d00fe0728049027a00fa035cc2500d6052c0a6814117fe2dcc5ea80a918420e0460f8c2900ae1c2c2cf85b7019612b40dc40a980d6050407140a796e6015c342406b984a0114054806b16e60e3c61080150b6a0394071406b80ae034c60f806b17fe18d45d6817917ee062c05340d397fe039c5ea801501a5039e1cd8b730196015c37740a9984a02a407383a516e5039e02b817b0c6a2eb2053c0570e422dca022cc27089a307c0538c25087a015c1c68c210686042c0228b730076039c38540458896111c022410b889a307c225844707962eb40bd8bff02f22fdc085804516e5042e0c580570e41039e1b1859a81c70a745ea40a7873e309a04bc3870581015e6138057073e3092033c3a1184d015e0718c2107da0184053806717fe04a455d8abd02f605dc0bf8bc517ee02245b9812d006e2f5461381a1012e03b4073812500ae0c3423640ed832e30a2073cb73018e01f455d8abd01ce19b460e8c1b04d228e2073c0030cea0f74607891104ae306c2e48c18812f029c0338bff01122dcc61380c702ee2fdc0bf80e318420fb4030800315762af425d8c290ae2065c0738c1f009e19d41ee8097031a306c12b828b08ba3062073c0a700ce2ffc0bb8bf702f62f140448b731852065c255812d17aa068401b80e301c201f46108343018e0fb4038826d0ba60efc2d18263078a09c42dc83071846106420385071855038e1c68c2681b3049406ac0150055034e0728138819f0e6c61340b98182105c04340a7984e029c054c399183d029e5d680a581122dcc101859b16661c5a033c067013b2dcc044c3a5184d019e03581ad05fe019c0d4853880cf01ac0d6817c807f005408a4003800600fc5d640039852000c5ff8067013a3092001cc29000602a405280a7060e2eb460d80d3178a038c2e780890482091c06c8c1917ee065c0ef823701c21a72044c0e30b52029405380a9060e2eb406a8b73006a033c0338c25017226742a18089183e308c1e183b881c7034c5e280a5014e02a41838bad01aa2dcc001828b109204b45ea80e7184d034e614817517ee065c00180a5014e02a41838bad00f603545b980351836019c6128c2907de0cec1348265183a042c60c40cf88de000c01f8bad019e2ffc06a8b73184e034c0738bd5021a038c0768bf6821b064c2e740ed983603545b980d902ea18ac0968bc481cf03b403940d39852000c0cb819b033a2fdc5ea8c1d05a229c2067c03f175a019c6128c29013b0fbc00180b9095a033c60e83fb17aa034460f8c2908b6027461040d18796376c38b40cf985215cc069403f8006034401f83fb066d00fe0338c25185203445ff84ad019e02e45ea82ff0372175c145803e81b3000c2a3853d0a92029c55d8241048e043460c403f9a3a2dca001c003184e00fc03bc38d184100fe05280a70152019c6128c29095a2ffc1838bad00ee308c0cf80a5014e02a40338c25095a2ffc1838bad183600fc05280a70152019c61284ad17fe0c1c5d680d516e6039c310407780ce30942568bff1836029405380a9060e2eb406a8b7307de0d241e380770a8616943038497075901de053803f8482093c1238c0f13be3062001cc2900ee30840018bad007e2ffc06a81a501b2308a0d2c0d516e600d40338c2507de174c0cfc067184a02a41e183cb1b2e307a01fc07b00c2019c61283ef0172064401f800f1a6218bc0db841516e60f2c045c39d183d00fe0cf8067184a0fbc60d826904ca307460c81cb0c6232ec599803f18460d241e382c9075a116c5fb846f17aa0c140d2403f80ce309405c80a7038e00fc60789df0482022a0e3c3c30796071a0e5c067184a02e420a83c7196a308a0e3cc1f069a12fa0dbc06b035a0294145817d1091067e6158c1b00f601840338c2507de02e41358521060601b4319862f17fe0a2c30584a501aa066c5fb8b7317aa212409485c6800701dc6108c290006308c0678b7300ce3094614819f07de00ec124418d96e6271c60740038006168c2dc818c8007000c0c6419f983e0e64613418d80ce309460d830301a7146c615400381a22ffc0678b7300c2019c61283ef017218bc0018c1b015209ac1328c2b1832034c1dd802f051a0d02069c0cf16e6019c61283d7031901de614807701a60d3c6114199872e21220c9c28b039d034e0338c2507de034c319863105162ccc60d8067184a09a41328c1d03262eb438b8c1f039e0e145b941939832019c61280cf16e6271c6078253191906361018c1e81a7019c61280b9082a0f14069407780ce30946148077175a033c0688b73031a0d3c6118383008e307a0c6cb7300b62ffc0338c2507de02e431780038006129409482ff01af171c5fb400380b618cc317828b001e000c037407780ce309461483ef00ee2ffc06a8b73006a035c2e940d996e600d40338c2507de1c2203bc07b00ce309461483ef01b201dc00740d980ce309405c862f082a035e1e580d3983e02761c08c2680ef016c03b8b7280cf034c06b8bad16e606340338848810b) (ReplayFast.packedGroup 6 0x22c04b807d024a19a42ff81c9099e34e43d7407d8116025c2ae809d002a12342be81c900f904963ec87e103ca1f0465887c3022f01d423e410d86b6122a021c04303ce195c4fa40c780ea074a040c7e10f8201fe3e48689018d01f61fa8095104501ee03d85550d2219c432e807d0d2201fc03d808f0ee901fe3388cc480fb1a44338807f13a6192c03e872709de1d5c3b1407d8d22198403f80810ce2274c03e408183fa079452d876e80ff1dd403d808100fe33cc2aa407d8cfa1c8a03dc78d00f60c5c040807f19fe1e4203dc4af0ed601ec3ad807d010201fc4fe864f0bb21e4427b878c80f70054382810d0f1a1dac00d879102e201f4040807b00fe140c08b8cff0e7e0c5c04a80f5061232d45d34117810201ec03f8627079d043618887288217005443641078aaa1a4433080d281f7005418a82fb019d030e06180c081f3332c13040ed80620aa418740eb8622226a013c0270035039e5098a150ae1038e11f852d08690386188809681bf10b459f40d9802a001206bc015019d034e57281c081a30abc03940978f62025c3478c6f0d2e164434886710cc21ed43db86bb0f66132c2818a6515ca0b2c2928523094e12a422081d10bd9025e2aa87b680ef12ac00a80730aaa1a5c347859118de03442818db10aee148c1888317081a025c03b81d70f7501de06880150aaa1a5c03983110956025c047837909f601da068c01500e627ec06886610f3e1f5c0478ae503ca0c4405f87b481a30c4c12084ab002a025a056c4930159033e00288a2819700e42e0810081870c4405d40c19126070444a888f0186030427d8456818f299c36540438456192c02140c38036051a060c89510e2070444985030996155420d804e817f355c19282eb04260cdc0bb826081772404483808f0163241c48282bf0e321c744818dbf0aaa140c34b8acb18e2164425a40a98a0a2a9a053c5030cd5029600d813481130c543d0407588d2022403a87e0813b02943d0407588ca11a404487d3013a0ea431e87c900d601d418c409d8112027457980b2813b022423484650fa6125c3e4801500e63334083408988d202243eb8469011202742a986910c96029c0478d5702be2cbc39387c6814f11a404487d708d202243da831100e6119c047408b8622022a052c3150115027623484650fa20226232846901121f3c2ab868f18de11ec3e2863d0752330c3e6409780e60c5400d87968117005403940898aa61a3c637846902aa36ec3ed40858f961eec21d87d680ef15643478c6f0d2e164434886710cc2132c5938ae513a607940fe8073062a0da435f845880e71e943d387ad0aa61a5c2c886910ce20704265808f0d721ad4039850d048213d4111850f0f56045c3d140738f5a1e4c2aa86910cc207042658ae508821eaa037c503038101ae12587e080cf08c407f40578a06125427d815c80ab10a457740498a0602c2023c5291b862e02022c231064e0c22002c001110222642ab86910456354c02288768003226402388770092224c37f870100020afc2ab86990bd2126c6c38d9f1432324c2c78277031e104430586470baa08ec667832302520bf44e5888b0ab60012027caab0381012644c808f0092222c2be855b038a00aa024c5570d22192c02388771a9e0702023c5550d2219c433081c11132023c19483e6808b19c433081c106521fdc0d58618808710ac0c4403f87c213aa01ec94d0012023c4a34009929a252415f87410e8a252c2aa8dbf0a061a5c5658c710b220674134852307de0334116860906460c4400a887a8007309c1c68c2700062ffc02481a1157a051406c40038006307c01e8c268007000c6118c29001230942568057008a027201ec0091852309425680cb0322015c1cd80a70bae06d2001c00317fe00fc61280cb00ae30a40c884ad036a015c01e808b183d00fe0018bff0013011c6134003984e000c0048bad007e0ffc1ea8096807f309c612807700ae00f460f808916e61c2c14580c700b6309c14e8bd5009e06845fb807d01da0fb40018d3104c602dc2038c2b04d6306a004c03f184e00f45e2800907422dcc60f804300ae034c1e180a8807b00f45d6806b0011013e0758072807b0d34613803f178a015c1eb804f019e2dcc01b8393184a031c037859b0b7a0dcc21e846901f6037c07080d717a9002660d800916e6029401e805500ae18ac1208247010900f605d8009807e2f1400480e117ee037c5ea80790b8d002661380bf16e63094060803f178a00f404180570012019c31540bf8736029661280a5183d02ee5b98c0f00ae0d8460d40a996e6015c0018c1f0c6a309461383ff012f12e421240678b3616f418a80f8808f011c1d08b72808f019c2cf85b700ae05a40234067807e117c5e24047983603240d940458e162a64023403f808a12ac02b803f175a05ec0bc8bff17ee062c0548c1f00ce309406581b50117175c145870b0139019e0548c1f007e2eb40bd8bff02f22fdc0c580450956015c0338b730076030c5b8403f808a12ac01f8b7301162ffc05d80571092167c61485b70b5d022e0e48044807f022c01f80bf183500fe02284ab184e00fc5ea809707420e3c6128c2107da034204bc4ab00ae2dcc31a8c2509722ffc04b81b8807f309c02284ab00ae30a401f8b730c6a309425c8bff0322066204bc5d70516212201fc465007d)))) (q (q (ReplayFast.packedGroup 6 0x16642cf85a10b6e17dc035813f0512090c007809f1522278453b8cb5150a2a345638a0702f208d2007ca29001e2932019c56d15122aa401c806b027e194c5234025802200942a681c908da2d2a012c053000e148400f801100821d7c02d80c5043601b40388599168a2b4c1338331165600945ad4023849a0a2200fc01100821d7c02980c5003e2c4400182670ada15942b5852f16320fbc0118599039e01c44f9803702f6039a011c05b094a043452e819b0b8e28ea00fc5650019001e003852f000e153c067801100821d7c02980c50aca153400f826705d60bdc19e829102660c5c2f9829705161a540388037007634e42fd8601058a34945378a071502008c02a80991005007e3af8ac914e60bdc00c80710b4616e43168ace803315342a78033006e00ec01a803914162b0c4f48a95022a05e402a84d902cd001e00880410ebe014c062854f00a20bac1988133010e09040038abf04d20a442f9828b039e01c401b8080800f153c13382910be60a2c1ed8695039e01c400380370032282450b801f0586102c50140878ebe016c14985f30bde0a2c1ed81cf00e2001c01b808104ce006450f8a17004a288200cc3d302f6277400c89f6810327a40bd8a0a80db00dc01a8039141205ec4f24051802201043af8053018a0884001826700a204a435240518a9e033c2b685650ad601440738037062a1442028c54d0a9e014408a801f02f6090404089f2808303744cf80cb010e26fc02980c5135e099c02f8011139227441f7806d134e05ec4cd83cb008202e206ec54f0196033c02980c5135e099c02f80111392033406e863b02360fbc0748c71033a0c5406d40e99372273404380c501d1046e06580dd0c7626e44e68087018a2b2c074c38d043605f206ec9cd01ba054c4dc40dd8196014c06289af04ce017c00889c9134e01b44e840cb80a600444e48521168a2752043c3991399014e0088afb136a1d7c065859b166616640628ab700a62ba404380e9153600e457f854d0a9e0e641c68af115ea1c5c1a189ef024a037402540e984362ba2043c14f15fd014e0088afb136a031455b875f00a60bdc574405380a6032c2cf85b70b32016c0438a3718d62bb457f854d15d211b425581b9066229ea043c5c715d2021c35940538196166c599859900b62ba40298a0f026229ec043c33115da09cc0128b0280a704a42a6854f004603a44f780350e2e021c57883c300a503a6094854d0a9e012c0bd80e514f604bc51b40cb8a9a153c1018af10d2a073c0388d1b153627bc01b8129141e2ba402a8023012a014a062c011018a085458840c5842a08440b480110ebe2ba454f824d0d2a16842fb8ae905262ba4290814a80230e7c4e6816300222ab41ca83891662031409e8acc818b00e457f89b10b322cf41a1828b018a016c13380cb024a0afc06e8b5307f228ac074811b149505a610a89b882c70e7c4e6839f0aca2bfc062816302d105f64df89c31356196c4d74169968a0e241cf8b57167a230c5664163842a0ce2008c21b13720044108800307122ba40628b1d11862c2a008c565002105760078598829b246c281891882972d1458e41478a1a14144c64145891213ec04a83b506ca0f92021c4990085050628186730d520f6209ec215162904e618b84ae825b100405d4117811e1372080c1010622100442a4101921a2424590890a81c3038419140a98a0a132415f8555007e34b4054868b18e21a5c08085d10b220f6c5ac8d8907da033408b40e18476038203dc07b08b1003e03d800e804b01ec012406d80f601b2092c07b0afd045e03d8ac4821b01ec30540e980f634c2070c07b0c8d036e03d8d10813b01ec65e408b802a231a044c8ff010700541a54081806a144203fc887062223e203ec0f7056101ce18a829e80d7159419e405585a60ad434f402d802a01cc02a802d0622333404b402d8fc200b43e0807f0fc500b63f087d909961f8c02a802d0fa6005403980750c0a109c2a0815500561aa46be87ae80ab0274035805504462c7a02ac06b002a025424a80550752131404c81ad0fc61f6403980e101b6103401687d30fc2005403e87c905962ce4259407d812a12542628a1d01d211c2035c055075201ac0458cdf012d01563f187e100aa088c04e802d0f861f4c00a807300fa19cc33b860f0bb60c4404b808104621f6404183cd0f81020e24a84fb045e208c0f281bf09be0d6c13f4081805a1f4c04183cf0e1d01f63f089bd0fb1015600a80730622025c3f187e1005a1f4c59283570f9100b608b808101e61f640e4848f00fa1f043f087c306be00b4041818302be01543e48829193a36ca02ac1c9091e00b404181830fb201f43e087c306be005404080f30fc2132c0398171012e0a6402a402d810201f400a802300a61f643e087c306be03cc0e484ab011200b402585b5022a2ea45b08033037502263e087c900d6058c41440818fc21f64265807d0f82020404487c306be025c3e1801500e60a6457c4089891e07240c0815f1056020c03e810d011210cc3b440898fc21f043e4806b085a0f444f384228103072403e8b4101021f8a03ec01500e601f4117808880fb027403e80f3024a02544154125802a01cc070855d024a197c32487c100fa03cc04e857d0fc2123c0e4882b03022d0412c815f0f920b846d987c280fb07942be801500e6) (q (ReplayFast.packedGroup 6 0x23c00384c101a9001e04780090aaa1a441158661000e038c1af82bd01e60abc173804e800f00fc2aa86910cc200cc012804103ca001c57282550a1e239a020c5550d1e31bc34b8591048202fc47388e90e2601ea003c0330aaa1a443308009007e192c0f28ae511ce355c0af8007125236b4023403f806600242aa86910cc200fc02081e5057a24e40548934808307f433e403f8aaa1a3c63786970b221a44330802504822b940f281fd0622001401f807a8013002401989210082237c188810a8083155434982a50282247a004c0090082011e39380108083002415281a70aa9002600a85550d2e164433c8065001201046d881c08083155434b8591002a19e40328009062236c44784033808e00946a18025006615540208690808f00cc2aa8691004a011c025804181e6010413c404b892a02540c2804982d605b404a84fb163e03e40334047804a007401985550d220c443388661012e0ca4023827901ee23c2023c02500830794117403f80be018427686f4806700542aa86910cc2009411781e501a5009600a8025011e15543488033007e19c44898d810446143c3214033807e2134012c03f011e00cc2aa86970b2200940208dae804b00fc04785550d22198452d8025006501060208311011e0bac01f85550d2219c433080470092205457282cb0eca36fa024c3250052047a023c0150c7d01060478015007e02a43f9403f862a00fc020801500dd010618a80d8807f0c5406b80150aaa1a5c2c885250a46033434883150ce219840e080d3037a1af200bc8dd11b6365445c400b8abe002c10f85e10671002e00b856104ba2c34130822f0abe09042c081610a6e017c133803f02760cf42c2800b065e027201fc55b066205dc0508515077a14fc675803e802f157c006821d02c2010428980a10752005c030855b04821604134853f008e37041de858b07d2101c04d80db0a4216b2023c5630ab6157400e8095163e351416980ae8083158c2ad855d04820cc40c3820f027e04ec12985811312002c2c2815115c600fe1f4809c806b00fc0208035131e0044025897b008e125404a801f1322140c59281e10752057c0228172808f012c0f7403580820124244809509f6011c0a2803501f21672023c047192900d6023890f0ab600d419a80eb028a043a023c4fb012a012c4bd82bb008d0126025804912f5012e28e88d30afa072400a898f11360a5c4c884af062e1e0c3548603058a01a408c87d8807f243c188803e80932644499840f014e263a023c4ab006e125402380950022007c0b88045011a136405b8333076603d2023c04312a9010642280151bb900fe00a889a807700442ee86ca8073125404a801f0aba00c4143802700cd00c627d848d0061003e66c827d083e0ff4135800e800f001c1664037800e0f0201ac0070ec100c600389ba803b0654248836b006e0c3421b8427018e00d46c58047007200c400880bd015e024c04a801d0076049c0ed803f0082016408c81d50c260aac2d98b3f17822f64392891b07e2104c326404181760524467403f811e155c348868f0d32192c32085e9007e0914464403f88ee360c258403b806200e4248836b006e0c3421b8035015e025401d4037807e044c1b58039006a00dc020811706d600fc01b8041022600e409a4041805e124404a80fd04c100fe01f8037015a0e7c05a4037807213ec0898036807f044c04a8039006a00ee08b8134807300c40ca803906d6050c24881fb007500e60ca803909220654018803f0206006c020801f01fd01060a1811d04bd00fe1b58143092200bc01dcd4b0073025400d4037806a00da018ca4308ca00d400a8031012a006c01bc117014900c601a8a4300ea00541b5848508ca00c400d8037015603bc1ef817507520cf418b80a50aae023c348868f0ce218040804037873e290a018c09509f60dac24281450246040c07c8030806b0dac6c5802b802a0bac2f2802a804b13442aa86970b220afc23a8501080a16fc0e8803f019a0092019c847109a02a4420402581460e2a007ccd90f0a003c0c8809c80471b1c3dd81570f95006653a8a4f1aa5004600a802300fe006404782eb0b1a008c00a802500e60042012c0190aaa1a642f48015004a030401981e5045e21bc24d8cd9111500ce00a81070031009600c85550d221984011802503ca0c4457288fa804b00642aa86990bd2008c11783110176238421d88fc8047157400a80190046023c19282ef0055008e00c85550d1e31bc4b2826f12ce35b46388317095e177200cc977002a2234371896b0032249c17c897500920c5c2578d8f12c500664bb896b010623fc00c8567004619c44ba81ab09961b0c04a822304bd008e044867f004602540454023804600642b3849507c625d2011c40d1b5e25d200fc1bf1a650066003827512d500463f680fb110d003e06681b1096d001e00383a5000e087c58a4007800e0bdc00f4007803e001c008804100a603142a78025001e086c00c8a89155204c406840198ebe00dc03885a10bee00645398a6f04ce008a00cc521026200b465c8c70801f007c10d8025003e001c00880410ebe014c062854d0a9e003c5398019152a282c038859b166607344f4804b01ca194c518400f84ce00cc290875f0aca003c19e8a6f00b615b409f8a2d155e0574692400f84ce016c2b686950cca) (ReplayFast.packedGroup 5 0x44c34009800223aa003c00111e9001600080050002002c49d8009002201944c28d0d001e001c0168999081e037a003c00d0002070c005893b0012001c0328d0d002215a400980210046057c01289590572024417a4025800226144cc840f140a2ad2011c00100ca2614005893b1332103c2b481c3001200440c083af01e607b44ac4021801200440038065004200bc01380ed062e057c6e6400b8aba002a007c00111b6003c0168d5702be0be403289850002002400889990f1237340f481e1036206bc284850b01c1003e000832500120bb40148062801700040048011000e00c400e898500862562004c0010012001c032848902e21c9c4c288db0016003c10c8091051e09ec0e081a3020a04440168b3b12b1003e00380f10011002e2448171009a03c2004c0010009001e00a80011ab5001648c80150cf9000e03780ce8003000c0008065000e007426085570d3217a404286970b2209040028007131a25e43b8800f125d00160038003000201942ab868f18de1a5c2c886910c96007400280091262333401d40098482001c03d84c30eb900060018663000600146668003003a001c00a80110012002c00082f110e5002e001801d00120044003831510860bc440d4009800e005432c40058006001c002801d001601940b285570d1e1a6463786010bd20214011800906f6126c66c88b28013126c0044023800e139409688c88017001400182f700f20422002c02b044a00542cb80c28007000c0058241000a0054003802309f6125404a822f07ee07940d685590d2e1a3c34c859118de172c012807d00ba254c03d8950804b000c03280070f9601dc3ea4023800e000c0328555004a008c3eb4025806615543478c6f00ca1a440128671000e002c120803d054a00fc4a88a6d129d00f62aa86990bd21a5c2c880070162239438f800f121900ce00380030aae1a44019803d0fae00fc4a9403d8066001c00180650aae1a642f48691007a00fc042403d800e01942ab86990bd200f421d891c807f08ac00280f71aee2b7c21389ff002100ce0328007000600940028015018622ac4778b3b0f610096188800480070014188800705ee070c19b831700061554192868f121a242c63787828007002c17b81c3066e0c5c3508129089201e41088b45000600945bb8c03026e06443514025801609040038267004a30245b781470d050096005824101920a242fa85b7031e06ca005c005000e3564002800b004a056c00385930f350096002800b000e13bc311400b800a001c00d8622800b001c0ac8005002a04ac0604005802a00140e08503027231c2004c00719b22392003c0250016))) (q (ReplayFast.packedGroup 4 0x4600a8002801f0094006c0650017006c000c065000200d40058317000a0ea46718026801700040068021061615240084001800a005c00780010016004c1d580310996008c298829516460c2c2f183170d5a20c200bc001003d003e000801f0002001400b84d3001d005e00280310996365421680330d4e19c434385cd0d8500060af800100160124007800509420772000c03102be005c00a8003000a132c024800500020a5c011850303c1008e00983ab0241005e0188023006e193c2ec80170a1d00de0118d4f0009008e24c815f00460074019870d1941008e152816d02be00c401183250071008e152849900462ad432785e30bb21ab4002801300760b2c535857a803f125404a801f006e1364022833307e6075a01ac021001a00d200bc017000900ee2818012802311fc008403589020042010c1710021003624480108007033c001801100ca003406040038006008424384fb012a09840a280f903e6102421c816f08fd000e00180651b1a0302006c005006a00346ca8043004100d66ca801d004100ce00981550009005e265822315b9000600080168063000401a402f80020532016c0010ccd00ae000802c8053000416f4027800202ca012c0010269008e00089228043000443c4013800224f2007c0011259003600088828017) (q (ReplayFast.packedGroup 2 0x540018311002602ec017801b0cd500060068015004a004400780010622001c03280bb00620014004801700560bdc0e18337062e006200bc031001e00041888007000a00241af801700ca02ec5a6822b0cae00b466c40058062003c00b80570009003e156800e803702ec2078008802f0054009c00d0051) (ReplayFast.packedGroup 0 0x32800b002a0094000801d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22878 : (runProg 6 (evenMask 217) (s22878,get4 s22878 0) p22878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h63 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s22878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5214,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),Z6100,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2010 71),(R Z7420 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3572⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5379 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z6318,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2345 u111 111),Z3829⟩,⟨⟨(R u78 Z472 78),(R Z5566 u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1461,(R (R Z6520 u44 44) u88 88),Z1461,Z1461⟩,Z2826,(R Z4303 u120 120)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5845 u115 115) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1846 100),(R (R Z6878 u44 44) u111 111),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3318,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z5269,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z6158 u111 111),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u100 Z2069 100),(R Z7590 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3663⟩,⟨⟨(R u7 Z314 7),(R (R Z5413 u117 117) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),(R Z6364 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 (R u43 Z2413 43) 63),Z3875⟩,⟨⟨(R Z541 u107 107),(R Z5714 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u63 Z1572 63),Z6576,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2888,(R Z4406 u117 117)⟩,⟨⟨(R u71 Z736 71),Z5960,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1862 100),(R Z6898 u111 111),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3357,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5299 u114 114) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z6204,Z1076,Z1076⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7742 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3716⟩,⟨⟨(R u7 Z338 7),(R Z5471 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,Z6416,Z1352,Z1352⟩,(R Z2503 u111 111),Z4011⟩,⟨⟨Z576,(R Z5764 u117 117),Z576,Z576⟩,⟨Z1659,Z6652,Z1659,Z1659⟩,(R u121 Z2959 121),Z4561⟩,⟨⟨(R u96 Z794 96),Z6000,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7050 u111 111),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3422,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6260,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R (R u43 Z2213 43) u44 44) u59 59),(R Z7829 u44 44),(R (R (R u43 Z2213 43) u44 44) u59 59),(R (R (R u43 Z2213 43) u44 44) u59 59)⟩,Z3776⟩,⟨⟨(R u1 Z392 1),Z5534,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z6476,Z1391,Z1391⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4238 u117 117)⟩,⟨⟨Z615,(R Z5819 u117 117),Z615,Z615⟩,⟨Z1732,Z6723,Z1732,Z1732⟩,(R u126 Z3197 126),(R Z4654 u115 115)⟩,⟨⟨(R u65 Z856 65),Z6042,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,(R (R Z7253 u28 28) u44 44),Z1973,Z1973⟩,Z3503,(R (R Z4899 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5220 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),Z6114,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2022 71),(R Z7452 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3610⟩,⟨⟨Z270,(R Z5393 u117 117),Z270,Z270⟩,⟨(R (R Z1203 u20 20) u32 32),Z6330,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u126 (R u78 Z2384 78) 126),Z3837⟩,⟨⟨(R u78 Z479 78),(R (R Z5572 u114 114) u115 115),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1495 u94 94),(R Z6536 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2833 63),(R Z4350 u115 115)⟩,⟨⟨Z705,(R (R (R Z5854 u114 114) u115 115) u120 120),Z705,Z705⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6886,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3323,(R (R Z4713 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5274 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z6174,Z1044,Z1044⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7594 u28 28) u111 111),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3672⟩,⟨⟨(R u71 Z322 71),Z5423,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 (R u43 Z2420 43) 63),Z3883⟩,⟨⟨Z546,(R Z5734 u117 117),Z546,Z546⟩,⟨(R u96 Z1582 96),(R Z6592 u111 111),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2903 u52 52) u64 64),(R Z4415 u124 124)⟩,⟨⟨(R u71 Z748 71),Z5972,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6938,Z1871,Z1871⟩,Z3375,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5304 u115 115) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1081 30),Z6216,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2171,(R (R Z7751 u28 28) u111 111),Z2171,Z2171⟩,Z3733⟩,⟨⟨(R u7 Z342 7),(R Z5488 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,Z6430,Z1372,Z1372⟩,(R u57 Z2509 57),(R Z4026 u114 114)⟩,⟨⟨Z584,(R Z5770 u117 117),Z584,Z584⟩,⟨(R u1 Z1672 1),Z6672,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2963 121),(R Z4570 u115 115)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z6010,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1931,(R (R Z7133 u28 28) u44 44),Z1931,Z1931⟩,Z3433,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5337 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z6276,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2283 100),Z3783⟩,⟨⟨(R u65 Z422 65),(R Z5539 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1423,(R (R Z6494 u28 28) u88 88),Z1423,Z1423⟩,(R (R Z2634 u52 52) u59 59),Z4269⟩,⟨⟨Z625,(R (R Z5825 u114 114) u120 120),Z625,Z625⟩,⟨Z1743,Z6756,Z1743,Z1743⟩,(R u126 Z3202 126),(R Z4666 u124 124)⟩,⟨⟨Z882,Z6050,Z882,Z882⟩,⟨Z1977,(R Z7269 u111 111),Z1977,Z1977⟩,Z3519,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5229 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6128 u88 88),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2045,(R Z7508 u44 44),Z2045,Z2045⟩,Z3632⟩,⟨⟨(R u78 Z290 78),(R Z5399 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6346,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u126 Z2391 126),Z3859⟩,⟨⟨(R u78 Z484 78),(R (R Z5577 u115 115) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6550 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u63 Z2842 63),(R Z4362 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6890 u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3335,(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5287 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1051,Z6182,Z1051,Z1051⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z7639 u44 44) u88 88),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3690⟩,⟨⟨(R u71 Z330 71),Z5457,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6392 u111 111),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3947⟩,⟨⟨Z557,(R (R Z5740 u114 114) u120 120),Z557,Z557⟩,⟨(R u96 Z1638 96),(R Z6614 u44 44),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 Z2947 57),(R Z4530 u114 114)⟩,⟨⟨Z776,Z5980,Z776,Z776⟩,⟨Z1897,(R (R Z6988 u44 44) u88 88),Z1897,Z1897⟩,Z3382,(R Z4820 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5310 u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1090 30),Z6232,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2185,(R (R Z7759 u28 28) u44 44),Z2185,Z2185⟩,Z3739⟩,⟨⟨(R u71 Z362 71),(R (R Z5496 u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R Z6440 u111 111),Z1379,Z1379⟩,(R u57 Z2518 57),Z4197⟩,⟨⟨Z589,(R (R Z5775 u114 114) u117 117),Z589,Z589⟩,⟨(R u65 Z1700 65),Z6688,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R Z4582 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6018 u111 111),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7198 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3446,(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5366,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),Z6296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2306,Z3803⟩,⟨⟨Z436,(R Z5547 u117 117),Z436,Z436⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6502 u88 88),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,Z2735,Z4287⟩,⟨⟨(R u78 Z635 78),(R (R Z5830 u115 115) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1756,(R Z6790 u111 111),Z1756,Z1756⟩,(R u126 (R Z3210 u94 94) 126),(R (R Z4677 u114 114) u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z6060 u88 88),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1987 7),(R (R Z7287 u44 44) u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3546,(R Z5202 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5233 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),Z6136,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2055 u36 36),(R Z7568 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3645⟩,⟨⟨(R u7 Z303 7),(R (R Z5405 u114 114) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),Z6356,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u63 Z2404 63),Z3863⟩,⟨⟨(R u43 Z503 43),(R (R Z5582 u117 117) u124 124),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u63 Z1566 63),(R (R Z6558 u28 28) u111 111),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R Z2874 u115 115) u117 117) u120 120),Z4393⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6894,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3351,Z4774⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5292 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6192 u88 88),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),(R (R (R Z7693 u28 28) u44 44) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3708⟩,⟨⟨Z334,(R Z5462 u124 124),Z334,Z334⟩,⟨(R Z1337 u94 94),(R Z6408 u88 88),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2498,Z3987⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5747 u117 117) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6632,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,(R u121 Z2955 121),(R Z4542 u120 120)⟩,⟨⟨(R Z783 u32 32),(R Z5990 u28 28),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1919 u69 69),(R (R Z6997 u28 28) u44 44),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3388,Z4849⟩⟩,⟨⟨⟨Z88,(R Z5324 u120 120),Z88,Z88⟩,⟨Z1121,Z6248,Z1121,Z1121⟩,⟨(R u43 Z2204 43),(R Z7778 u44 44),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3760⟩,⟨⟨(R u71 Z369 71),(R (R Z5503 u117 117) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1387,(R Z6456 u28 28),Z1387,Z1387⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4221⟩,⟨⟨Z596,(R (R Z5784 u117 117) u124 124),Z596,Z596⟩,⟨Z1706,(R Z6700 u44 44),Z1706,Z1706⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4642 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1960,(R Z7235 u111 111),Z1960,Z1960⟩,Z3472,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5371 u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u71 Z1167 71),Z6304,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2319 u46 46) u61 61),Z3821⟩,⟨⟨(R Z461 u14 14),(R Z5560 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,(R Z6512 u88 88),Z1447,Z1447⟩,(R (R Z2744 u54 54) u61 61),(R Z4297 u117 117)⟩,⟨⟨(R u78 Z683 78),(R (R Z5839 u114 114) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u43 Z1782 43),(R (R Z6844 u28 28) u44 44),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R Z915 u114 114),Z6068,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u7 Z1995 7),(R (R Z7358 u28 28) u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3551,(R Z5206 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5215,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z6102,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z7434 u28 28) u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3575⟩,⟨⟨Z247,(R Z5380 u124 124),Z247,Z247⟩,⟨(R u71 Z1175 71),Z6324,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2346,Z3830⟩,⟨⟨(R u78 Z473 78),(R Z5568 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1484,(R (R Z6522 u88 88) u111 111),Z1484,Z1484⟩,(R u63 Z2827 63),(R Z4306 u124 124)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5847 u117 117) u120 120),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6882 u111 111),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3319,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z5270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z6160 u111 111),Z1023,Z1023⟩,⟨(R u100 Z2074 100),(R Z7591 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3666⟩,⟨⟨(R u7 Z317 7),(R (R Z5415 u120 120) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z6368,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u63 Z2415 63),Z3880⟩,⟨⟨(R Z543 u107 107),(R Z5715 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1574 u32 32),Z6580,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4407 u117 117)⟩,⟨⟨(R u71 Z739 71),Z5964,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6900,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3359,Z4785⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5300 u114 114) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z6208,Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7743 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3718⟩,⟨⟨(R u7 Z339 7),(R Z5482 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6418,Z1358,Z1358⟩,(R Z2504 u111 111),Z4018⟩,⟨⟨Z578,(R Z5765 u120 120),Z578,Z578⟩,⟨(R u1 Z1663 1),Z6656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2960 121),Z4562⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6002,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1924,(R Z7079 u111 111),Z1924,Z1924⟩,Z3425,(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5334 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z6264,Z1129,Z1129⟩,⟨(R (R (R u43 Z2214 43) u44 44) u59 59),(R (R Z7837 u44 44) u111 111),(R (R (R u43 Z2214 43) u44 44) u59 59),(R (R (R u43 Z2214 43) u44 44) u59 59)⟩,Z3778⟩,⟨⟨(R u1 Z398 1),Z5535,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z6480 u44 44),Z1392,Z1392⟩,Z2625,(R Z4239 u117 117)⟩,⟨⟨(R Z620 u14 14),(R Z5821 u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1734 u36 36),(R Z6745 u111 111),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z3198 126),(R Z4659 u117 117)⟩,⟨⟨Z859,Z6044,Z859,Z859⟩,⟨Z1974,(R (R Z7254 u28 28) u111 111),Z1974,Z1974⟩,Z3505,(R (R Z4901 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5224,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z948 84),Z6118,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2024 u111 111),(R Z7471 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3611⟩,⟨⟨(R Z271 u14 14),(R Z5394 u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1204 u20 20) u32 32),Z6332,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u126 Z2386 126),Z3840⟩,⟨⟨Z481,(R (R Z5573 u114 114) u117 117),Z481,Z481⟩,⟨(R Z1496 u94 94),(R Z6542 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2834 63),(R Z4354 u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1851 100),Z6887,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3326,(R (R Z4714 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5275 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6176,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z7596 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3675⟩,⟨⟨(R u71 Z327 71),(R Z5425 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z6384,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z3884⟩,⟨⟨Z547,(R Z5735 u120 120),Z547,Z547⟩,⟨(R u96 Z1584 96),Z6598,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4514⟩,⟨⟨(R Z754 u111 111),Z5974,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1879,(R Z6955 u44 44),Z1879,Z1879⟩,Z3376,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5305 u115 115) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z6218 u44 44),Z1082,Z1082⟩,⟨Z2175,(R Z7754 u28 28),Z2175,Z2175⟩,Z3735⟩,⟨⟨(R u7 Z343 7),(R Z5490 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,Z6432,Z1373,Z1373⟩,(R u57 Z2512 57),(R Z4030 u115 115)⟩,⟨⟨Z585,(R Z5771 u120 120),Z585,Z585⟩,⟨(R u65 Z1689 65),(R Z6674 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2964 121),(R Z4573 u117 117)⟩,⟨⟨(R u96 Z803 96),Z6012,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1937,(R Z7155 u111 111),Z1937,Z1937⟩,Z3437,(R Z4883 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5338 u124 124),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z6284 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2286 100),Z3784⟩,⟨⟨(R u65 Z424 65),(R Z5540 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z6496 u28 28) u88 88),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R (R Z2635 u52 52) u59 59),Z4271⟩,⟨⟨(R u78 Z628 78),(R (R Z5826 u114 114) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u100 Z1749 100),(R Z6760 u44 44),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z3204 126),(R Z4667 u124 124)⟩,⟨⟨(R u84 Z891 84),Z6052,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1981 7),Z7273,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3522,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5230 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),(R Z6130 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2050,(R (R Z7518 u44 44) u88 88),Z2050,Z2050⟩,Z3633⟩,⟨⟨(R u78 Z291 78),(R Z5400 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6348,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,(R u126 (R u78 Z2393 78) 126),Z3860⟩,⟨⟨(R u78 Z485 78),(R (R Z5578 u115 115) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6552 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2848,Z4377⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5863 u115 115) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1855 100),(R Z6891 u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3337,Z4768⟩⟩,⟨⟨⟨Z35,(R Z5288 u117 117),Z35,Z35⟩,⟨Z1054,Z6184,Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R (R Z7648 u28 28) u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3691⟩,⟨⟨(R u71 Z331 71),(R Z5458 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,Z6400,Z1322,Z1322⟩,(R (R Z2478 u46 46) u64 64),(R Z3967 u124 124)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5741 u114 114) u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 Z1642 96),(R Z6616 u44 44),(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z4534 u115 115)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5984,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1899,(R Z6993 u28 28),Z1899,Z1899⟩,Z3384,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5313,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z6236,Z1108,Z1108⟩,⟨Z2186,(R (R (R Z7763 u28 28) u44 44) u111 111),Z2186,Z2186⟩,Z3756⟩,⟨⟨(R u71 Z364 71),(R (R Z5497 u114 114) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z6446,Z1384,Z1384⟩,(R u57 Z2525 57),Z4199⟩,⟨⟨Z591,(R (R Z5776 u114 114) u120 120),Z591,Z591⟩,⟨(R u65 Z1701 65),(R (R Z6690 u44 44) u111 111),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z4622⟩,⟨⟨(R u1 Z823 1),(R Z6020 u111 111),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z7199 u111 111),Z1951,Z1951⟩,Z3447,(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5367 u114 114),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1146 7),Z6298,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3805⟩,⟨⟨Z440,(R Z5548 u120 120),Z440,Z440⟩,⟨(R u96 Z1432 96),(R Z6504 u88 88),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R (R Z2740 u54 54) u61 61),(R Z4290 u114 114)⟩,⟨⟨(R Z651 u69 69),(R (R Z5832 u117 117) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1763 u114 114),(R Z6808 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 Z3231 63),(R (R Z4678 u114 114) u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z6062 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1990 7),(R Z7289 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3547,(R Z5203 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5262 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6144,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u100 Z2057 100),(R (R Z7578 u28 28) u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3649⟩,⟨⟨(R u7 Z304 7),(R (R Z5406 u114 114) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z6358 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u63 (R u43 Z2407 43) 63),Z3864⟩,⟨⟨(R u43 Z512 43),(R (R Z5584 u120 120) u124 124),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u63 Z1568 63),(R (R Z6560 u28 28) u111 111),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4394⟩,⟨⟨(R u7 Z723 7),Z5954,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1859 100),Z6895,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3352,(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5293 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6194 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),(R (R (R Z7694 u28 28) u88 88) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3710⟩,⟨⟨(R u7 Z335 7),Z5466,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),(R Z6410 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2499,Z3993⟩,⟨⟨Z573,(R (R Z5748 u117 117) u124 124),Z573,Z573⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6636,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R u121 Z2956 121),(R Z4543 u120 120)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5992 u28 28),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6998 u28 28) u111 111),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3390,(R Z4853 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5325 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z6252 u88 88),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u43 Z2207 43),(R (R Z7791 u44 44) u111 111),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3762⟩,⟨⟨(R Z386 u88 88),(R (R Z5504 u117 117) u124 124),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1388,Z6460,Z1388,Z1388⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4230 u114 114)⟩,⟨⟨Z597,(R (R Z5786 u120 120) u124 124),Z597,Z597⟩,⟨Z1712,(R Z6706 u111 111),Z1712,Z1712⟩,(R u126 (R u121 Z3156 121) 126),(R Z4643 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z7241 u88 88),Z1963,Z1963⟩,Z3498,(R (R Z4894 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5375,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6306 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2320 u46 46) u61 61),Z3823⟩,⟨⟨(R Z462 u14 14),(R Z5562 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u30 Z1449 30),(R Z6514 u88 88),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u126 Z2818 126),(R Z4298 u117 117)⟩,⟨⟨(R u78 Z689 78),(R (R Z5841 u114 114) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1788 u36 36),(R (R Z6845 u28 28) u111 111),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z917,Z6076,Z917,Z917⟩,⟨(R u7 Z1996 7),(R (R Z7359 u28 28) u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3563,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5218 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),Z6104,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2016 71),(R (R Z7449 u28 28) u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3579⟩,⟨⟨(R Z268 u14 14),Z5390,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1177 u88 88),Z6326,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u126 Z2380 126),Z3833⟩,⟨⟨(R u78 Z477 78),(R Z5569 u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1487,(R (R Z6524 u88 88) u111 111),Z1487,Z1487⟩,(R u63 Z2830 63),(R Z4307 u124 124)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5848 u117 117) u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1848 100),Z6884,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3320,(R (R Z4709 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5271 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z6168,Z1032,Z1032⟩,⟨(R Z2080 u120 120),(R Z7592 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3670⟩,⟨⟨(R u71 Z320 71),Z5420,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z6376,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u63 Z2417 63),Z3881⟩,⟨⟨(R Z544 u107 107),(R Z5728 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 Z1580 96),Z6584,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4413 u124 124)⟩,⟨⟨(R u71 Z742 71),Z5968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6913 u44 44),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3372,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5301 u114 114) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1078 30),Z6212,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7744 u28 28) u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3719⟩,⟨⟨(R u7 Z340 7),(R Z5484 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1364 u28 28) u59 59),Z6424,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R Z2505 u111 111),Z4022⟩,⟨⟨Z579,(R Z5766 u124 124),Z579,Z579⟩,⟨(R u1 Z1666 1),(R Z6660 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),Z4563⟩,⟨⟨(R u78 Z797 78),Z6004,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1925,(R Z7097 u28 28),Z1925,Z1925⟩,Z3427,Z4876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5335 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z6268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2279 100),(R Z7847 u111 111),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3780⟩,⟨⟨(R u65 Z415 65),(R Z5536 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z6484 u111 111),Z1393,Z1393⟩,Z2629,(R Z4242 u120 120)⟩,⟨⟨(R Z621 u14 14),(R (R Z5823 u114 114) u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1739 100),Z6750,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z3200 126),(R Z4662 u120 120)⟩,⟨⟨Z864,Z6046,Z864,Z864⟩,⟨Z1975,(R Z7256 u28 28),Z1975,Z1975⟩,Z3506,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5227,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u115 115),Z6124,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2030,(R (R Z7483 u44 44) u111 111),Z2030,Z2030⟩,Z3613⟩,⟨⟨(R u78 Z287 78),(R Z5395 u124 124),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1205 u20 20),(R Z6338 u111 111),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2388 126),Z3854⟩,⟨⟨Z482,(R (R Z5574 u114 114) u120 120),Z482,Z482⟩,⟨(R Z1497 u94 94),(R Z6544 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u63 Z2836 63),(R Z4355 u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6888,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3328,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5285,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,Z6178,Z1047,Z1047⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7615 u111 111),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3677⟩,⟨⟨(R u71 Z328 71),(R Z5427 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z6386 u44 44),Z1288,Z1288⟩,Z2463,Z3885⟩,⟨⟨Z548,(R Z5736 u124 124),Z548,Z548⟩,⟨(R u96 Z1585 96),Z6600,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z2945 57),Z4525⟩,⟨⟨Z758,Z5976,Z758,Z758⟩,⟨Z1893,(R Z6961 u28 28),Z1893,Z1893⟩,Z3378,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5307 u117 117) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1087 30),(R Z6222 u111 111),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2177,(R (R Z7755 u28 28) u44 44),Z2177,Z2177⟩,Z3737⟩,⟨⟨(R u7 Z344 7),(R Z5491 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R Z6434 u44 44),Z1375,Z1375⟩,(R u57 Z2515 57),(R Z4038 u120 120)⟩,⟨⟨Z587,(R Z5772 u124 124),Z587,Z587⟩,⟨(R u65 Z1692 65),(R Z6676 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4574 u117 117)⟩,⟨⟨Z811,(R Z6014 u44 44),Z811,Z811⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7167 u44 44) u111 111),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3443,(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5363,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),Z6292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2291 u107 107) u124 124),Z3789⟩,⟨⟨(R u65 Z427 65),Z5544,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),(R Z6498 u88 88),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R Z2637 u52 52) u59 59),Z4285⟩,⟨⟨(R u78 Z631 78),(R (R Z5828 u115 115) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u100 Z1751 100),(R Z6761 u111 111),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z3205 126),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R u84 Z892 84),Z6056,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),(R Z7274 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3524,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5231 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6132 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2052 u36 36),(R (R Z7527 u28 28) u44 44),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3642⟩,⟨⟨(R u78 Z293 78),(R Z5401 u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1235,Z6350,Z1235,Z1235⟩,(R u126 (R u78 Z2394 78) 126),Z3861⟩,⟨⟨Z490,(R (R Z5579 u115 115) u124 124),Z490,Z490⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z6554 u28 28) u44 44),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z4379⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6892,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z3339,Z4769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5289 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,Z6188,Z1060,Z1060⟩,⟨(R u121 Z2117 121),(R (R Z7649 u28 28) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3696⟩,⟨⟨(R u71 Z332 71),(R Z5460 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1328,Z6404,Z1328,Z1328⟩,(R (R Z2479 u44 44) u64 64),Z3985⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5743 u115 115) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 Z1651 96),(R Z6620 u111 111),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u121 Z2953 121),(R Z4538 u117 117)⟩,⟨⟨(R Z780 u14 14),(R Z5986 u88 88),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1902,(R Z6995 u28 28),Z1902,Z1902⟩,Z3385,(R Z4823 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5321 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,Z6240,Z1109,Z1109⟩,⟨Z2187,(R (R Z7765 u28 28) u44 44),Z2187,Z2187⟩,Z3758⟩,⟨⟨(R u71 Z365 71),(R (R Z5499 u115 115) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1385,Z6448,Z1385,Z1385⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),Z4213⟩,⟨⟨Z593,(R (R Z5777 u114 114) u124 124),Z593,Z593⟩,⟨(R u65 Z1703 65),(R (R Z6692 u44 44) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4633 u117 117)⟩,⟨⟨(R u1 Z825 1),Z6026,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1954,(R Z7217 u28 28),Z1954,Z1954⟩,Z3469,(R (R Z4890 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5369 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1148 7),Z6300,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2316 u46 46) u61 61),Z3806⟩,⟨⟨Z450,(R Z5549 u124 124),Z450,Z450⟩,⟨(R u84 Z1434 84),(R Z6506 u88 88),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2741 u54 54) u61 61),(R Z4293 u115 115)⟩,⟨⟨(R u78 Z679 78),(R (R Z5833 u117 117) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,(R Z6815 u111 111),Z1765,Z1765⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z6064 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),(R Z7304 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3548,(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5264 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6148,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z2061 100),(R Z7588 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3651⟩,⟨⟨(R u7 Z306 7),(R (R Z5410 u115 115) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1265 121),(R Z6360 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u63 Z2409 63),Z3866⟩,⟨⟨Z514,(R Z5711 u114 114),Z514,Z514⟩,⟨(R u63 Z1569 63),(R Z6566 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),Z4395⟩,⟨⟨(R u7 Z725 7),Z5956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6896,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3353,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5294 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6196 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2136,(R (R (R Z7727 u44 44) u88 88) u111 111),Z2136,Z2136⟩,Z3712⟩,⟨⟨(R u7 Z336 7),(R Z5467 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1340 u94 94),(R Z6412 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2501 u111 111),Z3994⟩,⟨⟨Z574,(R (R Z5750 u120 120) u124 124),Z574,Z574⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z6638 u44 44),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R u121 Z2957 121),(R Z4546 u124 124)⟩,⟨⟨(R u78 Z785 78),Z5996,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z7031 u44 44) u111 111),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3413,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5329,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6254 u28 28),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u59 59),(R Z7824 u111 111),(R (R (R u43 Z2210 43) u44 44) u59 59),(R (R (R u43 Z2210 43) u44 44) u59 59)⟩,Z3763⟩,⟨⟨Z387,(R (R Z5506 u120 120) u124 124),Z387,Z387⟩,⟨Z1389,Z6468,Z1389,Z1389⟩,(R (R Z2584 u52 52) u58 58),(R Z4234 u115 115)⟩,⟨⟨Z598,(R Z5817 u114 114),Z598,Z598⟩,⟨Z1718,(R Z6708 u111 111),Z1718,Z1718⟩,(R u126 (R u121 Z3157 121) 126),(R Z4649 u114 114)⟩,⟨⟨(R u65 Z849 65),Z6034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,(R (R Z7244 u44 44) u88 88),Z1969,Z1969⟩,Z3500,(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5376 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6308 u88 88),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2342 u111 111),Z3826⟩,⟨⟨(R u78 Z467 78),(R Z5563 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u30 Z1450 30),(R Z6516 u88 88),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z4299 u117 117)⟩,⟨⟨(R u78 Z691 78),(R (R Z5843 u115 115) u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1792 100),(R Z6847 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 (R u96 Z3306 96) 126),(R (R Z4694 u115 115) u117 117)⟩,⟨⟨Z932,Z6080,Z932,Z932⟩,⟨(R u7 Z1997 7),(R (R Z7392 u44 44) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3564,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5219 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z6110,Z943,Z943⟩,⟨(R u71 Z2019 71),(R (R Z7450 u28 28) u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3608⟩,⟨⟨(R Z269 u14 14),(R Z5391 u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1198,Z6328,Z1198,Z1198⟩,(R u126 Z2382 126),Z3835⟩,⟨⟨(R u78 Z478 78),(R Z5570 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1490,(R Z6532 u88 88),Z1490,Z1490⟩,Z2832,Z4342⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5850 u120 120) u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1849 100),Z6885,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3322,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5273 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z6172,Z1038,Z1038⟩,⟨Z2083,(R (R Z7593 u28 28) u44 44),Z2083,Z2083⟩,Z3671⟩,⟨⟨(R u71 Z321 71),Z5421,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z6380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u63 (R u43 Z2418 43) 63),Z3882⟩,⟨⟨(R Z545 u107 107),(R Z5730 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1581 96),(R Z6588 u44 44),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2902 u54 54) u64 64),(R Z4414 u124 124)⟩,⟨⟨(R u71 Z745 71),Z5970,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1866 100),Z6931,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3373,(R Z4794 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5303 u115 115) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z6214,Z1079,Z1079⟩,⟨Z2166,(R (R Z7750 u28 28) u44 44),Z2166,Z2166⟩,Z3722⟩,⟨⟨(R u7 Z341 7),(R Z5486 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1365 u28 28) u59 59),Z6428,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,Z2506,(R Z4025 u114 114)⟩,⟨⟨Z582,(R Z5768 u114 114),Z582,Z582⟩,⟨(R u1 Z1668 1),(R Z6664 u111 111),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2962 121),(R Z4566 u114 114)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6008,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1928,(R Z7104 u111 111),Z1928,Z1928⟩,Z3428,(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5336 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z6272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2281,(R (R Z7850 u44 44) u111 111),Z2281,Z2281⟩,Z3782⟩,⟨⟨(R u65 Z418 65),(R Z5538 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1421 96),Z6492,(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2632,(R Z4246 u124 124)⟩,⟨⟨(R Z623 u14 14),(R (R Z5824 u114 114) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u100 Z1740 100),(R Z6754 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z3201 126),(R Z4663 u120 120)⟩,⟨⟨Z873,Z6048,Z873,Z873⟩,⟨Z1976,(R Z7261 u44 44),Z1976,Z1976⟩,Z3517,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5228,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z998 84),(R Z6126 u88 88),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2044,(R Z7491 u28 28),Z2044,Z2044⟩,Z3620⟩,⟨⟨(R u78 Z288 78),(R Z5397 u114 114),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1206 u32 32),(R Z6340 u111 111),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u126 (R u78 Z2390 78) 126),Z3858⟩,⟨⟨(R u78 Z483 78),(R (R Z5575 u114 114) u124 124),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1498 u94 94),(R Z6548 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u63 Z2839 63),(R Z4358 u120 120)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1853 100),Z6889,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3333,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5286 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z6180,Z1049,Z1049⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z7627 u44 44) u111 111),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3689⟩,⟨⟨(R u71 Z329 71),(R Z5429 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1305 30),(R Z6390 u111 111),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3895⟩,⟨⟨Z551,(R (R Z5739 u114 114) u117 117),Z551,Z551⟩,⟨(R Z1605 u127 127),Z6612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2946 57),Z4527⟩,⟨⟨Z765,Z5978,Z765,Z765⟩,⟨Z1894,(R Z6978 u44 44),Z1894,Z1894⟩,Z3380,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5308 u117 117) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z6224 u111 111),Z1088,Z1088⟩,⟨Z2183,(R (R Z7756 u28 28) u111 111),Z2183,Z2183⟩,Z3738⟩,⟨⟨(R u71 Z361 71),(R Z5492 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R Z6438 u111 111),Z1378,Z1378⟩,(R u57 Z2516 57),(R Z4042 u124 124)⟩,⟨⟨Z588,(R (R Z5774 u114 114) u115 115),Z588,Z588⟩,⟨(R u65 Z1698 65),(R Z6680 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4578 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z6016 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7178 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3445,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5365,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1143 7),Z6294,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3801⟩,⟨⟨(R u65 Z428 65),(R Z5545 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),(R Z6500 u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2731,Z4286⟩,⟨⟨(R u78 Z632 78),(R (R Z5829 u115 115) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u100 Z1753 100),(R Z6783 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z3207 126),(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z895,(R Z6058 u88 88),Z895,Z895⟩,⟨(R u7 Z1986 7),(R Z7275 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3545,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5232 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6134,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z2053 u36 36),(R (R Z7528 u28 28) u111 111),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3644⟩,⟨⟨(R Z296 u69 69),(R (R Z5404 u114 114) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1239 57),Z6352,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u43 Z2402 43),Z3862⟩,⟨⟨Z493,(R (R Z5581 u117 117) u120 120),Z493,Z493⟩,⟨Z1553,(R (R Z6556 u28 28) u44 44),Z1553,Z1553⟩,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),Z4390⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1857 100),Z6893,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3341,Z4770⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5290 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u69 69),(R Z6190 u88 88),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2119 121),(R (R Z7682 u44 44) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3707⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5461 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1336 u94 94),(R Z6406 u88 88),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3986⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5745 u115 115) u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z6628,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,(R u121 Z2954 121),(R Z4541 u120 120)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5988 u88 88),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1908,(R Z6996 u28 28),Z1908,Z1908⟩,Z3386,(R Z4824 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5323 u117 117),Z87,Z87⟩,⟨Z1112,Z6244,Z1112,Z1112⟩,⟨Z2188,(R (R Z7767 u28 28) u111 111),Z2188,Z2188⟩,Z3759⟩,⟨⟨(R u71 Z367 71),(R (R Z5501 u115 115) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R Z6452 u88 88),Z1386,Z1386⟩,Z2570,Z4214⟩,⟨⟨Z594,(R (R Z5783 u117 117) u120 120),Z594,Z594⟩,⟨(R u65 Z1704 65),(R Z6698 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4635 u117 117)⟩,⟨⟨(R u1 Z827 1),Z6028,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1957,(R Z7224 u111 111),Z1957,Z1957⟩,Z3471,(R (R Z4891 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5370 u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1149 7),Z6302,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2318 u46 46) u61 61),Z3808⟩,⟨⟨Z456,Z5559,Z456,Z456⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6508 u88 88),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R (R Z2743 u54 54) u61 61),(R Z4294 u115 115)⟩,⟨⟨(R u78 Z680 78),(R (R Z5835 u120 120) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u43 Z1779 43),(R (R Z6829 u28 28) u88 88),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨Z907,Z6066,Z907,Z907⟩,⟨(R u7 Z1993 7),(R Z7322 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3550,(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5266 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6150,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u100 Z2067 100),(R Z7589 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3661⟩,⟨⟨(R u7 Z313 7),(R (R Z5412 u117 117) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u121 Z1268 121),(R Z6362 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u63 Z2411 63),Z3868⟩,⟨⟨Z540,(R Z5713 u117 117),Z540,Z540⟩,⟨(R u63 Z1571 63),(R Z6568 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z4397 u114 114)⟩,⟨⟨(R u71 Z733 71),Z5958,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6897 u44 44),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z3355,(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5296 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6200,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7737 u28 28) u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3713⟩,⟨⟨(R u7 Z337 7),(R Z5470 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z6414,Z1341,Z1341⟩,(R Z2502 u111 111),Z4005⟩,⟨⟨Z575,Z5761,Z575,Z575⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z6644 u111 111),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,(R u121 Z2958 121),(R Z4547 u124 124)⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5998,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7049 u44 44),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3415,(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5332,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z6256 u28 28),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u59 59),(R (R Z7827 u44 44) u111 111),(R (R (R u43 Z2212 43) u44 44) u59 59),(R (R (R u43 Z2212 43) u44 44) u59 59)⟩,Z3775⟩,⟨⟨(R u1 Z389 1),Z5532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z6472,Z1390,Z1390⟩,(R (R Z2585 u54 54) u58 58),(R Z4237 u117 117)⟩,⟨⟨Z599,(R Z5818 u115 115),Z599,Z599⟩,⟨Z1729,Z6713,Z1729,Z1729⟩,(R u126 Z3195 126),(R Z4650 u114 114)⟩,⟨⟨(R u65 Z854 65),Z6036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,(R Z7250 u28 28),Z1972,Z1972⟩,Z3501,(R (R Z4898 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z6316,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2344 u111 111),Z3827⟩,⟨⟨Z469,(R Z5564 u124 124),Z469,Z469⟩,⟨(R u30 Z1455 30),(R (R Z6518 u44 44) u88 88),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2825,(R Z4301 u120 120)⟩,⟨⟨(R u78 Z693 78),(R (R Z5844 u115 115) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6866 u111 111),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3317,(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z935,(R Z6092 u111 111),Z935,Z935⟩,⟨(R u71 Z2007 71),(R Z7413 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3570,Z5212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22878 ok22878)
