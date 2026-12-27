import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s40175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 7969849215037097885734) (lf 57349)) (node (lf 12819095707) (lf 10469687324) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 981896874993221696) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638257893) (lf 6051198665889813790732) (lf 15638257893) (lf 15638257893))) (node (node (lf 112160656195725) (lf 900814488306286603) (lf 1044943977952362558) (lf 112160656195725)) (node (lf 88859811120685952352403462) (lf 1026937269984591912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212802) (lf 981896874993303628) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023635) (lf 1044917586854330388) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1106040) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 918828890439909420) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531274456545771540) (lf 1035947769116541018) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394313) (lf 774704902110019612) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414197357364863026) (lf 119858981978166) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364451359) (lf 5903651732698609958920) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 855785095008075808) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3473785) (lf 936849889374634032) (lf 1335443)) (node (lf 725166411895472272) (lf 1035913684658733084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1035941177349128326) (lf 125351037157440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139978) (lf 6051225687487578062860) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695889) (lf 900822189115768890) (lf 8191327255104513048646) (lf 1695889)) (node (lf 12550791341) (lf 1032232) (lf 12550791341) (lf 12550791341)) (node (lf 5302214727) (lf 1035940072535146572) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7674593213570546450452) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702772373) (lf 1026904284635398168) (lf 116558702772373) (lf 116558702772373)) (node (lf 3959840803) (lf 981879284820557868) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 1053967665184194660) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 8043600157037493141532) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672815) (lf 102260353269818) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772459235) (lf 828752500516749320) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 1044949473497317408) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1044953872617635888) (lf 1237127)) (node (lf 12013854883) (lf 100063611633704) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906183) (lf 125352782102592) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503584176538181550126) (lf 6493992581253686394892) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288604689) (lf 524299) (lf 1071984269562069086) (lf 3288604689)) (node (lf 59926672416805) (lf 8043618180232095678508) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 128657088397396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 14093884496544902529086) (lf 7969885233938512265236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6715326495144419672198) (lf 1053925882802470936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 7527109351664846848054) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311240331416) (lf 5903588682303826657288) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260711) (lf 1044923084815204378) (lf 3260711) (lf 3260711))) (node (node (lf 51129237069845) (lf 918820090991345692) (lf 51129237069845) (lf 51129237069845)) (node (lf 175926222913568) (lf 954865381355978810) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638241445) (lf 7674638242969750470664) (lf 15638241445) (lf 15638241445)) (node (lf 3473749) (lf 891813892295540772) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109961364447366) (lf 85770967367708) (lf 999910180299456586) (lf 109961364447366)) (node (lf 125355869642914) (lf 128649974513704) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 119860189937736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908913) (lf 7305766414088694906892) (lf 1908913) (lf 1908913))) (node (node (lf 1812111379) (lf 116556688949259) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 94566456229932) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1032278) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 8191048005539336503318) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421438472) (lf 10201530392) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 100063611715638) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 7305577260705321746440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 1044953871141240858) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 900805695434719260) (lf 1302559) (lf 1302559)) (node (lf 14295834819) (lf 126456320278586) (lf 14295834819) (lf 14295834819)) (node (lf 131407277777063) (lf 7453376393276635529224) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 8781623046772594769956) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548869) (lf 3342703) (lf 7674737338654227218470) (lf 548869)) (node (lf 14966841503) (lf 85770363387932) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1053954470104891456) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108541542600) (lf 7010429357724455305228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385041) (lf 981879282806915083) (lf 1044949475510583358) (lf 385041)) (node (lf 819750800901554310) (lf 704552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 119860458373196) (lf 59928551710733) (lf 59928551710733)) (node (lf 1728691) (lf 1044919785877618708) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 125352782102539) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 8486457131592242069548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368533) (lf 119855224127578) (lf 14564368533) (lf 14564368533)) (node (lf 3277077) (lf 891813891356016662) (lf 3277077) (lf 3277077))) (node (node (lf 7969714099905612644488) (lf 774704903586414620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325107) (lf 126456051843126) (lf 12819325107) (lf 12819325107)) (node (lf 14967062734) (lf 6051252706886319079432) (lf 14967062734) (lf 14967062734)) (node (lf 3408193) (lf 999900283084193824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1071957878195994672) (lf 872488965)) (node (lf 88521290481808) (lf 837764092583575592) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933166964745) (lf 1026940568519524416) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 7453178237092054122508) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 102260353220619) (lf 8781650087062056714310) (lf 1433759)) (node (lf 15772115117) (lf 126452293746728) (lf 15772115117) (lf 15772115117)) (node (lf 7449731143) (lf 112158642733132) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 7674638249566820237332) (lf 25233924214) (lf 25233924214))) (node (node (lf 47830836387863) (lf 7379472332187444281368) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 128654404042796) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 128651317149802) (lf 48934106603545) (lf 48934106603545)) (node (lf 3391773) (lf 7969930271034297679894) (lf 3391773) (lf 3391773))) (node (node (lf 102815008776339) (lf 819740902141902876) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309487) (lf 1053944574500143162) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 1044925282630533128) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 1044957170078826528) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541666164741) (lf 112159246352395) (lf 909831590682116158) (lf 22541666164741)) (node (lf 1351717) (lf 954865381221548072) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 8456699968) (lf 15638077641) (lf 15638077641)) (node (lf 16040943791) (lf 8781388846397831544844) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 13422878792) (lf 10805715085) (lf 10805715085)) (node (lf 1351139264859242508) (lf 837764096744439852) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1513254010252525584) (lf 1026937271326900308) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 112160387203096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512780695877238806) (lf 102266795671606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189267) (lf 7305541231908302716936) (lf 52233044189267) (lf 52233044189267)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 10477894764999764770828) (lf 10469507100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6644359235) (lf 954865384040333370) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365607) (lf 891813890416492552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 127555698196516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 100059182333963) (lf 127557308973136) (lf 614411)) (node (lf 30239321546787) (lf 13422362664) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509478091) (lf 13422755912) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007735) (lf 1044946173620207628) (lf 1007735) (lf 1007735))) (node (node (lf 3422740499) (lf 8456421387) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 109962706092076) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 126451891093590) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349911) (lf 837755296490520604) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 7822338321638029361206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 8191020976244990836744) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 7010501426313609642016) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 8633995046589074866204) (lf 6375612447) (lf 6375612447)) (node (lf 15369674947) (lf 8486529196882861523002) (lf 15369674947) (lf 15369674947)) (node (lf 131407143526599) (lf 1044943974328483848) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 7674638259462424887334) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7969930279830390702118) (lf 548875)) (node (lf 35736342732825) (lf 125354795368476) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 981901273039798336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609034) (lf 7969660049559096819724) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385031) (lf 837769595309211702) (lf 8781650082664010203198) (lf 385031)) (node (lf 8486322024707295297670) (lf 14630469672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 125358016593996) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 7969714097152671875092) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 702645110525100056) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 11543429164) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 15301853284) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927))) (node (node (lf 7969822190145161560200) (lf 8486276978811053899804) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 14966964382) (lf 7010483398720960593928) (lf 14966964382) (lf 14966964382)) (node (lf 3162439) (lf 7969849211738563002400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 7453376415266868084784) (lf 2483134469)) (node (lf 6644080675) (lf 11543085096) (lf 6644080675) (lf 6644080675)) (node (lf 1477229061658451976) (lf 119855223881792) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 69826438324327) (lf 6125039685380314759180) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1044953874362466378) (lf 1187857)) (node (lf 15772115107) (lf 6863008545114027376684) (lf 15772115107) (lf 15772115107)) (node (lf 14966989007) (lf 116556286312532) (lf 14966989007) (lf 14966989007)) (node (lf 1007723) (lf 936849887495585812) (lf 1007723) (lf 1007723))) (node (node (lf 84022336846697872777953286) (lf 8412490000317058220056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3422855189) (lf 1026915281094344748) (lf 3422855189) (lf 3422855189)) (node (lf 66526426865737) (lf 936830094608564244) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 8781623039076013375510) (lf 3244321) (lf 3244321))) (node (node (lf 837756402579759250) (lf 7822257242551085383708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015844192414) (lf 109963645616186) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7969741127546529169444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79790579942186610048679940) (lf 900803497418096664) (lf 127556101013566) (lf 79790579942186610048679940)) (node (lf 3020234789) (lf 1053944574500093992) (lf 3020234789) (lf 3020234789)) (node (lf 15638012041) (lf 8412634141893413404744) (lf 15638012041) (lf 15638012041)) (node (lf 1076488969238724782) (lf 1044926382410612748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 109960223506504) (lf 11879456905) (lf 11879456905)) (node (lf 11611185293) (lf 954857684640202796) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 116556689244244) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 8781587009179482718228) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 954846691940007960) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 837769594302578742) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 8190984947447971807240) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 855785094605422618) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 85769960554524) (lf 88521223397517) (lf 88521223397517)) (node (lf 1728707) (lf 102263037804602) (lf 1728707) (lf 1728707)) (node (lf 13208400242012121219142) (lf 999900281473581064) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277145) (lf 7674737337554715590692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 81000833945388945089052676) (lf 116553870016523) (lf 1071975470918910040) (lf 81000833945388945089052676)) (node (lf 56628540153895) (lf 112155958018088) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439491) (lf 1035937873511891016) (lf 120410416439491) (lf 120410416439491)) (node (lf 1007715) (lf 8191327223218675843084) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 1958063) (lf 900814491930394668) (lf 1958063) (lf 1958063)) (node (lf 14698569875) (lf 126458467762266) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 7674584207470803320854) (lf 3260685) (lf 3260685))) (node (node (lf 119309428007063) (lf 85767678656540) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 918834387998048310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 6051207670890045292552) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 6494001599448057430048) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 8043735265026314502172) (lf 4228112407) (lf 4228112407)) (node (lf 15369674957) (lf 1053944575842664506) (lf 15369674957) (lf 15369674957)) (node (lf 135805726941351) (lf 1044949471886704648) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 1044953871946547238) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 10470015004) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 927851487757353094) (lf 1053958868151468096) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355992209000575549514) (lf 7305586270103599759372) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81605370723245044590002182) (lf 918834384642424843) (lf 1044946177512521798) (lf 81605370723245044590002182)) (node (lf 26940786647049) (lf 15301640232) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 13691240524) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7305649324896429572116) (lf 8523800663) (lf 8523800663))) (node (node (lf 85772108734610) (lf 702645113209454616) (lf 85772108734610) (lf 85772108734610)) (node (lf 417827) (lf 119858310889516) (lf 417827) (lf 417827)) (node (lf 65427317907479) (lf 15704457322) (lf 65427317907479) (lf 65427317907479)) (node (lf 3490073) (lf 8191210135125922136086) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 6863008536317934354460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 100064014827574) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 8191075019440519381000) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 1044943975939096608) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3359103) (lf 7674755358550294872112) (lf 188423)) (node (lf 1351843) (lf 94566456066088) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 983104) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 7453205258689818394636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 109960223064128) (lf 1044957173300052048) (lf 5435957261)) (node (lf 128655344107682) (lf 819749698637578284) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714443) (lf 8634058127770183745620) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 1071957876316946452) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 918817891968090136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 20669825044) (lf 1053936878858616876) (lf 20669825044) (lf 20669825044)) (node (lf 119311307448473) (lf 972891876976427088) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195173) (lf 828750302701420570) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 8633913981795782049820) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8043699252721969889338) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542244) (lf 8191102041038283653128) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 7674638258362913259556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187435657) (lf 83571944390680) (lf 999907981276201030) (lf 110511187435657)) (node (lf 6778363941) (lf 116553870213160) (lf 6778363941) (lf 6778363941)) (node (lf 8560262142083443769480) (lf 8634031099575349706824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958097) (lf 855785093665898508) (lf 1958097) (lf 1958097))) (node (node (lf 14027202705) (lf 116557292945492) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 1026915279751872556) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 15301640278) (lf 14027399313) (lf 14027399313)) (node (lf 3514795) (lf 1071984264596013076) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 119856968712216) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 100061330014262) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 5903624711100845686792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244337) (lf 8191210137324945391642) (lf 3244337) (lf 3244337))) (node (node (lf 87971467575444) (lf 8043681221830785957916) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235342531) (lf 8634058113476532584506) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7674701293364533772296) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473755) (lf 7969930278730879074340) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112710479126669) (lf 327691) (lf 7453376422963449479230) (lf 112710479126669)) (node (lf 88858040197222780681601030) (lf 112158239719464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300482) (lf 8486457149184428113996) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 811059) (lf 1071984264059142156) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 8486529214475047567450) (lf 51133264076821) (lf 51133264076821)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 1053928081825529884) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 954863184614424630) (lf 12416630936) (lf 12416630936)) (node (lf 6241755165) (lf 7305586267904576503816) (lf 6241755165) (lf 6241755165)) (node (lf 3506491) (lf 1044926383752790048) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 8634031075386093895708) (lf 10805829783) (lf 10805829783)) (node (lf 125358554316994) (lf 13422362688) (lf 125358554316994) (lf 125358554316994)) (node (lf 8781695141208057757862) (lf 1044957168468213768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441003) (lf 999900283486847014) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 90117) (lf 3260783) (lf 8191210143922015158310) (lf 90117)) (node (lf 14966579355) (lf 1035913683047989276) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 13690830912) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608659657) (lf 6124985642184786214924) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112161729937549) (lf 918828887084204043) (lf 7969903271426765963326) (lf 112161729937549)) (node (lf 100617059360931) (lf 1053958868151468072) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 13690912844) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 1946329107) (lf 983051) (lf 1946329107) (lf 1946329107)) (node (lf 35737416605713) (lf 954857684774584364) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531274456747122708) (lf 1035947769519194202) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 3178773) (lf 7969786155846221561878) (lf 3178773) (lf 3178773))) (node (node (lf 119309428072601) (lf 7379472334386467536924) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104751532957909018) (lf 8412697182392592056374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418639) (lf 6125012661583527231496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326271) (lf 891813892027105312) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597587) (lf 3506553) (lf 972878686393663536) (lf 1597587)) (node (lf 725166411895472272) (lf 1053928082765594652) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1646665) (lf 128649974693952) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 6125012663782550487052) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 900822184887795723) (lf 1044953874094030918) (lf 1302663)) (node (lf 15772016813) (lf 125352379449384) (lf 15772016813) (lf 15772016813)) (node (lf 6375989323) (lf 1035940072937799756) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 1044926382947483668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1053925882802274328) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 981879285223211052) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1053967665586847844) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 1044943975268007958) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 100066027552796) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 981886979388473402) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 7305649318299359805448) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 8191327234213792120864) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 3539327) (lf 8781623053369664536624) (lf 1368199)) (node (lf 15235080355) (lf 100064014286888) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 126451891093568) (lf 119310502125705) (lf 119310502125705)) (node (lf 110621361574202983892762670) (lf 7010501415318493364236) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436088337) (lf 9060679744) (lf 5436088337) (lf 5436088337)) (node (lf 59926403915789) (lf 102266124582956) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 14228062292) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902398014) (lf 8191246162823429537812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 711652314142883974) (lf 7527172385566955733016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437260579116744491030) (lf 7822257256844736544822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564262040) (lf 6124949611188743929864) (lf 14564262040) (lf 14564262040)) (node (lf 3309863) (lf 7305649328194964455450) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 954848888547180572) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8043735281518988918842) (lf 1597507) (lf 1597507)) (node (lf 127558718603428) (lf 7969786148149640167432) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490133) (lf 936849888569327652) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900803498022609030) (lf 10470088732) (lf 127556906319946) (lf 900803498022609030)) (node (lf 15302172834) (lf 8053588008) (lf 15302172834) (lf 15302172834)) (node (lf 99740291233317385788735498) (lf 125357748158536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638077617) (lf 7674737324360576057356) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422724115) (lf 119855827861590) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1035953265466703958) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1044919786011836438) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929301) (lf 10201579544) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 7453151213295266594824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 6125057710773940551712) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 15369576643) (lf 128655343566906) (lf 15369576643) (lf 15369576643)) (node (lf 135805324288199) (lf 7674737322161552801800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 1044957170347261988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 7969885243834116915238) (lf 548871)) (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 112158239719488) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 11543085063) (lf 8191327250706466537534) (lf 647185)) (node (lf 1035923583015338118) (lf 125351037157416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 8412697194487219961932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 135255098540210) (lf 8781343814799604269076) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704458261) (lf 702645107438092312) (lf 5704458261) (lf 5704458261)) (node (lf 11215908654132681310224) (lf 8634031084182186917932) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 118761551708308) (lf 126459138850916) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293461) (lf 909828289865531414) (lf 3293461) (lf 3293461))) (node (node (lf 7969822190145161576596) (lf 8043555121041219354652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325083) (lf 128655075131446) (lf 12819325083) (lf 12819325083)) (node (lf 122610177917086) (lf 6125039683181291503624) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 127555698163744) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 7305766433879904206896) (lf 1409359877)) (node (lf 88521156264080) (lf 94562295316520) (lf 88521156264080) (lf 88521156264080)) (node (lf 48933703852041) (lf 1035947767908483136) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 7969687071156861091852) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 981886979388424203) (lf 8191291228506517274698) (lf 1695903)) (node (lf 12550791331) (lf 128650914381864) (lf 12550791331) (lf 12550791331)) (node (lf 7449862223) (lf 14227783764) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1044931880505704468) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 11543707692) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 972852294557827080) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440925) (lf 8191291199919214952470) (lf 3440925) (lf 3440925))) (node (node (lf 120407194820755) (lf 819740902544556060) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 102262634971194) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 6494001586253917896712) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 828753601907441700) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209157) (lf 9060401163) (lf 936853188446388286) (lf 40133852209157)) (node (lf 2751766563) (lf 102260353220648) (lf 2751766563) (lf 2751766563)) (node (lf 14027399305) (lf 918844280918343752) (lf 14027399305) (lf 14027399305)) (node (lf 16040911055) (lf 828753600296828940) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 11068532859376786243596) (lf 837764097147093036) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010252492816) (lf 1035944470581657684) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195139) (lf 1044946174157078548) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 8412553067204515938358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189259) (lf 7453115184498247565320) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522857) (lf 7305658335394219212826) (lf 3522857) (lf 3522857))) (node (node (lf 10478164980977407000588) (lf 1026906483658850332) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5570650179) (lf 12482953274) (lf 5570650179) (lf 5570650179)) (node (lf 56631493189671) (lf 909828288926007304) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 1071957877390688292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 102258474024971) (lf 1071971072872398928) (lf 1155085)) (node (lf 56627600613411) (lf 1053952271081603112) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410282221763) (lf 13422805064) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 7969930265536739541004) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 126452293746774) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 1044923084546768918) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394327) (lf 85766202261532) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 1044916486537379848) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 7305649331493499338784) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 918820093944234012) (lf 2080595991) (lf 2080595991)) (node (lf 14295867593) (lf 1035930176930496570) (lf 14295867593) (lf 14295867593)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 7969786164642314584102) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 8191291208715307974694) (lf 286739)) (node (lf 35736342732817) (lf 126454307012636) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768159698950) (lf 14227767360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000642732130) (lf 8191020978444014092300) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 385055) (lf 837769590141796363) (lf 7674755370644922777670) (lf 385055)) (node (lf 26940786663461) (lf 1053962166686400552) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432077) (lf 126457528238156) (lf 14027432077) (lf 14027432077)) (node (lf 8121147479) (lf 1044923084412551188) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 128658296356966) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 127555698081814) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8633850931400998748188) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1026920779055136822) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1044939577892519968) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 7674737344151785357360) (lf 2483200005)) (node (lf 3422871587) (lf 1035922479140667432) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 15301640256) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833871) (lf 6493974566855176880140) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 1053944574500093963) (lf 8191327260602071187536) (lf 1140957193)) (node (lf 102266259734690) (lf 819749694476828716) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040730831) (lf 116556688965716) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 972878684514615316) (lf 1007707) (lf 1007707))) (node (node (lf 84023517438318590189256710) (lf 774702706844860440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 20669939748) (lf 1026915281496997932) (lf 20669939748) (lf 20669939748)) (node (lf 66526426865689) (lf 101166210834470) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 1044957169407737878) (lf 3277089) (lf 3277089))) (node (node (lf 981871590655615122) (lf 837755298369716252) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015844126878) (lf 8633977048683239768122) (lf 105015844126878) (lf 105015844126878)) (node (lf 59930162520101) (lf 7453232278088559411208) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211601) (lf 1044926384021225508) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944112152) (lf 1071961177267748926) (lf 79791760533807327459983364)) (node (lf 55528357437477) (lf 102262634922024) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013001) (lf 8633995070778330677320) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958121) (lf 7305703363693911605260) (lf 1958121) (lf 1958121))) (node (node (lf 14026940553) (lf 13691314252) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 94563771875372) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 14630469718) (lf 14027432137) (lf 14027432137)) (node (lf 3318163) (lf 8191327227616722354196) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 954846692342661144) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 1044912088490803208) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522861) (lf 972878684917268506) (lf 3522861) (lf 3522861))) (node (node (lf 86322065875085) (lf 85770363207708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1859779) (lf 119859250413626) (lf 1859779) (lf 1859779)) (node (lf 13208400242012121219110) (lf 127555697967112) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 7969885242734605287460) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017446539126980612) (lf 9060401192) (lf 127558248497246) (lf 81000834017446539126980612)) (node (lf 30239724199971) (lf 13690830888) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509461699) (lf 109959619477576) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007699) (lf 1044953870201716748) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 7822338316140471222316) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 128657491050586) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293453) (lf 7969732112650693017622) (lf 3293453) (lf 3293453))) (node (node (lf 88520954912905) (lf 981870486713860124) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 6124994647185017716744) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 828753601639006240) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 116561924391106) (lf 102263038083130) (lf 116561924391106) (lf 116561924391106)) (node (lf 131407143297191) (lf 8191327221019652587528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 8781623047872106397734) (lf 1204359)) (node (lf 10625612834976808763408) (lf 8634103132980131954716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486430125394151096454) (lf 116556286296128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 7674521151578461880332) (lf 16040943843) (lf 16040943843))) (node (node (lf 1187975) (lf 12214919222) (lf 8781560015069509140550) (lf 1187975)) (node (lf 1333091880732508196) (lf 15435874344) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465223) (lf 8634103159368411021388) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 7674584206371291693076) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848893111279762) (lf 954846689523728408) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 417811) (lf 8412697176895033917484) (lf 417811) (lf 417811)) (node (lf 65426780905495) (lf 15704506474) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522841) (lf 7453376400973216923670) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 819740898383806492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 900822184887844922) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459523) (lf 1044923083607244808) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 7674755349754201849888) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3383707) (lf 7969930285327948841008) (lf 319495)) (node (lf 12013838499) (lf 837769590141796392) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013063) (lf 1032256) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438291503) (lf 7674566187574735667212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731785) (lf 112155286831115) (lf 1044957173836922968) (lf 2214731785)) (node (lf 128655344124066) (lf 837764092986343468) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972615) (lf 981901275455766612) (lf 14966972615) (lf 14966972615)) (node (lf 208915397443676) (lf 7969849205141493235732) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 87421443301523) (lf 83568655597592) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 1053936879261270060) (lf 1499191) (lf 1499191)) (node (lf 14564360392) (lf 5460866824533992112136) (lf 14564360392) (lf 14564360392)) (node (lf 3309861) (lf 7305631313796454940698) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236565) (lf 837755300651417628) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 112162668904506) (lf 175926223028272) (lf 175926223028272)) (node (lf 195720318328868) (lf 1044926382142177288) (lf 195720318328868) (lf 195720318328868)) (node (lf 3375445) (lf 7969786163542802956324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 83572548509830) (lf 774704900767711243) (lf 127556637884486) (lf 83572548509830)) (node (lf 88255274378863047984037892) (lf 119852807749672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 954873080219074632) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 936849886958714892) (lf 1958065) (lf 1958065))) (node (node (lf 7674638256168252833928) (lf 981901273039798283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 1035922479140831276) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 15435874390) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233365) (lf 125354526933016) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 981884780365217846) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 6124985639985762959368) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309873) (lf 7453376403172240179226) (lf 3309873) (lf 3309873))) (node (node (lf 87971467575436) (lf 109961632350236) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 981886981401952314) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 7969849198544423469064) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 1044949473765752868) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112711552868493) (lf 819749693805658123) (lf 7674737351848366751806) (lf 112711552868493)) (node (lf 88859811084653856798556166) (lf 112158642372648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576194228418) (lf 8634031101774372962380) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 679987) (lf 828744804740546580) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 8412634126500250615852) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531274456747122770) (lf 8634103167064992415834) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 85769960357916) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416630936) (lf 954863185017077814) (lf 12416630936) (lf 12416630936)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7305703374689027883040) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 954848890963263516) (lf 12819112095) (lf 12819112095)) (node (lf 125358554317000) (lf 109959619084352) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076843046387410583718) (lf 5534689831825006821388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457387) (lf 127555698212902) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1044939578295173158) (lf 155653)) (node (lf 12819095703) (lf 1053928081825906716) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1026932871938015296) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257865) (lf 6493920523659648335884) (lf 15638257865) (lf 15638257865))) (node (node (lf 112161730035853) (lf 954857684640038923) (lf 7969930293024530235454) (lf 112161730035853)) (node (lf 127005875298467) (lf 116556286296104) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1026932871938097228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 5704425491) (lf 1106046) (lf 5704425491) (lf 5704425491)) (node (lf 91880723694654925561987088) (lf 116559775957036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368595) (lf 1053962167626055770) (lf 14564368595) (lf 14564368595)) (node (lf 3195157) (lf 1044931880639922198) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007049) (lf 7527046286976412385308) (lf 119309428007049) (lf 119309428007049)) (node (lf 1414197357364863002) (lf 981884782781349942) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12913148743045081579550) (lf 7305604282303086018568) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 936849888300892192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3539321) (lf 999900284157935664) (lf 1597603)) (node (lf 88521290514584) (lf 1053928083168247836) (lf 88521290514584) (lf 88521290514584)) (node (lf 48933703852103) (lf 8456421440) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 828747003226963980) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433735) (lf 918836583665713163) (lf 8781623065464292442182) (lf 1433735)) (node (lf 12550774947) (lf 125352782102568) (lf 12550774947) (lf 12550774947)) (node (lf 7449731147) (lf 1053954471044661324) (lf 7449731147) (lf 7449731147)) (node (lf 16577773750) (lf 828759098391920660) (lf 16577773750) (lf 16577773750))) (node (node (lf 30238247673875) (lf 83570937102360) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 125355869110316) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 125352782266468) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 8412535038512355262492) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 12482773050) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789603) (lf 7674584199774221926408) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1044953871543894048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 83571943604235) (lf 1044957171152568368) (lf 1630343)) (node (lf 1466531) (lf 102258876825640) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 126452293746752) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943847) (lf 7453223273088327909388) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 8486340038001930223660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 14228111444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544365527102) (lf 1044943975133790228) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 819738705199775878) (lf 109961363914776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 837769592020877366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 6493884492663606050824) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326247) (lf 7453223280784909303834) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521685) (lf 85767678853148) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033746499) (lf 116560715481146) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1044931879700398088) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 972878685588357156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106507) (lf 1035913685262712860) (lf 972891881070067792) (lf 106507)) (node (lf 15302230181) (lf 8456241192) (lf 15302230181) (lf 15302230181)) (node (lf 113813212455107) (lf 126457259802696) (lf 113813212455107) (lf 113813212455107)) (node (lf 1712305) (lf 7969885229540465754124) (lf 1712305) (lf 1712305))) (node (node (lf 5570207763) (lf 1106006) (lf 5570207763) (lf 5570207763)) (node (lf 1450159) (lf 7822320301741961707564) (lf 1450159) (lf 1450159)) (node (lf 5839151171) (lf 1053967664244621398) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 828750302432985110) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 1053925884144992280) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 8486403093894271664182) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 7674512142180183867400) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 6493992592248802672672) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 918820091662532636) (lf 2214846487) (lf 2214846487)) (node (lf 14295867587) (lf 12483231802) (lf 14295867587) (lf 14295867587)) (node (lf 135805324288167) (lf 7969885227341442498568) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342687) (lf 828759099599880230) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 1044943976341749798) (lf 155659)) (node (lf 35736342749213) (lf 8412697168098940895260) (lf 35736342749213) (lf 35736342749213)) (node (lf 98530627489893313900199942) (lf 112158642372672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 7453151215494289850380) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253963) (lf 11543085067) (lf 1044953873557159998) (lf 253963)) (node (lf 1035927981061849222) (lf 128649974693928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432139) (lf 8486484170782192386124) (lf 14027432139) (lf 14027432139)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 702645109048705048) (lf 5704491029) (lf 5704491029)) (node (lf 11879702701) (lf 954857687056285740) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 128658162139236) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391))) (node (node (lf 7969822186296669536392) (lf 94568469331996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824091) (lf 12214796342) (lf 12550824091) (lf 12550824091)) (node (lf 14967062686) (lf 6493974564656153624584) (lf 14967062686) (lf 14967062686)) (node (lf 3522881) (lf 1071957877122252832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 7969849220534656024624) (lf 2483101701)) (node (lf 1335331) (lf 900814488306286632) (lf 1335331) (lf 1335331)) (node (lf 1477229061658452038) (lf 1053962166686400576) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7315497005) (lf 8781343810401557757964) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695919) (lf 12482723847) (lf 1044949476315889738) (lf 1695919)) (node (lf 15772016803) (lf 128651317035048) (lf 15772016803) (lf 15772016803)) (node (lf 14027448523) (lf 1026937269984608340) (lf 14027448523) (lf 14027448523)) (node (lf 25233924184) (lf 855785094202769428) (lf 25233924184) (lf 25233924184))) (node (node (lf 47832446984211) (lf 774702704563159064) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 11543756844) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 666609718919331852) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 1044949472826228758) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 837755296893321244) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 102263037624378) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 828753600028393480) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 7305658340891777351716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926016521) (lf 1105931) (lf 972881985465417790) (lf 40134926016521)) (node (lf 3020202019) (lf 981886979388424232) (lf 3020202019) (lf 3020202019)) (node (lf 15638143177) (lf 8043699260418551283784) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 7305658327697637818380) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1053952273028038728) (lf 14026940557) (lf 14026940557)) (node (lf 11879686309) (lf 900814488306450476) (lf 11879686309) (lf 11879686309)) (node (lf 114912858317001) (lf 1035944470984310868) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227907) (lf 7969930269934786052116) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 8412670144302153367576) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 7674476113383164837896) (lf 52233044189211) (lf 52233044189211)) (node (lf 3391789) (lf 7305703371390492999706) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875768844) (lf 1035913683047809052) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630403) (lf 1026922976333447226) (lf 1630403) (lf 1630403)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 7305766427282834440228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 42334217805837) (lf 109960223064104) (lf 999917876880851032) (lf 42334217805837)) (node (lf 30239724216359) (lf 109959216431144) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 8634103157169387765832) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 8191291194421656813580) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 14630469643) (lf 10134659219) (lf 10134659219)) (node (lf 1433767) (lf 8486403088396713525292) (lf 1433767) (lf 1433767)) (node (lf 14295916691) (lf 8456699990) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 828752501456273430) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 918820090991149084) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 8781316786604770230280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 7674584212968361459744) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 918820094346887196) (lf 4228112411) (lf 4228112411)) (node (lf 15369609417) (lf 1035930177333149754) (lf 15369609417) (lf 15369609417)) (node (lf 127008828350631) (lf 1044946173351772168) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 1044931881713664038) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 1044949473899970598) (lf 548883)) (node (lf 35736342700049) (lf 128653330300956) (lf 35736342700049) (lf 35736342700049)) (node (lf 127007083520195) (lf 1026937269984591936) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355992209000642732106) (lf 1044916486805815308) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 647199) (lf 100064618348598) (lf 7969903275824812474438) (lf 647199)) (node (lf 22542605918217) (lf 119854821228584) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260748) (lf 128656551526476) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147447) (lf 8781370836397368541204) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 8486204919017992585240) (lf 117108525670547) (lf 117108525670547)) (node (lf 450611) (lf 94566053756972) (lf 450611) (lf 450611)) (node (lf 47834326425623) (lf 15436021862) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 1071957876451164182) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 774704905868115996) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1035927978309894198) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7969885240535582031904) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3506557) (lf 7969885249331675054128) (lf 1105927)) (node (lf 6644097059) (lf 1053936877918584872) (lf 6644097059) (lf 6644097059)) (node (lf 14564270279) (lf 15435874368) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833839) (lf 828750301761896460) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 102263642062906) (lf 1044953874765119568) (lf 2214731789)) (node (lf 128654538801314) (lf 7527091331768779194412) (lf 128654538801314) (lf 128654538801314)) (node (lf 13893198023) (lf 119860995244116) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 999900282278887444) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546404981246148614) (lf 100065759117336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 20669939732) (lf 1035922480349102124) (lf 20669939732) (lf 20669939732)) (node (lf 66526426767385) (lf 118759604838488) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326241) (lf 1071984264730230806) (lf 3326241) (lf 3326241))) (node (node (lf 981886983952629915) (lf 8043618171436002656284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015575691422) (lf 900822188109135930) (lf 105015575691422) (lf 105015575691422)) (node (lf 195720318328930) (lf 7674593206973476683784) (lf 195720318328930) (lf 195720318328930)) (node (lf 3244369) (lf 828759099465662500) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 83568655269899) (lf 936857586492899398) (lf 79791760605864921497911300)) (node (lf 2751766533) (lf 102263037575208) (lf 2751766533) (lf 2751766533)) (node (lf 128107132035209) (lf 8043735289215570313288) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927441) (lf 8191147079233580695564) (lf 16040927441) (lf 16040927441))) (node (node (lf 11879587985) (lf 13690830859) (lf 11879587985) (lf 11879587985)) (node (lf 96768634421388) (lf 981879282807078956) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724066449) (lf 1026940568519524438) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 1044953870738587668) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 10201251864) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505339063) (lf 918834384642506806) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961242) (lf 8781280757807751200776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178801) (lf 999900282681540634) (lf 3178801) (lf 3178801))) (node (node (lf 88521223348365) (lf 7527172387765978988572) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 1071957875511640072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391835) (lf 1044943976207532068) (lf 3391835) (lf 3391835)))) (node (node (node (lf 81000834017453136398098442) (lf 119852807553035) (lf 1071978769453793374) (lf 81000834017453136398098442)) (node (lf 56628540137507) (lf 1026932871938015272) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 116561923440716) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007667) (lf 8781623033578455236620) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 15301640203) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 918828887755554860) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 14630715482) (lf 1744981) (lf 1744981)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 101715631349909) (lf 10469310492) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416630936) (lf 8412670160794827784246) (lf 12416630936) (lf 12416630936)) (node (lf 6241820749) (lf 6493929528659879837704) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 7305658338692754096160) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 8412670146501176623132) (lf 6375858207) (lf 6375858207)) (node (lf 125358017413314) (lf 918844280247222336) (lf 125358017413314) (lf 125358017413314)) (node (lf 9076870068535266394310) (lf 1044953869933281288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359083) (lf 936849888703545382) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1044957170481479718) (lf 1335431)) (node (lf 88521357631641) (lf 1026906485001322524) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035937878814244998) (lf 116556688949312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 7969669056758351577100) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302673) (lf 100064618856502) (lf 7969930297422576746566) (lf 1302673)) (node (lf 1333091880732491784) (lf 15704342568) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6376005711) (lf 1026932873280389196) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558434312338) (lf 83568655400984) (lf 116558434312338) (lf 116558434312338)) (node (lf 3959873587) (lf 8486484153190006341676) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1032312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 7674737329858134196246) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 7527091322972686172188) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 918836583665762362) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459491) (lf 8781370829800298774536) (lf 7181459491) (lf 7181459491)) (node (lf 3408201) (lf 1044946174962384928) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 3408255) (lf 1044949474571059248) (lf 581639)) (node (lf 15235063971) (lf 100059853537320) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 1035953265466703936) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503516619794991923246) (lf 7969714092754625363980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 116553870213131) (lf 8781650096957661364312) (lf 3288473609)) (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 125358553464916) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 7453376399873705295892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615582834835) (lf 10201071640) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680279) (lf 94566456688684) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311240331416) (lf 5534653800828964536328) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162407) (lf 7453205266386399789082) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 837755301054070812) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 918836586618650682) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241507) (lf 828759097586614280) (lf 15638241507) (lf 15638241507)) (node (lf 3391829) (lf 1044931881579446308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900803498022609030) (lf 837755296490422283) (lf 936859785516154954) (lf 900803498022609030)) (node (lf 125905692565667) (lf 524328) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 954873080621727816) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040730801) (lf 972878683977744396) (lf 16040730801) (lf 16040730801))) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1053936877918748716) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 15704342614) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 126454038577176) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 12214337590) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 6493920521460625080328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 7674737332057157451802) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 8486403079600620503068) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 981886981804605498) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 8191210127429340741640) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162463) (lf 8191327236412815376420) (lf 3162463) (lf 3162463)))) (node (node (node (lf 112711552966797) (lf 837764092583575563) (lf 7969885257028256448574) (lf 112711552966797)) (node (lf 88859811120682653817520134) (lf 116554004594728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398221003) (lf 954875279242330188) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13651140118577370775602) (lf 7305586274501646270484) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 8633995055385167888428) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 1026940569861783642) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3260687) (lf 1044926383081701398) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007061) (lf 85770363011100) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515672) (lf 12214517814) (lf 1515672) (lf 1515672)) (node (lf 69825364451415) (lf 7969669054559328321544) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 7674638256163890004000) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 954848891365916700) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 954875276826345536) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 5682263784414951669772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506539) (lf 1071957877524906022) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 7453376409769309945894) (lf 286725)) (node (lf 14966579351) (lf 85769960734748) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 1035940071326974016) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 828743704692031500) (lf 15638241481) (lf 15638241481))) (node (node (lf 253969) (lf 94563771711499) (lf 8191291221909447508030) (lf 253969)) (node (lf 127005875364007) (lf 116556688949288) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 1053954470104973388) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859763) (lf 7969687075554907602964) (lf 1859763) (lf 1859763))) (node (node (lf 1946361877) (lf 1032203) (lf 1946361877) (lf 1946361877)) (node (lf 11215841098488869093392) (lf 8412670155297269645356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916693) (lf 1053962168028708954) (lf 14295916693) (lf 14295916693)) (node (lf 3227925) (lf 855785094336987158) (lf 3227925) (lf 3227925))) (node (node (lf 6789122479188201341064) (lf 7822194192156302082076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1414197357163462682) (lf 125356540198966) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12913288357382577569822) (lf 7453178234893030866952) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375425) (lf 972878685319921696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106663500726406) (lf 3187075) (lf 127555698294832) (lf 106663500726406)) (node (lf 88521290514576) (lf 85770363666460) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453641) (lf 14630469696) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 7305604284502109274124) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 954865381221548043) (lf 1044957172628963398) (lf 1695879)) (node (lf 15772000419) (lf 126451891093544) (lf 15772000419) (lf 15772000419)) (node (lf 6375989319) (lf 1053954471447314508) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 7305703368091958116372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238650343447) (lf 83571339755544) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 126452293894246) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 1044946174291296278) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 8486322014807327686684) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 1035930175722225722) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 7969732104954111623176) (lf 15772475619) (lf 15772475619)) (node (lf 3293515) (lf 8781623044573571514400) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 9060024331) (lf 891817192172601406) (lf 1122313)) (node (lf 1859747) (lf 918836583665713192) (lf 1859747) (lf 1859747)) (node (lf 14564335817) (lf 128650914381888) (lf 14564335817) (lf 14564335817)) (node (lf 16040943823) (lf 7674584201973245181964) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 981894678989979720) (lf 9731940489) (lf 9731940489)) (node (lf 1351139265060642852) (lf 8633913990591875072044) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12396576851988690042896) (lf 8634103163766457532500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 8781541973183208931348) (lf 3162371) (lf 3162371))) (node (node (lf 819742003801809030) (lf 918817892639277080) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 828739306377019400) (lf 1794139) (lf 1794139)) (node (lf 3375401) (lf 7969732114849716273178) (lf 3375401) (lf 3375401))) (node (node (lf 51129505521677) (lf 981870486714056732) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570617411) (lf 8634031091878768312378) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 855785093397463048) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 999900283352629284) (lf 3359063) (lf 3359063)))) (node (node (node (lf 221195) (lf 94560953106443) (lf 999913478834339920) (lf 221195)) (node (lf 1368103) (lf 918844280247222312) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 128656283091016) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857454665904) (lf 1044943974596919308) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1812127763) (lf 9060679766) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 900814489246040108) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 125352782102614) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 7305631311597431685142) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 774704900767809564) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 900819989488533558) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 7969660047360073564168) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 828752502127362080) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 15369609411) (lf 12483280954) (lf 15369609411) (lf 15369609411)) (node (lf 128108608413863) (lf 8191246156226359771144) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7674755353052736733222) (lf 286731)) (node (lf 35736342749209) (lf 8634058096983858167836) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 116554004594752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 7674512144379207122956) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 1026915279751708683) (lf 1044957172092092478) (lf 385035)) (node (lf 1035927981531652230) (lf 8053768232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 8634058123372137234508) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 7305631310497920057364) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 7379400274593406222360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 954857687458938924) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 15301804132) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543))) (node (node (lf 7969822190145161576584) (lf 8412490002516081475612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 12214845494) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 828750301493461000) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 7305766425083811184672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1044939578966261808) (lf 1409392645)) (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061188665352) (lf 119854821228608) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1957999) (lf 6051252709085342334988) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318982) (lf 12482723851) (lf 8191327257303536304202) (lf 927837191354318982)) (node (lf 15772115119) (lf 8456699944) (lf 15772115119) (lf 15772115119)) (node (lf 14027448519) (lf 1053958868151484500) (lf 14027448519) (lf 14027448519)) (node (lf 1040507) (lf 891813891221798932) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 94568200896536) (lf 47832447049751) (lf 47832447049751)) (node (lf 837769598262853778) (lf 8634103141776224976940) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 101164466003980) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 1044953870872805398) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 7527109337371195686940) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192430) (lf 7527172404258653405242) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442787) (lf 7010510420318724866056) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 7674593222366639472676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926082057) (lf 702645113813434392) (lf 999903583229689918) (lf 40134926082057)) (node (lf 6778298403) (lf 12482723880) (lf 6778298403) (lf 6778298403)) (node (lf 14564270217) (lf 112163608428616) (lf 14564270217) (lf 14564270217)) (node (lf 131407411994831) (lf 7674593209172499939340) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 109960223457352) (lf 10805715081) (lf 10805715081)) (node (lf 11879686285) (lf 918828887084367916) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 1053958869493825620) (lf 14027448525) (lf 14027448525)) (node (lf 3252619) (lf 1044949472692011028) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 8486457120597125791768) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 8633913996089433210934) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905995) (lf 7969624018563054534664) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440941) (lf 7453277323980437848090) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 1053928081825726492) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663171) (lf 102262635151418) (lf 1663171) (lf 1663171)) (node (lf 65427854647335) (lf 972878683709308936) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178841) (lf 7969849213937586257956) (lf 3178841) (lf 3178841)))) (node (node (node (lf 80999653353768227677749252) (lf 112155286634507) (lf 127557845844056) (lf 80999653353768227677749252)) (node (lf 56628003282983) (lf 954875276826345512) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314784459) (lf 1026930674257133640) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 1044949472155140108) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 8633977040986658373676) (lf 1564847) (lf 1564847)) (node (lf 14698569923) (lf 125358956118106) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 954848888546983964) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 5903633718300100444168) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 7969732118148251156512) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 954848888681562140) (lf 6375596059) (lf 6375596059)) (node (lf 15369674953) (lf 1053944575440011322) (lf 15369674953) (lf 15369674953)) (node (lf 135805726941383) (lf 8191291192222633558024) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 855785095410728998) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8191327237512327004198) (lf 548899)) (node (lf 87045020344130017658339344) (lf 10469965852) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007486189767) (lf 1035944469373550656) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355992207901063921738) (lf 8781316788803793485836) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 647215) (lf 900819990092513334) (lf 8191264204709729747014) (lf 647215)) (node (lf 26940786663433) (lf 119855223881768) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 13691191372) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 828752501322055700) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525703317) (lf 702645112806801432) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 94566456410156) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 15436071014) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 7969849206241004863510) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 774704906270769180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 1053942376819408950) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 7674566185375712411656) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 8191246169420499304480) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3539325) (lf 1044943977012838448) (lf 73735)) (node (lf 11208532131) (lf 94566053412904) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 15704342592) (lf 15638012103) (lf 15638012103)) (node (lf 69826438324303) (lf 7305631306099873546252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 102263037575179) (lf 8781623070961850581072) (lf 3288473613)) (node (lf 128655344124076) (lf 100067101294636) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972619) (lf 8412697198885266473044) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 127555698065428) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546408279848181766) (lf 102264782405656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328146415636) (lf 1035922480751755308) (lf 169328146415636) (lf 169328146415636)) (node (lf 12691760790363645214744) (lf 972886379418288198) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 6051252716781923729434) (lf 3178789) (lf 3178789))) (node (node (lf 981886983952621714) (lf 102265050841116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 860289795624386718) (lf 900822188511789114) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603340847750594596) (lf 7969741112153366380552) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260753) (lf 7305703376888051138596) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014209030) (lf 10201653272) (lf 972886383511928902) (lf 79791760605869320014209030)) (node (lf 6778331173) (lf 112155286831144) (lf 6778331173) (lf 6778331173)) (node (lf 128107668906121) (lf 116561655005256) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927409) (lf 1044931879968833548) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027071633) (lf 1026932871938015243) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 11543248940) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 119855223881814) (lf 14027432081) (lf 14027432081)) (node (lf 3449251) (lf 1044957169273520148) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 1026904284635775000) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 954863182198341686) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 5534689829625983565832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211569) (lf 127555698114586) (lf 3211569) (lf 3211569))) (node (node (lf 720662262378037388) (lf 900805693153017884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 8486484160886587736122) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7305766411889671651336) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440987) (lf 7969903257133114802212) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293082253) (lf 1105960) (lf 130857454469230) (lf 95118293082253)) (node (lf 56628540203047) (lf 1053954470104891432) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 8412670172889455689804) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 1044957168736649228) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 8043699245025388494892) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 14630764634) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394325) (lf 1026906483658653724) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515702) (lf 8486457137089800208438) (lf 1515702) (lf 1515702)) (node (lf 6241820701) (lf 828744803935240200) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 7674593220167616217120) (lf 3473723) (lf 3473723))) (node (node (lf 10805829787) (lf 8486457122796149047324) (lf 10805829787) (lf 10805829787)) (node (lf 125358554284226) (lf 954873077803057216) (lf 125358554284226) (lf 125358554284226)) (node (lf 9076870068535266394278) (lf 8781623031379431981064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391851) (lf 972878685722574886) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 855785096081817648) (lf 1597575)) (node (lf 88521223381137) (lf 1026906485403975708) (lf 88521223381137) (lf 88521223381137)) (node (lf 1035941177416278150) (lf 704576) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772442827) (lf 1044917586317459468) (lf 15772442827) (lf 15772442827))) (node (node (lf 1433745) (lf 102263641604154) (lf 1044949476047454278) (lf 1433745)) (node (lf 11745468579) (lf 983080) (lf 11745468579) (lf 11745468579)) (node (lf 7449747535) (lf 8634112166567665778764) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747794) (lf 10200875032) (lf 116558702747794) (lf 116558702747794)) (node (lf 3691405331) (lf 8634058105779951190060) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 1035953266674679908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 7969885235038023893014) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 7822239228152575868956) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 954865381221597242) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 7969930276531855818784) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 3441023) (lf 8191327243009885143088) (lf 1122439)) (node (lf 1368227) (lf 12214255656) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 1053967664244621376) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 1044923083875680268) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5435957257) (lf 1105984) (lf 1071984269159415896) (lf 5435957257)) (node (lf 26941055082509) (lf 7822257251347178405932) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 126458065109076) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529118) (lf 7674737328758622568468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615985504407) (lf 1026904284635594776) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 7379535399074901999670) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564360344) (lf 5682227753418909384712) (lf 14564360344) (lf 14564360344)) (node (lf 3227943) (lf 7969714100451206758426) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 900805692213428252) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 918836587021303866) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789605) (lf 7305703361494888349704) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 855785095276511268) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576454) (lf 954848888546885643) (lf 972888582535184458) (lf 109960827576454)) (node (lf 11544076450) (lf 125351036977192) (lf 11544076450) (lf 11544076450)) (node (lf 99739700883462732043010058) (lf 13422477384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908945) (lf 127555697999884) (lf 1908945) (lf 1908945))) (node (node (lf 1543675923) (lf 1026937269984591883) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 94566053576748) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 983126) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7453178242589612261398) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 128653061865496) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 1035927976698970166) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 828743704423596040) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 1044943975536443418) (lf 3391797) (lf 3391797))) (node (node (lf 87971467526284) (lf 8633977032190565351452) (lf 87971467526284) (lf 87971467526284)) (node (lf 13758963907) (lf 125356808634426) (lf 13758963907) (lf 13758963907)) (node (lf 131407277777095) (lf 1044939576281907208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211615) (lf 1044953871812329508) (lf 3211615) (lf 3211615)))) (node (node (node (lf 94568470151309) (lf 900814492534374444) (lf 8191246185913173721150) (lf 94568470151309)) (node (lf 88859811120685952419553286) (lf 14227767336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173263995074) (lf 954875279644983372) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 983047) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 918828890037256236) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522515988) (lf 1026940570264436826) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349897) (lf 6862963500321660567580) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 100064014549046) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 1044917586049024008) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 1044931881311010848) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 981870486714236956) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 112155958018112) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 7305766428382346068006) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p40175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0404c43a78d7a0e9a29ec5090a7948e601b8153026548de3008262a46b1b8c3da46cf806e1b3a8c9c6f70131203e8c9827a8e8720bc407867c8de71bcc3a15233806e0a540168050a4631b8c3ac522f8926136a916c15301760a5c16c91a086170ee418551cf8d7a19028d0c037239e1f8c3a182790026001c8d051cf806e1b9c38a91cea37f46fc13f51a9803202648d486caa45703b4915414580820512915c041040e050a3cdc7850f351cf639e8098a4530b44913c23904bd1be637c8098a1fb026426590fd0ded489690283c0a447032c1885221a3c6085a8dac2372369487e0ba837ca43b00dc059806f00a6486e37186eea30f010c8c352198402485e17483b2a42b0c041e05213872a0eea908c1f303e245ec1c1920f907a1dce4178772a41b1c44398520b8f721e1437a4419808a12bc1e684188de71f8c379520981960b4c188520781960b4c03f5205903a1e2a901c2e70511480635491ff8d76206c417882c8e93202c3a451fd808203b40a251fb89c214cc2b7917e8db31b643e1518785ce461a8fcc68f0d5147de41e87d5905e1f528b2c62f0bed1dc68b28770903b207c40e51f58dfe02623dec82f0f7947ce0a68334a3e30c5c19a51ef877645a68b48770a3db0c5c19943b784020eda8f5c31d073e0e0a8dec0c9237920e641d883922f547a618b83830ee220ec40c86a8a3cf033c0b3805aa3cb031c03f51db862e476a3a0c03b0dfa1d0404c863905011cfe40b873ea3c71cc4371c8170dc5470e01d8297238547860a98216a3bf00e404c91c5027147760628098a3b70ccc8ae8382a3b320ec3b851d781ae08a28eac3330eaf45e435446ed8dda1d5c18351c3805601428c6c8290dd943be8c683068dbb19f435d90ef10191b0e36e86c2a37f470c39f473d8dee209c37546d5816e0afc18346d38f36026436a87008d931cf43a186c90da61b7c3cc91be8f2b1bec04c46cf81321bdc37d86c90d9e1b7c3ca91bfa37e01528e9c8170f2947461e285170825473e028800502614736037830523971bb43abc8290ead472625680aea38f471404c51c1a3820262388c8170e21471638891c3902e1bea8e0c6fd224e04c2184c0990dfe0c243adc6d30eb546fe004840ea37b075403f470d904e1c328ddc14b00b546e601c802d0176054c8dbc051231702648c586dea36b0bcc021835105111c8e4028722a367095c66c519da33a1cf28d8c1eb026146be413873ca35b00fc02d471f90521c7a8d5c23905751e464138790a35320a437c5199a3321bfa8d3c099234b1bdc36491a38e5a0862389c713100a1d028d0c13100a2467e386919d904e1b7a8cdc72f0e0b20a4382519984f2465e3698742a32b20f43fbc82f0fed464e3a180990da61bfa8c8c2ef056d463e07a81b6a31b02643aa918b904e1bda8c4c04305e6461e11b828880c300fc03051858d1e1b048c1d0d90d4d436e02283cd083920ae012825e8dbb20e436e876f90561aea1d8c68f21b50ebe1d880a9075d1b6e36d876ea2bb45743b842438482090c345518184ce0d128bfc4fd0d571f0c35586d98db2208a8bec6910d4d45ee3479160a2ab45543b8517990361d7e417875e8daf207436b878b077545de17c83baa2eb1b243d884c6a2e7035c11351718d3a45be203851ca2db08241d980ad0b2145ae88e8026a2d31b743c351678d361b0a8b2c6dd0f0e0ef23b4c83b0ed1458e10f811703b1458635786c28ec31d841de86d70f15457e41c915d90761d728adc335223f1aec88f8760a2b304ac1a34811902219f23dfc81f0f7d1c6636c8718a2af1f6c3f38778a2ab20ec40c515381aa0c423e3c83b0f8d45461c7832b05691cae395914f903e1d828a6c24705e20ad28a5c12b0a3d452617782b2a28f0bb415a51458d360e6c1a251438a4a450626f84faa27f008c1f9513d871e08e489dc2ef056944e601f80d100b544de01f845700c143ee1ea90faa26b12d41ea8480a2670c1c39e88270ea944c604e80a10b151df6413877ca25f10946f4512d808a106202ec03f019e05cc02e512b80120014000849b084a1444206813322531e5c893c8050e2544962ec85e30d15448e0538026a2431aec3f5911f903e20c288ec23b047a1a2a88dc045096a106288cc4b70901445e25f80aea22b03cc279511383fa162a888c4990991443e011811ea21b033c0fc81670445442e067803f02fe016a884c0cf007e0604227805ca20f05dc2a247dd904e1f72882c16301da046a115c09b0146089a112c22b013a089222ac03f08aa017a881c0a9044d440601f80d100bd43fe01f845100bd43f641387b0a1f712d423c422183fa088287ac3cf21e91636257804508660f3420d45898b1a02ac2c450f9807e034c225805ea1ef00fc069844b00b943d624684ad08f110fe257843f083143ce35d83bb105a20bc3c450f18ae21acc22e86250aa61f4e35d87d321df20ec41550ed85e20ada875c23f056543a635485b721cf206c3f4c82f0fd1439635985710c5a438e16390e18d761d444058832a1bf1acc2b8845d0ab1437607980fd03b1436e35486c121b3206486bc83b10714356349852f0d55434e07e81b2a1a31a5435550cf89d613b401350cd8d56432e3378332a1231ad418e83930701400e848907f0b9a400a864c23f05da0a42863cc1f0a562fe2862cb7d0a562d8a861c4070859) (ReplayFast.packedGroup 6 0x1ba1d1c2db07720e8a973c5a70c411e0616d83b923ea1e041d152e5a2ea014a971c1ff01ea06c2869c55f21a54b861748310a5bf034487f52218772079c91052dd83e20d0409852db836206d407e8564a333019c01d82df03da4662936c1d5044942ae2298062a12f16bc93650938a8e162a2f7c4b10b2117a62f4849d094e424a2f4d0ab0936425a1ecc5e90bde1a2a1ebc3d907ae1a2a96cd19d04f541263318e689e173c2c82452d7a4820fca96ac43b22594b4e11c8262a5a308bc91992cfa33a09e2966c43708354b2e24e87e6a593486c03852c78856014c962c6e90f72132a8d1c70d234549860209260a587120c03852c1815a136a88bc209222d4afe32380aea57b03b40a452bb843201c495cd18d0e5d4ade1b3835f0d154ad625d8420a22f0bdc88b52b38e0e1bba958c42b00ae4abe8f18218a55b0f34955c4bb2259495e37187070e22495c02952a9862e0e02953d1ed22ba0e02952c44f00c14a8e19d83aca54312bc896529f86661d7c3c483baa53b10dc896529b8bbe108294cd12700314a5e25784daa52b0f34896529386760dda948c02507e94a3e3f387010dbe1e6c02a928d80121032906c50f04324834099528b821e4a26099870d0e054a1e28b8138a50b06e408f5283879a1082940c2bd010549fe3718054a4fb12f420f527b85ee0eca93cc3cd086e0fda890d1210b6d49de2e083f6901b1f34406526586fe0eb292cc0cd0926020a92bc10f0a4a04ca921c6bb0f1a0ef2920c3d307a21a2a91fc1ef0fcd48e6028919f236148b617b83b4a43b1da43ae5211819e05cc8d651cd85b20a4c05b8031057e47328f5c0d709b547a60768142a3b7054c8d843718846150a1b4c3690d060dc28e7c4ab239d473603291cc8e7b019439e480f8076203a8dfc03b237d1b0e35786c2a3a31a548f4474185c21d02369c4a10da546e60f592108d9300f4364519383ca46e28c2c49d09950c2e16d830aa2cf0b7c921512f8946474241dc06524390ec635783b0906f431c61c483583ca499237ec03f0df920ce0229258905f011492b482d83ca48e2414c1e52459209e24d923e903f019492048178d6a476a408c6b523d5202e357918490131abc8b34807885644ba02ac03700a9014601b805080a700dc0294057806e015a30cc6b10c31185635886148c2f1ac430b46138d62184a308c6b10c21156e359855a8aaf1acc2ab45538d66154a0cbc067032d09e601d827880e70194039419980ce06620cdc0670335103e01e840e80df0194037446180d21182206c03d0819104e01e8412882300f4208427d807609f2140c03b050109ee01d827a84ff00ec13f4139807204e2099c039026504d601c8134826f00e409b4131807204c222fc06908bd01c6032807080eb019403a446380d2118a35fc6af0d7d0e0635a83808ab31acc2ac45558d6615521c3c6b5070d0e1635a838487071ad41c146c18d5e1b02362c6af0d89016e020805a900b207c40847f1903e1fc23e5c81f0f951db640f876c8fd7207c3f54801905e20b23d5c82f0f551d36417874c8e5320bc39446cd902e1b32383c8170e0d1f9e41391928d8f209c36347a3904e20023c7c8270f451e363c7878c8ef71e3c3bd47678f1e1d9a3a9c78f0ea51d2e3c7874a8e371e3c38d47db8fce1f6a3e6c7e70f991f0e3f387c28f5f1f9c3d747a18fce1e823fdc80b0ff51fce40587f28f5b202c3d6479f90161e7a3f6c80b0fd91b4641d86d08feb20ec3fa47858f0a20223f2c7850fc91ee63c287b88fc71f8c403473b8fc61cea3f0c8050fc11f4640287d08e67201439946cb90521b2a39cc8290e711aee41b86ba906320d435d482d905a1aea40ac8330d75204e41886ba8cfb205433e480d902619f2368c80d0cf9006636880188d9b1b3400c46cb8d960062363c6c70031488605d8037244146c60738039236149be0f1926ea4eb031c8d652038086480a21fc045087d0a2602182888523010c148428d80860a32145c04305150a3e021828e8837011420d4141808205020a4c0410291018e01f8062828701040a1441d808a107220fc045083d446e1ea911a88ab034c22a50c980864322939c15f043148869108050a4e30af412f526f80ce03840dd8196a4db16b4013475190161d428e1c0bd2385051e0208146a4d7031c8ddc03f237549a63d884c888430114210477f8e221dfa933c1fd0b211e063f187809e173fcc1a08f0a8f531e143d4471d904e1c728eec065016e0afc018806ea34b030403491a523b9499606f814d0261494e1019252a4c7095c874526183f202ba92fc23704c5497609e80fea4b70bc4328405f807e017a37ec60500bd026637e8098a3bb12648ee5259888a017a92bc0d924ab12bc057525381b226b625880ae8e7b1cf4039499993320e6c4d651e78082479a02dc16500b51c264028708a47b0af418351758f221b7a37bc09922ea1bda369c03700d21b4c91e52518e3e1e4a927d1350bfd46fe8df8098a49b1ec426547a590521e92925c03701321bdc41386df00aa001c4075249861e02ba8e2c099238a04ca923c04305ce02ba921c1ed00ce490a922c3412341490e073834123bd48ee91d8480a48300a403946ff81321bfc3f188070c8148f624c8037078a48f291fc037247b109c20746fb8df6026291dc01f015d46668cc80988df71bec37180548e03)) (q (ReplayFast.packedGroup 6 0x526e2378620a9330d0416f91c6a92f00fc02294631bcd52562b0858ea927108c29d453d82fa14f2a48c1830451523e1ca917aa91b141429d53a383d64e8aa45c711026d522640d94878ebe0ccaa42c25723d94fa69f486ac9a7f34fc6a081bf1b0134fe0e181bb1a7d5166051809b029608a4a2c548380e24ace959810e909300fc03280691092351c2488dcaa903212c8e2547f85c20b646ea86571b7951f601f8dd2a8f700fc6b552ef802e001c9775479808200fc6bf5477807e366aa3ac39b209d5166020803f28b104960938125235151ce022803f214e51c62138df8a8df48cc36f82770fcd4a7e18a929ea8db0114021803f1b6251ae7d682991fcd3fa60228043007e10942158db09f5f010c01f8db51f5e0a647f4546991921494472546785260a546e15465a7c60cca918d231060d518e053946181461642a2fc39106e5517642b88e50a5a2322a2dcdcf02aa35daa2cd45728b2357c020803f029a35daa2cc04128ae00fc6c75457a8ae054c0ac8e7aa8af3a340a78ee482730a043898138a8ab006c08e50c18146026c114501da03a429c2e690c0a8a70e6c40483bb28a31e34421544f85263712a26c1a703b1512e020815302b23a02a24c2cd0621511e3e291f0a88b010c01f8df1202a0a547ed5443808a010401f8f091b92054c7c15441808600fc6d68fe505323eaaa1fc297052a3ed2a1ec041007e3c346e681531f0950ee02280432873167c2fd5437808a00fc6e482951f8150d600e8262a8671b943cb8427081a002402954318c3a187c2fa43a383ce0e8aa17c2d9101d1b26364827aa85b0aeca15c325071d50a60ff816f0285509e117942585c209ea93fc4c524fe1ed2a11c0c700c5508625e841aa83f179c9d4541d9efe0a5c7bc541b815602840b58228a833028404f8650a82f1244a0ac3cf08f1504e06a8226a8230b7405b8794a81f090c14447a788c218f43f187a6833715440cd43a783ea0b8c1d3540d83d6039c09c540b807207cc8fa54098192074403f540787ba1a2aa02c1630285500e07c8148a803031c02f53ffa6261ab23ecc7fb0fb14ff640d87e90b694fee31485b4a7f3165c2da53d38cda19bc9e953f783f64dca9fac46909294fce1f18026a7e318ac129830105954fbe1cd83bca7db09c47fd52d9a5b201529f5c57525f93a0e7468e83037a381a9f4c81b0ebe47c29f3c33527cb1d9c41286a6a7c71fb43b153e1862a041c19a53df862a0cd288fd11f23d94f7640d93db8ebe47b29ecc45d0aa54f5e27084fca2b31a848ac53d589be14a427e53d389fa4f4619a87c58ece1f129e7c4e90ad54f3601480508baf175c34547778ff61dda9e5c8150fda16d29e4d30d0c254f1e35a8800a7871a549e153c5a77e0d1a9e1c34727831a9c9dfc6db10494ef618b915aa77700a4029921b103d4ee634a831d066a48741a353b7900a20fa9dad34d09f538f60df8e3ca7670bb49d8c23f05154ebe8cf8130a75b0b9c9d446778cd619dc28e53ab848a091c34553a9846e0a2a9d3c03b045e1b1a966c3cd25994e9625283c50b9a104a9d1c0e723894e8603484a30fcd4e7e16f81f50f294e7605b80c11a814e6e0ab8136a733032c1678082a72f08041c581b0a72b1a5c360539381aa07ec057539181aa4e3e0fe80aea71b0b94166938b84720aca9c4c0cf23594e1e72f802f1d6d1e2e1de87890f161d7c40e90cc907320e440c5385a1ce1aa29c1c5970b6d4b96972840ca70338440ab8dfaa3ef47dc2aa517581ae0324707434b8936109c8ba841086870d0c337834aa6ff00a49bec48500e14dee2a8845ea6f307ac0738196a46b48d42635377a43601ba961c0b3005245cc26d81b925854dd605f849923894dce17780aea6e3037c0738dfca6df1b2c37051c5807247129b6c5c104c54dae2d493698d461a2a376c485057e1bb403953678142017a9b2c1ff01ea05229abc4b526ad471e0f291c7026d4d8e1c59148a6c3453c3c5535f8afe18dc35f535d80fa077a9adc0ef03614d6617783b4a6af0f5420d53558cf216da9a9c49126a30f3c1f9534f862a1d9c199534d8f8620c29a5c4e90a154bfe31192fea6931ef43f485b50cee13ea9a3c57509154d162be855aa6870e541c2534180fa069c0ee533b8d1e168423785652676188299fc627267b1dbc3fa8614a67718bc2bd86bea6730c541cd8346a66f20543fd8616a66b0f441f95333834e4cc6237856aa65f15ec8bd532d8eea453c8f8517f8a4e45fa995c5a10c414ca61c8838ea64f11bc2b25325834e159a991c5a5004d4c8641186a6a63f1a3c353531d85de0eca98dc81b0d4d4c662d285a3004d4c5e2748564a62b1a042b25249861a492297ac56f25e94c4e90283bca623045c28541cb821a072a987c52725f94c363fd8814a6170e441de530982fa0762983c6bb0cd21a9a982c76f062e47641c35303862e0e1a980c23905694bfe03492f6a5fb47fc35352fb8fae4be640e86a6a5ef165c30b52f589c215621dbc2ef07160eda979c03b0f32474c8cb92f18f2a003c13d52b980d212943f34f59819202ba78cc3cd086a44b2770c217257201ba76dcedb03d63c6276dcee11db607cc7ac4ee183e207b40fa8ee09e3307bc0f68f18a5df103c8bad17500a94bb60fe80d7135944a601c8517225e44a409c52eb805e00e405a92e9106a1c3437552e98386) (q (ReplayFast.packedGroup 6 0x1046ab85170906129c01f8d6b1ad201046ab81f3014e00d438d8d59018613243d887dd27421f9c2c28d6300ca151ca0b8d3a8e37148c105818310a6239c0b0871b104a1ab23cec177023210b4022884b0f3a3afc022803f1ac23b1475280411cfa07cc24e80bf00863a7c2118035003e3a3c74b87950e021b8c39f87b91d320fd4763c48309913a662e08e99052a08bc9198ebd84f23abe0a5833b06f13a3e022803f1ac23b14752849d008239f40218e9f0846007c7578e8f1d7a0fd42e0884d1d320a548c94ebd808a010473e803f1ac2054c75281f3017e010c74f857b006a120c7638e0b09223af42b293a109d21b7c93b92331d313b1e02280411cfa00fc6b08ea503e6127405f803500ca49a2758c7b909913abe21181830a853a9e11782789d4b010c0228e9f05b20b8475386571d8d3a5e053804500ca01a470594171d791e760bb879d0231212e2118119085a15ec053809b09b6123429d85050aca2394475857d120905de0228eb102ee197c82d45cb8ece0ce20bbceb10846212c01f81191d2e357c01f8dd324ee05dc32a86631b42172c6c74e97885a129c7588423003e212c1f98493091a04640218041006a3a5c75290631e263fec72f806903e6145c0598eaf204e3b040a594b29d5f010c7fd80411e26007c1f9848d20c600d432e907728aa0b849d2814b108d3a967588423109649dc331944110ed3a5e7588423003e212c1f98493090610b40218041006a39ec74e8e071d6e07cc01480b324ee3a5c14a84050cc63a92425ceb1007e04642168045008601042848d5f1d5e39ec74e85171d6e3e0c74690c10cc6052c4258ea49f07010473d803f1abe082c0a9818710a53ac608c8045007e3e0c2848d5f1d5e109c7584f83807e046421684230086010401a8f83094e3e7c7588dcd1e1a3fd40f9851720d249dc0bb8fc3287a3e1401682950176014436f87910e1a04dc416800d002a51bc2094f9f885a3e0c213803f0082535c6bb4f838232011475790551f0605de0bb94b29f0700fc0228dc928864a147c14d678d261a9a439c29510e5046621694db0232359c7cf909d29b2539c84ec045007e0104a6f8de49f3f531402280411f3e3fa484e842b1e3a40cc28794e4a13b0114a588fe90082007484e90351e3e127414b82d926da52dca1b8f95109a464a7cfc043008210a421390111e5240ec7cf884a8233536c216811929c553a635491790669046632f81189097129c01a81f30a2e212c760c0bd052e0b643f391c50dbe00140284119a9d6010c020811920824064a748f2e823353ac21180a70136136c24180450086010401a801b1d8240d478f900b017a07cc14b82d9091a124c84a8e65274200a437586df00e201440dc814b023153ae4728429008a010c020850f1dfe52e477b54e98a2e539614b8872a9c710b4a7194e529cf143447254e5808a010401f94dea9c700fc32f8df49d9b535c6ab4d67808a359c7668ec108563afa766c429084e3b326b3c045007e359c6b054df9af2143c47254c5808a5314a6f842929c3109c83254dfa0ae53762159054a9b7011401f86650cc25354a588de8a9ab00fca6994d5084a37c2a69c42929a55366020803f1afa535e28b88e4a9ab00fc6fa54d3884e42d2a68d3e30b75533e14a92d0a99b0afc40f921b00a1532e17c829728d9532619d83b4a98f20e48fc54c5808a00fc6e48dcf084a3732202c2d9045e0afc39e8073080a1bbc39f827aa9870a4ca1752698fce49a2a5dc1a728554f5e2b793d6a50b108c05d80450086010400d84271e12416c7f881e524ee3f0491986e50e664a1410c53e5a7ca47c2a59c50928a91e76284879ca94b14240be811c8f3b05f4a2a45fda55e48ca216c42d0bfa108ca56442d885a529421384290f3a5182a52c0a7014600fca5e853d8b2237ca216c5fd008a00fc00e842d098614f42848fe9297a52eaa1bc0a30136529229ec4c31202011401f801d11ba14c429e94bb1fd114f62118045008614f47f8905b24ee50dc43b479d808600749b694b310ed10b648094bd085a1e743cf875f10421a9ca60c66f066952f6a5e8900a97f206c3af93dea97b14ac47254bb9bca52c49b6944f296d3fa6022804320163fa480454b79fa610ac7e854b1a13e10ac851485990361ef428145fd8bfa52c442c865f296d52e614b8876a96f109ca5b94351d3552de0218ea1289f0a5443b4d69807e010c6ad82e105b235b432b8d5c846b08d411986d09acf359c2128d6490b300fca318d68908f1e5c8e991270f2a003409947a18b2e188c2db45cfa89e36ea2e5c043008200fc6d68d771baa36f411781e50952173414980c1108e50ba092c7a1104503a616c80350df247d4a1786cb232e173c2e580e901d609e4368812510321a9c42c54b585be49127cfc0411e52028c04d814b02a608a47cf54b3a9660a5414c90110cc63faaa59cfb11fb20a5c3318fbaa8c310a40539461217552c6a318ed6a89700d4a2581e5236d52a63af83388bfb029c0518045295117e62fe867f0bf15246051809b292152be214905aa4ef007c93b5441a87e5102a56c5090a7552ae08784f50a7550d62e09434a953164476154a78b820b4c13054838386520a79dd4a71e7606fc71b54a7838606ec71354a582ea08a2a51c70d0261528602280411dce053c747549fa7fa1ab2a4ec68f0d7d) (ReplayFast.packedGroup 6 0x378e022801d00e201cc0df842d057a378c9b18f429ac301140208f1f0856358478e4e19857e01ba6f2c1f30261378e02280411dde3f3406f92dc9ad352443834d6389b652c26acc661008a524433294b09a93124ca584707808a1c1c6a48f7b0cc23e626a4c0e9008a01043838ee701be010c7ba81010a32528400d91c30dbe1c3496e8f8f1a9206e46ac93971e75356607485190e0e01146a481b9020252840218f7523861b9c3ad82d9052e02f404d923d00fd352602280411dce037c08094a100863dd48e186df0e1a4b747c786e10e721c148c6802b021e13d402180451eea0a5c05e84230136007c00e8f9924ee0fcc1fb8f6b090616c4117807104b638dc15e807f26c60762383c0e90a3200ac21180450086010405d81591ab235a46b18707012602540f281e71dee3c7477f842b23860a5c36f86e10dd246bc38287b91a9213d4087801301c609e49e189009a93007c76383f28e0f14640748159017600ac21180450086010410c87310dc61c1c0288d491bca470c77b8de3201937960228041206e3bfc6f1d27701be378627a810e9ac7358c28c8d6901d2056405d80351bc2079410c87310e224a4c41a4de1808a01043308f229b0b037c0ac802b1adb1b8438294aa9ad3356428c80e902b202ec04d8045008206e40e181bb1ad23c747318f5d03ca01fc167801b0082011478e8043201240cc6c28297248a4e5c83d4d6981d2070c0dc851902b202ec022809b0086010401a8d691ada3bdc70c8f23010201fc24882bd0cc23c6c77f8d8500d212648e182970dbe1b9c3f3875b041a0c126b6c01b0372028c07485191ad206c40e180450136010c6b68e4d201a020433084911fce401c034849911c60e2c6a48fad1ffe0b6c8c94d938b2215926b6c1e501d206e400d85191ad2070c0ac80bb008a35b473386611ca6361414b9245272e39826b6c51901d2026c03f82cf03ca006c05181b102b202ec0228d851bc6364c6f08d6d093242626f1c09b092202026f0cd850146006c0f281b102b202ec0228d931ada127c24c86532135364e034903107160a5c92290789b0b011400d82d905be4e5c8154d6d83ca056405d802b006a1f9c36f805111c635226b4c1bb0372056405d80450136010c02080351e763d2c76e8f5f010207942488f5b0cc201a424c8f4d23860b648c54d65872a531a3e6c51d0f9a4c826b1c51901d205640808041007e215e0c388569ab335640f28041008a358632f8f229ab314640748423014e026c26d8d591ab6120c022865f0cca05640158e67206e214c6aed21b2385356e053809b084648ba6acc0a70136108c26d8519008a03a40218d59092639326acc041008a010c77b80df014e026c26d848302b202ec01581c310a6520c37784f524ae14ec8054d49a9960114a3688d9852a3eda427c0a501360c4228cc03f008a01046bc80e91b9214644278d9303ca037c0a681330e221cc4387842311b2378c06182190372070c6a4803f008a01046bc81e501be053409987150eb6356246cc03f008a364c053809b09b6356c01788d89ab7120c8c6803f008a214c46c4d59813601fc15e8043008a00fc6d888e3059e368c6df829305b2030418348538386214a471c09b05a201fa46cc4931a9121860178853816a01c2427c045007e213ca488de4909f108ca34803f008a01046bc81510a460404051801b11b235646a4884f1b0a06cc0e88852909f00fc02280411af2054408088d91ab2352406f80a703d604cc387871f1ab6213c43088e3032a505c6f0819b2226379a427c03f008a01046bc81510a4604046c981890376213a6adc03f008a01046bc815101be07ac099870f0e3e35646a480a703720664a0b8de10aa2356c6f348538312214a6adc0a70146162a6acc03f008a01046bc80df1ab636140f592891ab1356e017803f008a01046bc80df008636c4051801b036606dc0dc810f0e061c3496e838b1bad2366291934b11b1356601781bf021d355e08787070e4134c60e192ba90e700bc425c0b52905146601f8045008235e442594970a322404092c6a7024a10ba425c52b12011e761a08828885b0afc039417790421ab208cc5850fca1c5a074c1190846029c04d801f0f3a03a41f9850902ee10b421384db1d9d10b6211801f07e61424a3d41778232108c00f80e907e614241fa879d085a029c04d8041007e170426d8ecd008601042138e7f1d423a6c28b887281d305dc08c801b294a03a238dc041007e07a40f98d6e880b010c01f8db50186362a074c71b0f3a10b402080e90a2e39fc32f8e8081d31c6c216879d094e05dc08c8523008601044258d570cbe39fc7508d3103e6101470784911d920f143308ea900d20b6414b80bd006a3b043ca814b0096474c0748413002609d48ef44058cbe120c01480b3080a3aa40218ea1014a026c01a83110cae0af476882e10e791016059802900863a8401a801d052e0b64202873d1d360af42e082609aaf212c24184a7008601047678ea31d0212342498ecb1c2a01a41e280290166355c9d28ed90cba3aac14b82d9289652447494d578166029400e87930f4a4634230881f11cf182c15e82b4909700fc25380411aca355c425848d092607cc6b18d3b1ad600fc0218d5b006a19543318d6d1aba4e948e99410909701940348d3b0922358a38dc79d084e05dc01f8119085a)))) (q (q (ReplayFast.packedGroup 6 0xb4c71f8e39286a01a41e293a71c5d0b4e15e80df23861b7c38692dd0dc246340158035003600742008071037206fc16994351e824d8c7c942d39ed24e5c79b426d84d20efc074814b05a6356c21180a70136136c241803504da02ec01585190e1e449c8c686e510a648cc3328e57286a390228cc423014e026c26d8483006a09b406f80a31ab220b41ff840311ce164473b86631ca90b4e13480e90296108c0f280bb0056029c04d804309b6120c383865f1a623942134c3bf084e03a401583710456060c0a5804310ae02ec13482d3202a14640288661286a3eba28cc427008600ac06f8423014e028c36f86e10e1a1e3c3828d59105a358c80983ff0806120c248858b201e151c22f42d38176109c01a826d05a6146442792331a8d213e28c803504da108c213802b01be1b7c370870d0e0a20b46b183ff0922198481c8fb900d24e9a28cc0bb084e00ac06f8423006a51147ed8051045e1b7c37085190e1a124441690ad07fe01a436542d3806a09b42139435207a0b4c427426d83ca02ec06f91c3052e0b6436f86e30e1a46bc416840708064bc2134c4271ada09a4a1a8e6e84d3109c0218269286a4052134c1c300ca02ec0158423006a0074471805104d21c3c8c6927100dd09a60f280bb0056037c41a882d04da09a41ff8403235135b605d84270056037c02180351b0a35b480a84011fb5361605d8427014e028c0218e4f1c8e48cc36f870d1ab216447364d6d8176108c213802b01be070c6c28dcb1ada01426e5c6611f5d361605d8423084e00ac06f80350802238c8e18d478cc23ee2471c1c31b091006032840090af108c213802b01be010c01a8f771f42215c71d8065016650d47b68401845e100491983ff26dd215e42b94351ed9215e0218f77005600d414a822f0a3212443308f9b1efa01a41e2936f23851006117829500ca02cc91986df0e1a46bc9d381330802024c13d48498f7a13ea422c4f30d1514f60e181bb1c550dc629e865f077e535ca3083708a7b0efc1b884270852010c80894d501d2040421180a70146239428b90b30b164d2c93b944f1fb10dc61b883bf0a2223921b8c03f0146029c29e94d7077d08ae11580e902025162115c3bf01d2010401f801d06e235dc06f88e31b9a126ca3e8de303e6145c7298dbd045600bc0198d47294e3682115c22b109200fc1b8842301d201046bb80df11c637341df849b1bc607cc28b8de10e1e1c1442b947d008636b401a884524ee368411786cb078a372c2488d47017251fc8e24845807e01046bb80df108908ae01f8371084603a40208d7701be3784387870510ae51f400f83f307ea13d42e08da1006608aa424cde10e1e1c141b8803f01d201046bb80df0846019400188491a8e120c6b14e53807e01046bb80431b5a0b6406294809bc70dc402180411202378c44d8369072235a26f1c901007e01046bb80431b5a0d046b44de186e200fc1df80e9008235dc06f80431b5a4b746ac89011ad3531c4824857807e03a4020810110ad35860c3854291c703a401f804106e235dc06f83bf08461c1c6a3802f11c6120c2468dcb09420f146b4870f1ac207cca318dd09ad30194021803f1b5a029401a801d0f4a46343658461045e182c6d082b5057a0b3403980b71b7935861b8803f01d201046bb83bf01be029c05181330a2e16446e848e7805e019406f81e510a602d437786eb0e221b343f382730261238e211870b814e026c26d4707814e026c9174371877e108c053809b084e0dc4059870720d248bc72f470786e202f41df84270cc2197c81045198136007c1fa80831ac616c415e870b0e76096a1b8c3bf084e010c1b885191fea41a491994351f851466074802b06e2014428c8663286a510228cc37101d2010c7fd91c30cca409a1b8c3bf084e03a40158423014e029404d801d0dbe1b843c7918d06e241a426d8483091a124c8318e5f09420f1423088e700e50dc637083710cbe1c1c07483bf084e010478680df08461c148c6802b003e14641f9884589ea08ae115810e8a33120c24885191cb51c1e07483bf084e010478680df00863fd437087050dbe00ac211801f20ba01a41e293a71f8649dc2e084f507ea043c0dc88e309290dc636f870d0dc203a401583bf085204042118043008200fc01a8187108a35841b88f871e1e3fdc729883503ca037c82f84a1078a1c1a6b0c03f01d204040208187108a1b7c38686e1077e109c0158043006a3e147868ff5106a079406f813307fe100c383c7070d950dc601f80e9020201040c383709ab307cc6a4c51702651c1e13987e68a3301c4115c1b904550efe6a480450e0e01047848d590a46010c7f889010a320efc1c8834106d2226a1dfc20b117e0efc90286ac8a3314640228d49008652e47f84d5981d201046a48707007e04040c690c09a931c1c28c80451ab235a46a49035085640cc32f90369a9335a438380e90a32011405e8d61029e378c6a4865f1fd20a5c16c9435296e4a4c9684d638136007c04083f3037237826a4c0450846029c04d8d491ac5378e6b0814f0846029c051809b008a010c6f194b11cce40348e186e1231a4b0a729c01f1c9b123487a8e37a6960fca6f1cd61029e02f40158423008a197c7f4829723861b7c370870d231a1ce4a1a94b71bc6398c2158e649bc708bc00f8de3057e120c12d85b107e9) (q (ReplayFast.packedGroup 6 0xb226ccc81d0d51365e0d38d469b2b08dc1444d9182164f52433c25710cd3616173828e9b070d341464d818d0e17ea6bec5a10b8535ee05e86c89aeb1a241b74d7382b200ac9104d71828e4af40c846c9a5de1b226b7c2090b1d35b629384df0a4114f629e8e3d1e7d35a6a2b8dce9abb1a7434986991a4d356e351859f0be93556166913c900f35546f888071be93556a6994b09a6300a46984d51818e02026a6c2cd0b82352e11c82609a8f13a42b34d4584064d6a6a1c68b248235062d5802686e31a3c1b84d3f8bbe508269ec23f228d34c6059937700a12366a35829711b125de25b949491cf16b4236862090ef21dc1288257131d21de4b3825912ed219606a822890c308141da4857846e0a42426c2cf00fd1ce6294852f19851c6e22880628e0f1a442ca93fd0d511bce46e852711c90efe18a86dc84d318a4874422b8b2a1aa440d87e90e861adc2da40e98b9a509201ac0a70136010c020842301d20efc1348035045610a401584271df63ca479787070cc6387478180b3052e136c32a84831e621734a1a8ef3085a1bcca13422b808200fca5e8d7c806b010401f826904560efc01a871b292235ba38dc0410e36524432f8eea8e37109c02094911dd100d60208269077e03a4080804304161c6c015842702b21ce4241803503be213477c8f2d1c3619844298d5d1e01213602080450086197c32c8e1f1dfa3cd42fc81c30b9a219201ac73908461c1c24181590176109c02080a70146010c01a8ef91e5a12443308f251e0201a425083c505b2470c36f878f0fce117c0f485470b1e3caa39cc42302b202ec213802b0082029c04d8043003e136c77c8f2d07ea16c42e086611de23c0414a822f24661b848c687391096096c9408e1a8e3703a41348041007e1c6c69e81c3041604040ef88628e3700fc1348041008635cc1df8d5b1af6126ca3c8661120235d416c871b28f200fc02080431ae6108c00f83f50b8235c414988768e37120c42680c3041600d493489050e36079ca63484b83863862424c1d1010110162b784e109f5100e40d84018ade13844244371a3061afa139c22f298509a6115837d077e03a4115837104d21004139849b0986060c021803f080610146d98dbb00d2212c3308daa909700fc02181831b1607940a580df0036212c09991c50e220b6c3988daf043206e40dd93971b05212e01f8043014e028c28b85911b711c2e36b86ac8807100c1b8822b030609a41df803f014e028c472851710ad100e07483bf04560dc4134840104e6108c05380a3003e2394203851711ee100c24183f50c021644a394403877e03a4115837104d21004139884d0186079424d803524d2240416f8d6885a70864758873484e7108c0c1814b007e007c13983f50906100c385884b1bd6365c16980c110c10b4e06f803f10c207941e284a100d2029c051803f006a0b6442782d30a2e1e946988dee9097108c0a5818304e6007c201870b07ea120c06f80a7014600fc01a87071a9635146a0470b808600fc6da87071a85100e211801f07ea120c1fb84f501be010c01f802f0806212c6c5440380d6108c00f83f50906029c051803f006a239c6cb8d950942100c3858d8d273a34fc0f988578b223662385c03f0cc6366a201c2d905c2363432e8d9c84e7060c0a580df0846010c01f8035003e215c032802f0e1637ac6da8d9709420f140f281c3016a239c24183f309ea043c20187030e1a1b1c13988348e17108c38583f1292534fe01a88e7005e01ac03280df007e006c8e082d3068246346c8807103724e5c69f48e7805e019406f81e5016a239c42948578306052c06f8423014e028c021803f006a215c383870b1a9635046a184831a8b01a425083c503ca19946a280c105b2213c16985170f4a3544698d09308bd215e0c1803f1b2e215c430cdc10cc237c242bc03f1bd6128403480431b6a052c06f82d9109e145ca318dee8803108c00f840107ea029c23d83bf008a010c472840711ee180439ec6450bf11006211837110ae09a41158183029603a406f83bf008600fc01a84830922100439e8d471a6236d46cb81e5038602d443088e78dde463438882d30266025c1ff88e69a6303a4017826906e208ac0c1814b01721984a3b81e51a61351e13483710456060c1df8043007e00d46a68d411a86126c06181e51aa6195c93482e11aa91cf601f80650cc2354a200c84d0922120c211837110ae09a41158183077e03a408080a3007e006c2008d971b1a350424d9477018a1cf40f981eb1b3236042b081df03651cf6017803f0086362c16c80350e7a0afca1a8d8888031244241842306e2215c134822b0306052c07480df077e028c021803f006a006c0f28d471a9a350c6a2849b01860b6442784010a2e08646a881b91a7e358e2b081b29a8f07940a580e911c700bc05a8d3090af1234385484f83ca03048e242d38e1e0b4c37c451986760eda201c0df0fce1c0ca5544018e621cb438887e705a7100c099426d838602d47704269884609a4383826d04d203a401583710456060c0a5842300860b4c7bc8e31286a1c2c0598f630906198c7b8829929990b4e134866504da09a41b8822b03060efc07482d3016602f471942d388461c2c24684830306052c169802b01be00d47198f7f080250d47b242d38056037c8e1829705b21b7c373875b060e) (ReplayFast.packedGroup 6 0x1ff6347807d08b61ff48a39183a2fe41562709054a2ff149c66c5179821647ea8aec45b22af3a7c688514d88b6453474f8cc8a29b116c3fe8d0f228f188c97b512f9d3e3492894c2a51da243ae22d8e9f19dd33f622d8e9f19f9434e754877919e63304270807d08b6346468d868f202641523fec4e100fa116c3fc87fd0f7e1f6c97a819303ba42a60808500a13b1a6c1cd86c0a1370874057505d843e047282ac6a710361ef43ea84fd25ea40860808eeb83260772768c07d07ce3b44770c0a709013b461f38481004e028405581a303ba076c08882288ef33aa4768877899ff1ac42cc86910e863f6a507d15d2551283635a93bc8ef3116c77087791d3e32f4770877908b63a7c5068a0f142132de35885990d2e3baa507c45b1d3e41545ef4a0d996e28345ea8cff021a40f467e477988b6283c82e8bc7199e27e40ca93030ef21f6c810505d941e41745118a251372273c83cc39523f24554954505d88b6043482a84e117e22fbc77f87bd0a0141560ca92f522ae4c0a507cbd9141e32e4683810d1a0a40f68f8917923f140ce25c82f120553b8681982bb004a091c24084cf1dc140e681882bb206702b47b55031848e08e42e1502b8576009424050219c7632ba78ecf1d107d40562988c66a027149c66e500f83fe03d40d9485990b21a9a803d4890d593ffe3b093de9fd31abc7804fe78a4e28127edc81b0d513f363478fc39b321fe27d7c8011026206c8a78fada9821aa27cfc193071d3e6e3e185009f27043419c4f83a69a14027bec57d080e42a27bad14f06713db613883489233043408589189ed316647784ed19d523b447b64f29a952206a768c4b9099e02847ba82cd226a116c7688f6907da017c33085c30b3e14ec4038c570a76201c7be8f8313b631847948c5e9ed33a7c7b48cbc9da30b3476883ed0cc2170c2cf8cc1142a34646338d13021a14c442c917c9da3330450a8d0d19e62a7408684e104ae3b442804f75854a3dd27c7ccf11f0b15f466d4f8398d233d466f8d150a4a15f431890bc9efb33dc68e8ce11e5228627bdc9d113a63dec4e64f779eee33727bdc63110153de69a4881a9eef15f4a634f7589223b9c13182d49edb3aa47b5c3cf09013da66778a111a1e3364794c4e11e513d767a58cc09e073a7c6194109821247ea754cf031d513d3600e80a505753c0e233846b1e9a3bf403e81dd03b6159c0798f029eb702a41144f039e6a047410e8f029e9b11ac2338efd00fa06940d08f031e693cfe981915d23d93c0e00e823924920b5277ec07d0542069c152934103b6159c0798e310d021a24781838f27ee07ec11480431d7f0ed40ba836e9d533aa42b386851dfa3afc79f4eeb9dd63d0279fc45b19823cfc7a5ce9f197920e641c86a69e87101c46c81249e63101c2e84ebf9d523bf42b3868509ba3afc7984f418b3218c430c4ebf9e7e116c74f8cd914223ca46874ce3979a339c67183950c623afa79fc48d1dc312447704ebf979a338c95485991d7d3cc6754856709ba3cc279dc1e1015d3cde2e680c504e53cc67988cdc9e6b0aec05280269e63285468c8f29821a3ca2795c6ab09f53bf62b384f11df93ca6349917e9dfb0a9477e4f1f8ece0cd277ec46b1dfa009a786d4bf21a13bf622d80351e1a3bf275cd31321a13ab67568eb90d7a3ad278ec81d23f13c0e04d80269dd720143fc4ecb83ee02ba754c19308ce116c2488f0325c63b2c7668ea91e3a3ca477589b714323c7c4e44f29978a33146098f1fa6060e543b988170f1209241dd82f905a93bae0868eeb021a2f945f38f2910361d7c3fb8f1e9e531a3c3538f258a4e2f2a78fc33527be19e41898b490c320dcc3518ec69e3b330450a8be31e3704347754f0388d63c0c78480351e1b0fb44644f09854a06bc0134f03854a06bc235845b1dfa009a780c8011dff206c8fc4efb8d623a7c4098ef1197a28448a786791df53bf647d8e9f11e53bee08683349df300e48e34ef7821604344894ef18d624cda777c395102d3bae18b932d070d3b867708ee7271a3ba633085c29dcf0b542e086669dc3196c17891ab05a91cae39583389dbb062c22781869db304342818ed18f8a0ce2462c03511893b3611f82ed05753b2e04f809d057600840d84ec981de047a763cbe10c622f9a75fc7770c313ac690786c09d530bbc9cb8201003602ba74fc6b10c463a7a752c67b06693a8635a93049d3f165c99b4e9b8d5e1a3c97e4e99a3fe1ab274bc6b126793a3e0fb82269cff02fc93f47a7894a1e9a73ec1e9241939be05f92b09cdb1ad48e8484b8182212a731c0bf2865398603294109cb700ec9cf4e55817649ca1a5c0bf0695394e0f991288da702fc3694d6d8d5e46e2216c6931ad900c6018842c833707bc0cd4e4f8c464fe2723c2e9272538f601792e89c77138c9a24e3981864612185c0c10615360e01e912e907700a441d42418482360a4bbc20312ed38ce1018d62909b032c4264853805e214a718c1f9280938be07a94289c570e6c4044e1d841248b237ec0c70df920d601c88349c370344419481f8166207a70cc20321a5186e30d914c9be30bb48754db99b72020a6f7c3cf08f537ae23e847b004a0f6c99282b89bc70ad4056847a9bc317343644dcb834e15a26ddc067260536e604f80a1056a009423d4db3897e36be17880ae9b5712ec78c4d9d84b2))) (q (ReplayFast.packedGroup 6 0x3a5474f933d021a15dc6908b3904b218ac75f8d28a67b04342bb933c9d3f3a5474f8d0f0d6215dc3118813280f1fac7f38b2aa80b1ac42bb86271026453c08693fd866a19e477853218c464c8274fc45b1d3d36e69ef8db9156d3a7e2bb8e9f021a15dc8bf8858a7ab082c1e053d390261fac72753a58d221aa29d0c627102a1fec9cfcb2f197d4e4e12c8ce2a6ef0be4333534f965e284a875c259219b0c541994fe784b21e827cdc3db280d3afe35785cb8b961aea650c6b115fe32a46508e978c4e20543fd8b2e9bd7180497485f90cce356c8c34de384924ba26dcc2590671347e0868ea4943b188c50e4b2f8b3218c430849f980da122a4fac0d9062127a674a845b1bc64e4c4f48b2f26ee11c44fa89f888e3378c6dc8d3d08e127d64c389f504b2451c3fc87eb0f412cbe4f48575192e325422d8e951bc64e4c4f485751922451c3fc8db91bc634f459784719bd6069c0ed80ad015611c4891856703ba45441228681023a38c475f4b2f903a453c2bb8575130a096486684f9067127a674a8de3272627a45978cc108b63a7c3588db913ea287460a8deb034e076c35d80ad04161e341de8c9b87224542597c9e91d2a378c9c98c9b08b62cba64dcb0b199e31ec6638afb04b24e92597c6b11d3e31dc5838a1d273d2bf69a786ba95f72bec315862915f92bee597862d19352876313862515f527a674a8de3272636e469e917908b64e844f48a1d14462ce46948ca5034e077431686af0ace040441884dd1f35287664e8e9f1de23a5c50e85930b3218bc0d393d31a3d27a69d08e951bc64e4c6dc845b21d64f5450d8fe713d143ae0d381dd21d6040442c53d588b63a7c50853d38bfe1a042b353a19d2a4e846f1939327aa2ce46948ca527a634829eac45b19f94f4e12c862d274b1abc03690e1a1c20b229d0ce951bc64e4c086885921d7116c8754de38042008c6f1539f80da20c43d7848aa7270f3c23d9123048e40ce11c8efd8b86181c1f94e959d2a40cc152846b25ba23740134e959d2a15dc819846b08ce3bf415292dd10c6009a819d0331d2a4d369a69392a73b2ff42bc89c2a72727cc9bbc57918e94d362ba857713cd4d2618a92f0a68b095c557533da026216299bc29307753ffe1cd8ffea64320c495d83350f8619ec28053058c4a188c6484c9d8c4a188c64e52fb90624bf43e1866d09f54be629d8ff6a5ef04349e99288a5e309241994e958ef24bba745ce8b1d2a06f470b52ef854a4b74815c3cf20554ba62cf86010b854b7627881af0acd4b46256847aa5771d943b387c30d7619cc28051c78c521c1a752cea50a0127a674f89e9021a21646948ca50d5e18a48e1d34d0a0521669e9885893d3288c5028a2513d21a4c357862925f945e61ea84b508f544be344838ea1d7149c66e8e9f19b140ce0d3856709e20f6c152902ba24611ea7bec62310013cd6347869b17193c0e2938a009da3138467f4ce38d62165c311912098df0c54a444b4b854a3b423bbd2b1238e43ac5a582270eed2d2e04f80a120551dde1f592bb0a86471c958852322f231bc87590331d9a44d422d91c30eee33f474f85ff0d1a1a8c353814906ee206c3af8b4b0202061c1e7805f014212025a5d1f1066a0c545a54c6f848e0f7479a477788b63a7c67187771d3e3c0c688907917bd1dde819913508b631bc89787771efa347a8e1d2b123854b0e108895a99c7338c61052bba38e4ac48bc913508b60fac24683cf0922120479a80a104720b54330805f100e319c74f8c62a563471c7bb92939dc20a9403e9277a4ee4a02944cf290d4d4a1633c8616a503433c28583cf022a009a93bc3cf0a12009c0d181dc9efb18c47be4f7787e23dda939c57d0aa53dde15291c71dc2433c7bb51ff8d3215f43614f77a38e0a8415291ff1eee49cc770927700460cb4240838f01560ed493f83eb0a8549fe089925ca4ef0a9491052739dc2116c1f5850b079e120401380a10156044c1138e9f1a1e49c46888a1119b233bc619895b0afa08447d1527198c614d44ad4f77a38e47fc1528f76a4af02ac1da4f779dc20f3c013832d071e0e4468c8cf31eee346a916cd19244b46e463351ff854a471c77090cf23fd4836912850aa3ff471c15283f11dc248348ff922581de48861e78026a3ff116c74f81930a16148c6778d0f19b247fc688520d83263b8422d83cf004e03bc28585231a3233746798d1b23ff1a4c97d8e3aa3a31dd434792f8a38f13a42b391a908b60fc48e18e9f1e062f7c68790791a21470e61b8d1917c641e468d5155a2aa4c0a8dcc52b19b946ae1c98eb8a35311ac8d48f0891a300d446851a987d6464e01a88c8919f00d446748b9806a22e28c1c39b1d71233601a88cca2f3008401182bb015a1202875c0a9015640aa81cc2ef1ebb08041d94ee7820247c2754c19326053406011811c8ef33aa43fe90330ef2116c6808ee71eb9340675487790ffa40cc8bc8d011dce01f422d91570d1e43ac74f91829a0340cc6808ee7a07201f432f86611dcd340622d917919fb3a7c687477788b634246178cfd207218045ed8d01072a3d043bb92a8a2f301f422d8d1919e6346c347901320a9457601081b6a29b170416a44d589aa02ba894c10b0669434e34791789dc3007c7704f4b85f20f023fecea90ef20a9422d8ed121a644a48a6915d0ffa3d2a8c2d2250d4d) (q (ReplayFast.packedGroup 6 0x96459651a9a5de1de427491a90acd510e50b8579192d470e8e18d1ca88314e4285543d8972199a7ffc4e91ffe4e848c15435980615e44e4540594e615e44ba53d5992215e45084d438d46350a9d0c1010a46142a9c2cc990af22862994d17b0f17064c99447798f161de46605355873643ca8cac631165e46549ca4cbb997615c463f53218afa2d2a745c4e316051ffe65a857313e51b5e36b86a88ef31ffc87a87ff0f163a2c9cf91570ef2330a8abd1351bd612e41f384808ef3455c3c5845b0ef21ae467e8cbe8ef31ac43c5845b0ef24e8458251578f163312865c62516953a2e3c58e8b1986331482ac68f1f87188c9c293f89d171e2c65e4c9b85f24f525a5cb2f232a3322515c25904ae28aa3e0c5770f811e2e3c58e8b0ffe2d2c7e183cf08fe120426784b9015a1fec68d8a1519e6346422d868f165230dc82a866705f2326ca1a86a69937116c40d88250faa1e3497a83bb0326326a82ac68f0c0e47e454e90151036094418090550e9a01ac1624fc38ff6343468d86af16523e1631582591ed71aec40a87670fda3da69aa83329d2f1d9c8654b4b8ffe1e2c7b587fb8ade33ca3e0c56f14151e2e74587ff0f822d2c89a83cf090212e423f84cf1bd6116c3c587fb0d7215bc6788cf519fb3f3459747fb88b61ac4a02845b0d6233f42708e970c4e205441887fb0fb62cbc7c285529d2f2c9c77f8d038fee3d0267ec6b116323a5c678478b879e120489a84b908fe133c6f580ad08b632743c58b3d1a4e189c7b4478b993a1e2c29883ed18d51e2e22d8cfd0f161ac497e876f0cd61fd430b478b89c21ac422d8627166e2b844cb85990d222164353810110361f543a192f50662064c8a881d90722082c3c54cfd8d622c8c68186270d224bf25a5cb4b0f81332631886970d7d2d2e74587ff199215bc9a28b4b141533263ff8f6a964313849da4805862a1d0c98d47fd8afa33623e0c7c10ffe116c3fe88050ade33f4270856f0d621a3c59086230b2e4c8440986dd0fd63f0a590cb250c4e45fc74d4805900a1ae467a8b19199233ba402c80516424e4c68748058d621a3c67786230b2e4c844098e9b09ee1fac4028fc386621e823fec45b193a455a3e0c7ff0f824e7c7e18cf50ade1ff27e1c7ff08b61a3c3bc856f19de3f0c8a353458ade15d464447c18ffe1f043bc8c9d8ade33da3e0c6b108b61f046928d09193a15bc40987eb268a1e823e0cd11193233dc2ba84e10f8250de2938ce0a84f042c42c47c189f61f043fd91469d171ffc7459427079e11fc68c810d0aee2164a1ac3ed2029509e74587ff284e15dc08694371a1a1abca1a8b28a86f341c6918b3b0d6650d612c862b0b95509e3ff85771ed71de49cf4e8b8aee509c3bc86b10ffe44d422d8e8b1ed60f3c24084cf097237ac68e94059656189c3b787f523872cbc68a4f6b9d16116c2bb8cfc9d171ffc74584b91ed53bee064807e9d171ffc89a8577021a509c3bc93210d62116c77d83cf090202b405080ab099e37aca028e8b0c4e1dbc8e187f50a622cbc1f68c649d1706e4113810d164e18c415a81b90042047c03f81b31d154c8635893209df7116c59286270aee06e477d54278ffe4e7a9f1c625192d4f4e31186b127a54e7e1e7847ea61709445405285a7a2140a8b2c4070a561a9c41087f30ba13a7e105930a9d2b0c5434f86d093d31d7c3fb9285066926562cc86311e611ffe4ca87ff198a330c74a8b0519823a544f492dd07da2314235845b0c4e459499182491d3d3f9e3c687530ece0f047f382caa6474c8c2e14e9f9d3e315c2958caaa2cb1a3c30086a910361fdc9cf4e9f8d1e116c353881b0ebe1fdc8668b2f16e63a7c65f4fe783860ce24cace950ffe33144ca86b9198232f46618b05199309642cb868f21d1288e317937693c34f8c19c499599822c143578627102a1fb44318fe71991218e35786271e011ffe74a89e90ffe50a496e83ed284e11ac22d8a19132a1ae443189db142e2854298868f0d4e206c3af87f7165e284c2cf860125d209248668333004e268c33c82850d4645943084995932a50d429889da932b1abc51189e1132a189c41887c32286281aa1ac68f0d5e4bf4a19c98d0c4e2852a14d2dd08ce069c2b38689071e0bbc24882b503b63afc00e93f6a84f043474a94270ffe15dc22d942916561abc22d8d190c4e1aec40a87670ff64f7c5978b8d1d3e3452a14cd1b280b501459651c38d5e470aa13c10d13d21ffc1f6857710b25096293853118bd3a7e2cf92e90d460c9489e85630d151ffe3ff8d190ffe3a7c4f492dd08ce3a5422d8d0f142e069c2b38689228e0e3c3fc82ef229e0ad400e8ebf26e60eac5c690eb16554cf686687630fda1e823ffce9f13d2119c74a87ff25ba343450a81a70ace1a241c782ef056a007475f93730756404c5948b8b1b730964637cc6f21a11ffe6dc8e9f13d24b742338e9508b630cc4e481a70ace1a241c782ef056a007475f93f703b601ac8a387ff0ea6188c6ce8ad69b733a7c4f48e9525ba119c22d933d284a069c2b38689228e0e3c3fc87ff07220bbc8a7878d056a0ef400e820b1d7e07640578101075636e2a12cf031432263434782590d4e206ca08c7e90f414cf696e8a11034e159c344917f071e0bbc15a801d1d7e02bc9fb83ab03b204047868b86a0bb032c3334ebf80f2076c82e81dc9d3f) (ReplayFast.packedGroup 6 0x33cc58c8cf5191223ac313858107d20fbc7e68cf125d251cc1248b8115fa433424387630ea20b227e6c5990c6247e440d87f70c25160667a868f184e33cc58c862711d623b40dc83e907de318467e8cf125d251cc1248b81062a0e6c866929f0eba1d9c3af83010606435c3b488250f1242747159145068e43449f7863703d250bc29a80131cf915261f892730a922be4595862527f1152635786270b02117464b88d30d1e0fa41f7854b19264ba4a39824916da152457e454ba3f23fa440c90d70a9633222c0c6270d5e51dc2c08b8d1eee2bf46f18fcc8b03189c357868f07de33f4a3492e90492152435d8e9b0ece0ccc18a90c48a931abc2b88fad2352235418a839b219a4a7c3ae83010606435c3b4935f1c5645142c08549046a50baa3bd47712023ddc7e683e907de51caa3bc62707d20fbc8c9947328d333f4a345473864a18042cf86a30d16433c142946d8bf617dca35c4bd225951a664993f98ae23fa2939cd1916520fc464a85710c5a3a6c1f79224a1d302a410491509f5b2e042b88b6c9eeb138c939474f9eea1d3a51ac2571469341e35786b31a0d3ca612890cc96431a5497e47d78d662c82238d42908e11f2e28e87cb0fad2e5e3478695172d3c2634992fc9dc347e4650d0e9103619e4a4348fb8cde5192134c8fb04d24e7a3bbcf290d5909a63bc88fb19423b849fc826919e628542b987769dc3328403e877911f63b82650d3f904d21de447d8ca11a36346434786af19e628542b98f091f5932866508d1aa5131fa43af8f68994334646508f090d1e1abc7d6cb291a1a18ac97e4ca199423c268dc83eb18cd328635c868f08b633cc66e928919421a9c080806b103607743ea81931c7532863478b291a1a1a9c12c881b0e9a0b2247dc2690ef2365c78492dd1f5a346496e8d9709d2346c64a8d0d142a23ec35786290af232845c58707064a350c6894fad879e0fbc4668027054a346468d8c95142a2ca435785790c5a3eb2a03c66105a93c26134877909d2365c2b392dd07e23c227ffca1b0c56264a784c3eb119a30dc68d8d191a1a285434786a910321da486b881b0ebe23f423584e9004e08b41958f091a264c345c583151ffe433484e8e2b228a0834109825709560b844074f098e0e18ac7848b2885070a0c1d48368a5133464686928916514e4e271855293d3096412b8a3084d309a44f4939e9eef33d42b88c9693d33ddc4f4807d0ef209a477049e98ef227a41f88d0f08b6451ca0387f8a61b1a8c2d5868a9eef1de44f4826927424c347bb93a12725513e065807ea89715f466f53a199ea15cc50b530d8ef227a41f88d0ea5631a1434093a0a27744ec1c75257815a495a4f4c26913d24e7a949c68f24ed4a263478259251149de64c857119ed46a66018571184d45e6648857119dd27a68bc89e899af1a3c66b51799f861a3c5a54cd78d26335a8abd0e916971a4c67049e984d245e44f48779256209a48bc89e9261a1de24f4c77913d24a4c5a54ee19dc20a9493b4b4b8d72116c5088a0b143243d48ab8a13169615f450049e9a35227a41f88c32a64316ac35193a093d31ae4770913508b60fc41e7849107d633bc68884810d1e12e493b82471a7a512c4f4850b0d0233642ff932093d31ae4080811713d249c498d544b8156028434785230a121a9c0ef81dd104a082ca0d822907161e349f7818306d22e1a9d0c2850bfd4c869908d0aa3530fc45085179a2f209a42cb862308b63bc42cb86230ae633dc3479263152145e6134939f03721de48d491791eed46a63bc91a9261b0fc4688944b07d61ac43478c63289e4bf28d4c77922f315cc1f88cee9a07439c3534ca19026453c34793df27424bf24f0c3cf07e909a63bc92dd1b2e09a468191a9288632844f0845b1f9b1ac47e68c96994345e4358845b079e11ec25684b91bd632847e6c6251f9946a68d487789f9b4c348e14d0384d21de468183f11f995166347902aa8af2cb49a7c25115413f363bc8d9722f2116c1e7847b095a12e49c28deb28ae3f349c286b9269d515e35c857919fa324a9fcc3f10ef1340e3bc8d0323530fc41344d038ef209a43588d031f5b45e4409914f103a0f3c23d84ad097237ac8d48523269604047d651a99d364bf4815c6911a2d340e313862515f2189496e845b13c2328c64c8c930d52340c40d4ca38d1e1a4465149e1a5d2097481542698ef209a44f08d97142d27868d4826913c2343c59593f91871504688d85f8a7f30964a08878927f2485454f53f984b207140e383390ec61d449f88a9e93c346a413489e127274e4c59549e19a1e09a63bc89e104d2365c5084fe78b3245924f0c9e104d230ca4f0cfe704d346a49fc87791b2e1ae413483eb28b24d2c08089e104b2515c57494618a562c42a2cc52328af165ca4f4fe78ef2365c8d493f904d20fac5928c631fce513e2958cd89fcf3f9ca22c25115313f9e35c86ad104a3f9c1808a9884d351149ea82692696040443b89e193c21e82134d3d50b2e1ae42919457131a0964a278268a8af261412c9454a88b4f542cb86b90af22be412c94572696511408089e0a8af148ca2ad0e9289f19bc80353f9a3524fe43bc53fd8c46189c4c753f98d62116ca2788130fd64fe427493fd0202142c2919454a7fb1ac4409914f27f9515674d8d10a89f188ca25c6271649511650e93f8a5df))))) (q (q (q (ReplayFast.packedGroup 6 0x119c40c8dcb21ae4cba9c1c689270553963a68788a9c718ac3118b38a9bf482c26247ed8f1e1baa0bbc7ed02ed536e06282dd21dd201634a8804a9b318ac3118b0aa9af14cc2938954a9ab1f1428054d3993a3312a66c69909c615f48fb9160a9070084a4154cb94e615c454854c588d651faa44c30114fd44a618a9128a8ef064c0ec5469865a44ea872c25106024392a32c25927a30c0416353cf9c56457e8af90cc95b718c456d46138b2e184a3a7c2590e9e0b229dac7790ad14e0e0d3946926494d161f2947ea61f51949c15309843e036a3ecc2710ba5135625c8f9b0901133626684d48c231f643084afb834e4f3a50eca1d15f549ce1eb8420a27b042c9e850df8156136a869c4b708f9152e2a58cfc9a0b20ac1f94cbba94215aa2a4d359071d11c6010802509e50c0e0c1930885fb0c0c17e8098820b02842c8407980f2152423881048b3b1abc3588d2888e3069c2ce8471298a1a242b583cf18f712dc23d47d78d261aac8a1459d8c0e44f41f1868906560cb4891847b0ad511c60d384710ad1041603c810519ea167468c84e1192e3474a2590f08b3b1524661410580f204142a4859b24e6167236ec23928ed16766838549196a1f5c669410580f2041436e859c8faf1a4c98746dd8a92166c35994c10dba1f5c22e8ef10cd648023ebcc991d361ebe2938c828dbb346c2a4859b2982404c74d459d8a9231ec359859b18ea1dbc3fa8cc50a92330422e88dd165e32fc97483e3047252222cdd3452769041665d80790a9234140dc94c1268a341c1bf88310f5e1f0c3ed87d7171a325c68e890311fe454467a8d1921be0c5434d90f10dba117424590d303de16742cd802f020a065c39180188faf4d1468386bb0ece1f5ca658531202a21446278c6108ba0c5467e83331bc63192a65d34510621f0c59094bf880a2e0263dcc7b0c5a18945854c7b98f6189c5794d05a76a52fc6614cbb80f232ec68250df992e454467a90df1a3134161928d04a98b52cc89d51c383b2077406480829a0b3ddc57f8d050ede1fd441887db0a92325c8a88cf51a32117486f91c30326180489e54b3804a0fca9dacc750ae232d265dc07919761524a6294ca8cdb19b49da513da96644f42e154cba6be1f5a65dc54900f232eca5fd4bf19894da62cf93689977152403c8cba9a0f1ac468347d7a68a31ac67b85310fad4c1e9838767066619d433792fca98b4d14a6082831d35530ea608fe8a4e749cc312862715ed5306a6086250c4e2be2a60cc950c5a2ca2a5fcfe9297b31d43128cc0997733148fc881b0ebe1d3458286b9284a0ce40808cbb00d60b2265dccbb160a46a40ef91f9041620943c6921514fd3cae33d866f1e552dde34a869116ed52e618a8695068952ce34385a5227551f62b78cf4a85309445825425960a094453f516f86020eea8a8ccf509c2330a869ccf5198615bc280485196e614c45b144ff8ade309a03cc0790a9221440d390e90b22119c2b58681097612fc3428d3d0bfe0fb426e80ad22a20e442bd82830a7613fc62ecc691a3a346466f8d15080e18c485244ff8d5a531c40d8819104a1d7c3de87c70f1a434c1de820b03b2040419a84ff0cde3174659916f1999434e6128bfb22e231126b4c14b0a492146a148dca8a4b3f1483290712046373c7fb80bf05ba533a1bcc4c1015d0aae00e82ab015d0a0e14194250a490a0e6558cc30a56315a03cc54907da14ec03c828306f2434c00d803f0082026c051945d006a04741148d6910a1434e2a483e72912008427990d320614fe689685f8850701e42a483ed0a76464c1f683e70506445486990312911434e1f386010d4a4fe4a444283a8fe522401085a509e61a2c35292e9227a4d941bb94b880f30fb48c9947d0b1215243bc83e72912008408e837d07da0c94a4b819f2966077ca11802102860f9c2798d43083a1624141807921a552ce0e8822909ae1252869c53b03be124c403894518d6315c63490d318c101e632f86530982125403c80aea8fb16242a4877907da14ec8c983e728fa522488a93f929660d54a4881d3206252de32f8494a9670f9ca449031064a0fb41f3865f0b7a12543459401237a074ca59818ea8fb0c941f683e7291200842d284f31a861a2c20e94b706aa0d6ca48947d033e0aac81880af0cbe194c26054b7a96e40c2a5cc18d28fa017aa5bc65f092a50040c8818d03a252ce1b394908a4b31a42928cdea9633c3c7fb8dcf20463e1c3ce904ca9571a3c34a86911729529e0a18368a94b12dca175163822e458c04181dca94312dc2c85497a8f20e3ca49c1fb03b15246a3f838ea91351fc0139483834644eaa40d4810a5e14d462f5481928a14ac4aa547f86560cb401353758a2e037c0349374a8fb087c0ef80c7031117f67c8908b2002376c0f485fc9edf3dbc1dc8fbaa8f71a9c34a869316b151e60ec81dd019208a2682c6b30d623412983c825260d51de17282b4a8e71a4c34a8b7ca337043c8cd82188a9315246cbc4e91b2e069ca34c56b096e43a42c8542f87e237ba9fcc32b0b4a1a2a9afd35f0c4a189c580535f967618b46534ca58b3218c43094aff994a18943138afe994b2ce43168ca4a4e72c7c3168c8e8a93152468d8b2d0d62189c1f883ef24ee31ac68e8ce11f9b1a4c29592fc95fb094419948eb8d32337a2c0c57d2939152635783f10a92) (q (ReplayFast.packedGroup 6 0x7623f6c7ed05e20aec32990308fdb168432985c28b1b191c322861d054e0a8c15485a10c160af43f686070b864e34168858c913f2abc5438aa9152e249c085869123f51636a8d828b0c0e170c12483ef03724fac44f93f3116a0df48318e5f204e3fec984858d087241a46e98485052e29ca984d02705b200ec72f80b720c601a4a41905b09b2112c25080af1ba6078414b90ee916b075c057805909b24c2244fc89f22be1bcc45a53ebaa224faaa8dc28b2a22181c0dc93eb120a4fcca8d90f929060df40bc910b03bd546e291845909b202bc0eb837d154254666e990272a2b0a5c7fd41d7833a044410e81d6a7d7181c0dc951527d60df401f805902f2442c9f980af033a075aa88c3e308414fae21181b92a2a0df40a5951103064faaa8ad06f088e520aa88c4230372052c9f58447290605f40ef508f89c615f48b85045a08a423c1dc8fa88fdb191c322861d054e0a8c15485a1057a5444329865b0cb2170c1f4824905a250843f6852328ca545a3f6c28b0372182ca8a87ecaa2f433c01381150a151fb685190b1078a1fb2a8ac1b90c1614240ef81dd03ee06dc00d80af043e0df4a414f559eaa2992a88c6470c8a187415382a30552168430582bd0ca6170c168828b0a760a0ca8855138a622ec2a88c3f3079a0f0c9c681b90fd9543e0ef81dd043a06da3f6d0191ce6410485190b100760b6403280b709421fb424290b521f2136c6fa809d01ae0a5c98e8fa521de079c846550d8af624b2618cd1d18623312a85c37d06ee04fc0c45509aa121ab468e550990361ef467b84051989541e03e84949a63373c6988e5c9d630e547588384968b0e541cd8b44aa0b30e4609853117f130c62988c6a970b1dcc3de8b85080a2dec8488bc8970b2e148488bdc880731246228c1d1862100c8be5503a09a408c1dc8f86a8eb0e541c05199995615f465a4fc792b215f44aa4dbd9fca50fc6de4b9fa8ea2e7a7aaca43212229525cfcdd1209e3fe47aa90251f8e02f4a1f822f23312d5e5cf839f16ad2d461cd839516a10d2e7e38dd11ff24164833802d287e0d2aa80c1a10ad52f065e0857d1785183e3078bdaa9ff2edc5e8914317911db63b6883e91430e5445054fd81e203cc34554fb83b653de05080ab045153d6285818303bd520e8319483078a416aa68c05f043e018284dc21f213553160fe81d8a94f15d47505483a0c6416c8138e5f20d2128405b84850fdb11843f68074a8cb234401a88b922be2282307c60f179d517e29d8283100e4fae6fa883b1ce5457e8f68395141d230e18b83151691227e461889f113b4f748fc4895a2be4272448c04120a23fec7898341112222541ca889ca72b09c48a253838d4a1a2a9a2c5910acd4cbe1ca9394a3ff2fe46138c35183e15f42039058a3ef2e948f68767104a1aa48fc86911889456e54f82711a29452e2b891fea057010405183b306d1405627885669e3b0df4a534caf8d5247e48154b15872a0ec2573c52727d524b678e949c925324a45738535125924a6295852f125124ae49585270a6624b2495cb030a5e24aa586cb0d0a62149c5734b0d960614ac5724933a02a31642958cae8a532c3458a852912653f5ea6883329dc30964770487f806a21fa7a3c1a70ad53bce7d88fe11fae3f647a38ef31b4e3eec7e982d90b9a07ac3694fb5884e1b22674c69719d13d9e04f809d07693bb66d08eed1f563ed47df879d1ecd365e2be8d969ed352ac3534ebf82563c3a745c6a30bed333e35786b1199d39d61cd83ba9b2f138c8a54b21a41613223edc3ab015d1d4e8218e75057e3f82307c6990afa138c8fb86be85571384745407980f21d4c68787db0556183c3c58c910ae2365c677478b99b214aca7b460fa8ca0aae3ed875300f223cc155860f268a32442b8938319dd183e03c87531a1e344434782ab1b2e33bc66c86a70afa1a3c40d881921ae183c3c591608c1f435c6868b250c4e1fdc6528d0b0f8e1f5434786b109c615f471d851f22c252743078743067a34f4a2f8b8685571f6c3a9807911e632f42ba856f192233bc0d382ab0d1253142b542ab8ea601e43ed8cbd0ade33bc0d3857519223444687948322763afc59081a7071e0e4434783ab265e0aaa590c75300f21f6c65e856f1ed233ba3edcb210a461d4c03c8d0d0d622c943138d0f0fb61a24189915b020245fc2858cbc8fb71d4c03c8d0d0d622c9431394f51b2e33bc6888cd90afa1f6aa7cc95b0a5e3362a7bc3eb18c553d659094658ea601e4931cd0f1e1345fc65e4b218ea601e468686b1164a189c6878f0919b120c618a88311641455e3b388251f3f1a543544d4187ca009a418c5231062142a47dc57119291d4e3a98b2904b218aca7a8d18906304048ad45b791f616da3a9c7530c46165c418868f24c628c43a988310d1e09643118ee090631d4c311859710622c443499263146120c63a985970c4609648ab45a98b5235023a9cb2b04b230e431187a10fde1d4ca328a9e8fb7138c41891ff0fb60e447cf8554a9eb346c3478ee0a8bf1a8ca2f54f394fe149c5445437a86e3312a2fc7c721ae138c2be851f22c2048ca2f54f1834e0e3aa77c57d162153b62b784e129d715f487453b58a5e258a994c7b90e6943a640d88190faa435c994855490731a3c41c4f69834e152487493b48fd71fac8a78f68a9cf18142a1532f8d4e) (ReplayFast.packedGroup 6 0x533a59ecacb167a2cec59b831719fd3756329932a9ba32cb45618b2b1b7b41e456b4d7fa35636f20a2c2d1028933f685f908d0d7a42ea638c329004d2e7e25884da969f19443334927a05e377c14b90048fdb35fc28b8de88d8b0e6c1cf8a448c2f00d4436461585ea0a2a307c28320dd0d2e2c4856b0342164425f84b10ccd0c0e35f86c50d2e2fac1ca8c42853f00ec760414580fa249c0a2845b26ae4d4c1e7942f08fe029c25b84e90ace064c0e981a50a16009c29185a50b8619849d993ab0d1a183c14f8303186e30d461c8c030c4a33f2181c3030d7a3b1c1c28775103a47e482943039d620c0c40d91f917c90c0e3fb8be31776189430a429f9a3a1a9c40d87730fee3cac68d8d170b32189430b4145828a19940a2830d1ea60fa418187ed280210742a1829f03a60df433085c30b4a545c14580a328ba0ecc750429f8a161a147744145924e01f43f68077028a40c46ee8666828b249c7a68f5307d20c0c3f68145053e150ca8b41458cbe0aec7a693b300ee50040dc8eed083a150c0a281d303aa141c2b593ab06fa162435284c1067602bc0f08f0b106e0d2c1028b4f290247ea5a7cff91ba2409478888291f110d2e2c484c1015e0784785834b169e3f1c2be852f19e92d3e8309075094a2e7a0a2c543083a0aec12280211e9a4ecca00850b26960df4340858918e213041d78145015e3ab40f08f0b1e2a48b441b86310c6e23e479b8b4f209d0d2e75084c1069602bc82381e1093a3d447fe8fcb1baa40a47c6829302be39ba5b0cbab073e2d825a7cb4f16a13c56a888dd5029e3c52776cf4d276601dc03e841d0a863bb40e985070ad60df42c484c1015e078478594811a393bb62a182bb048a0084285934b06fa1a0463883af028a3bb2638c36f18e20daa785d02320ca417c7fb8fc520ae41c4836849d018a01a4a624eed971e3bb4785434b9ff241641a590749ea70c0c493807d07e6168c2e1866100fa0fcc01293b3057602a417780770452151403e913f28020a0c0a1837d296135ce1418d729e8715ec2b2489f86fa227c7fb8fc5052a373a750d06520be3fdc82690571b9e41c47a982e10b9a07b43694ddda5820aea10ec027043a3774260421d804e02bc10e819d03b137762c481a50ad52aa61708aa89b2730dc3188c34955302fca674303924e01f43f682cf27660c0c05682bb004a40c41f981170cbe1074260857b0b1213a42b5934b2756064c291868d0c1f183c61d8387870e2aa4496831717552aa618b8ba88c1f183c85e8be5072a458490783848c1f345c5508c6b1a3a3d0c67043039b26045ca008077124e3d341f4906b0a16106c9d982cf00fa1fb426d86670b7a420c2b2860f155246a461d8303174a064c7508c370c4a300a554c1172106136c2858f4d27662aa41818193261223ae34788ea8607052c0ec830302d64fdc76d90472a2212747a84c7185de08141d9460f822e420c2b284db0a16148c7a6841b1f6a183c8d48c7103260e1c61c867b23f2206c3ea83170aaa2e8a638c1d906064fdc83a8ff905c2419a307d0830aca136c291841b1e9a42f47bb8c71263a02bc16b829f20ce009c0c980fb0c1e1a2a638c0a9043a0aec0ec93ab03263d74307c68d0c1e405c1ca900320fe421c6ee842718e1183e758860ea17b0dc4a6383951d8d420e2c488b50b2141ae08b90cf0a0a0a7c057821d2a160642554c1170a16148c7a68aa903260764181820b02d64fdc1b491549f6b045c285852309b6106c83582bb01520b5c17785911f6a419e0ec830302d641d47fc906120b2419c6e88edb0b9a1b4a835cf4d053e02bc10e81d91f6b064c5544eed9a36326422e8cf69b274ecc167892700fa1fb403b940107e600941e683d1057602a416b84db1dda364c7da4387987247e41b8881b0ee60e1c5d4cba90c622e9a5a7d1f9298e20641ca839b21ae2d3c6648b4ca0a734543188d189d8f3b1c5f1501797de18c45f54fb58b1e3ed275dd08320fa421478b8ebb26ea376a7dac59b1f6a0a0c80b5047a0d61af482550178a7631748cc91f910361ef427d840509be334a7dac2830a763b421a5c5cd06953b4685e8fdd207e42bc85090171be642cc25285cd05263b42776c07d1dda15ac0c98d1b198a32645f38625294d3cae9818bbe9ddb30c4a844ed1817a3ed26b9cd1b198a345c67b8d1d1e563b42493c7ed280206e42d0932b0546170c9ab9353079e0b3c9d982a70cbe249c05380ab092e11d425b912325024c7408a917d23fe53dc1be947901ea3bb475693eb208e3ff46ea902920a63e341498d72a08f1af4823904b203e3fbc6e38f8101860b742e682931f694fae7888ff9204a3744827879d1f1147fe08a814b28024faca8e951b23fd54760e880f5030d546e24b81d9173e506c76d95111ea31af479b80671ea154467fe8fcb1baa3c548149053052602f4a5a4f378d7a3efc823904b203e3cdc7f754c58b9a09ca9f5c30302e20ddc0c980fb06e61a349848c35183e297461393eb17f14c269848a4f17c22ec45e98bcb27d7101c2be88d91bcd4c261ca83850eea1dec40e884323f245848fdd44b19e945f608a917d0a8546ae14c82931b5945f62918aa903260764181820b28360da461d9155971e2f9c8d58d1c9553345c5f38d1d22aa45f2493d35300ee505c8c984e9015e4a040d08509298a159a45ac1a1043a))) (q (ReplayFast.packedGroup 6 0x4c2617282b6862302b41884cb78b3632da916c5a10cc23b0290ed38d25d1437ea618c309a0b34149744cb78c0232da684c09d21bd32de65b8d08a41f3f148ffce5d057e408a80fc1ff0285396680f8e59057e3efa8fbc8d11172233c01a83b10736225a188c0a1062146ae11c82b8a32308ec12f517d83fe03d40a05169840206da8aac02104bd45465d88531178932dea608e9b1a322f948a88c971a2a33d418b8cb6a247009477e50e5815a0aca3c1ca7f04e232fa31fc63f0f0a1e0a85fc133001a1f9a85cc0df026517a625185e8996f117465b50b785de0aea845cb2b04a22a7a843c3db08f141fe3168a72a0eb21fc30b916f11711d863b08332919718c4465506b9b9e408c14b8ff69abb2c7c3188b1c99d33574674506786d605c41b9506185e60a2a82ec2f70ca1414e7d28df520823cbc4149018a08f47dc61c50438d364ce2817c517274540b65f98393173134266188d08a05729741288ad69a13534c6838b2d26be3a646844a3ba306485451d5029872a0ef2812d1f9104a1e3480d916f149d406e1cd8b48a02f0cec29d8f171fc21af45d45001a2de4d848f64f91a65608e47764f17a00240b46ed8f9110523c5a801c47726553f867d1908b077240fa7e7d193004d0296891802709b602945a74fb9a09a41b435e90709f6f13c40d28fa71f6b31ec2b54fa78aca159c23d81a522453e36866921d26712ea67d3904307720ec25a8c1a10acd21b61bb94b086f31ab41b8881b0ebe47b45d44145828a0de41f8886d0c022d4403c92590106191482e4f898d0650eca3f486d86f20fa41f8814510da01e4041809d01423e2423c8da09f13069c274934490db0de40a282a910da5294134486d85a221b40a282a900ee0de41f483f10b861a1434385a51ea6136c16782a1169d3d4e05391231e77545c79bc1151ea521b60a2807706f20fa4a0085c10ca6197c33093b3054a0a8479d8f3710da545a79bcf37280214242828f5310da009a7a9c1a301fe07640b594969e770df420e8f3b2326545a79dc1170a0a464c10e4f37a8020c94a3f837710db00d46bf886c86f305149a9837925d20b4403c8f0b8c8a4caa750c62d14f50de60a2837900f24d4c6d0d32b0ca63ba21bcc07d07e60de42d182d10b85367e29d906e86f3051415485c10cbe0de267ec5cd154d317634793c5263d0de6329866100fa0fcc1e883cd003e009403b935328020a849d98f4718ba490429d8379050616242608f3b1e150de61bb8355285a16240cf837898bb4ecc192838d07120ddc29d82831d4105160a2922925d12d86340946c96a30b449744b3f8d462996638868a94ab180433384db015a12bc2fc8d5b05110ba65a88b6082eb0e5459f414582ea051415e925905d20fc404180cb0cce3ba4a0c461b8056014a174c175028a0af430d80cb01060c441f380a9015a0bac174853b057a496420d9401100e0a0c2c88cfd18d51bde1bb860f8a76183a30dc175028a0af492c86671dd2506404183e72842500452a861b0dee148c4038d9f18d11bde15e825f046e506404183e72842120c317935324b2500429d880718d2500434783710d4e206486b86c103ea42c46fa90b5203241040348499006e02f416f86f68c370af430d85c294ab0af4774941901060f9ca109259280214ec4038c6a82eb19840ba4775948629541c98a6482eb17040a282bd02ea4d5c9a9849101060284a0b84e9057a020c050809d24b201ac2c8856703261dd4a00806b1b4232bc5d5cc5d1756298c1288f3e98bb2a7c1808f3718ba2ed279bc39522de3b6e8b483849b43206c3b98a3d175b4c0c5d24a3d90361dcc51e9343149d28f640d874d1d751dd65508775103632bc68e47758e9a1dcc75d9303175905d60a28edb02ea0ddc1d785c128020a0c29d90231f8a373c82682990eea1b163628a3d147641e45204d9f9b3e54123bacc311eaa2abc3ba881d1ed135fe6bf8da1287e3eaa684cca918922abc8728d089de7458ca40417582ea051476dc2bd07e2020c04f82bd1baa0ada768cddd14b93aee1288301058905d60a282bd1be205d26cfc2bd23f2206c3af90792a26367a6eec25123d9367ea1291ed178935ce1b78c9d81f21a2a0bac175028a0af46ea919098bb09446cf45fd813e02741d94175828a14ec79b83e70b8237540ba452598e20daa0bac2bd24b23d3415b82f118e202b420d828318ba0af415b80a905720084178833b28021ab440d877302ea14940a58f1c82eb0af415b80ad08360b5c05482f1067650040dc837d029637742c88ed1193a17f435e817503a205a476d8eba993b0af415b80a9015a0df42c8841b0572008464e868109e60dcc2b4816903264c0c6b98fcf1ede2eb26b9c2512606295264ec2bd056e0bc405480ad0b220ae401093ab0aca0d6c0db8ef31ae63274a124f51a42a2a8279bc145057a020c1f9809f004a0aca6cfcfb91f6e109c6cf4d93925a42f46c94f2ba14e51c485c4f158a760642776c64905653ba62d08ec1a44e170a758d34315852b1e563837098e30c9c6384ead808602948154b3d961e2cf426f8b1695b70d6c1a7868a958f2b6c6b28ac50c622b1a737cb2d1cde2b6c85e8b390c622cd256dcadb15b939be1b88b2a9ba304f40c44145828a37422fec37d06ee052c19d8ddd0d7a3f3c6ed902d017a17f26eecfe1208637dc80d90b7018a) (q (ReplayFast.packedGroup 6 0x29ca0a454b95fe1fc456f854b072a295c53c8aa715562a5422e91948a972f6c5de85710a952b7e3578c471886302c617863108ba15c499f4ac7880e33b252bc25120010ab66ee8a56803b0ab400e8d1d00f22b1a564c6b50d622fc200ec2ad003a23440bc8d1d158f1ab440d875f118928f635986b517b90ab61568a3ba44e4ba251bcbd30ae22eea156c01d07e20ab22a5c6af17de294c5de8bdb04a2117451b42ad855a01e42a5858e8ddb0c44333454b803a0ab4376854b262e15ec03c8d928a9701e451d854b072a2c722a5d4c117c62f4c2a58be0947746a456b8e9b117318b43138c088ddb0ab403c801d0dda50ba156c2ad119e00740bc858e90ff2f94845915e855b00741f882ac8c2f3e44a0a823921c90ab60a2801d10fe4c7c412878d1172185c156932b0c5e202c1ca8a3b04a2293a51dd079263e206c3a68bbb149e18b49e842ada63e20943c68145003a185c45088b910fe168476088c7263e170433093b3055a28ec284811706fa47fa51dc8250f1a07740ef8193041628f415f83c0855b0ab4284811706fa3f12156c475263e206c3b981dd03be064c0d081a504164d0c98e922114760ab484d8f1c8c2f05e46d080a70c2e505410581a703b522e60a2801d10fe4c7c40d88b902f21d7c7688ba4918f505405680ab056600840db916329f505e61f481791b4121fe2d08ec1263e2b5c2e083e910fe3684329866126ae4ecc0bc8ac70a12045c1be806120e2415c7fb8d7f118d2b1e40d877303ba064c7584179856251fc86795171e6e488200ec01d02f2347251bca370c4e1dbc40987f5229e2cbc8f68bea946f2aac5f7839520011fc65648adf146e2cd459c83950d2e166431886c1107a20fc421875f0fe21e348f693370ba505e600e817900f2163e8458c3922be2f92201c39522dd0e1e6618575192d05e6774801d1a3a05140bc84030b8205e400e83870c0205142c74ac5a2ba0aca2c7c46f26ae194c33093b30b1e07740ed9107243e01746bf907120ae33f47fb458f891a25dc56281df01de04748b481b7013a07fc02f8ac706ee05f419d8b2b0b1e3c5a563cd7f153d2b160c994d115890e1e30088cf028a197c330865327ea125447392cd0b8211bca3f93b305620e1c01381a303ba076c0769107243e01747878d7f20ae41b428b8a8e958b2eac59541798b42194c995922702f128cea0c8666914322e401a88a120e9185e45c887f242a185a3a9ccc50aea32622c7c7530d7a2eb21c3c58f12ee0de6104838e82f30f3c77e401d86f200740bc92e91a0a097c11b919122aa0f9c2cf88d1158905e600e837902f201e4916814517520e1a00ec37914664ba4682825f046e00748c8915507ce167c562cb611b3d28ce0bc807906f248b40a28a330af62ea45634a3394664c7c412878d06f205e403c922d028a32dc2b2853b0d0a4cd485d8e7320de2b142e1848306fa2b5c5618249029640a46ae8776996f05e403c8379245a05145d4817900f228cc80a919306f20f3c9a8932304924c7c40d875f245a32dc9a94d5d83d2238a65bc48d0cce18bc4058395158528ce916817906f2051403c8a33175314ec562d0411ce60afc8d58fde94674c7c40d87bd158a28cc56a4b85815202ac6848b4e967b133ca1e437982f21ab440d875f06f201e4462d35f17cd0e1e03c8b3c86f305e403c8601070e0de42bd90bc86f30de40a294b706f223142338601070e05e491681450b822e1429d8ba9175a1af492d8752975b3f7473882bf207d2ea603c8b1c970b01e435688250f1a2b0c814820b03be040481e4ab187360e5455848c5870e0de435688250f1a206c3de860102f201e49168145118a125432a8ac50a762e141059029242a29342028a48970b2ea458e83910d7a3f8258ec80b20f23b1a562c6ad1032435c40d87bd14662b0458e8d5d265d28ce2028b04918b05e403c83cf09021bb605682b6870f05e403c86012056411a1bcc6ad06f218040bc807918762cb4462820b26a232dc0a281db034239bc34284ef20660ae21bcd35102f201e465b860106f242f42bd856509de0fca1bcc60126a2194c0bc8079196e197c916814506f2064c1f9838709de3d0a1bcc1db03ba15a4883805d243e15ec8b690711b9e3974832902320be41341bc82e3005a02f414c86ec918b20943c68f50913f076c90f81dc82f33ba40a2934f02f2100e9958655092905e6300934f08de11b435688250f1a206c3de922d028a194c32f93b3244e23140bc840314662e1419d8ac503b60774a689107243e35a444f4ac5a9a61ef43b98193260653fa519c2b1146505e6356846f244e4ecc9ab846d104a1e340dc920f02f2076c0ee820b220e487c8388fc51fee397482b9023239a0afc2e69029158905e635688250f1a206c3b9819312ee2eb49a18ac3204a14ec52792150602082c81181df202e05e41be501783be03bc0db916903fe405a907c6ad10361ef44629227104a1e34158920f1467009c0d181db1d3e5242463c5cd146523164628035080a231a907c8b915ae009c0d181db03ba441c90f920ea69f4d3c1e78da0a6bf515c8f65353a3da2aea51dc8250f1a206c3af8a3b219a2ac29a7c5a1244e3bf29a2d323034a076a6cfcd4306ee367a984c665092939be03c81db03be03bc08081b70aca15ec85e8e6f269e1dda916d22d00f24c2280ac1a52029) (ReplayFast.packedGroup 6 0x45041f588dc8de723941f683ef11a623743798bdb8aea4502482c81b117f1ef48a0489b808a010c01a88c90c0a17e4317890507620e445ed889b073622fa5edc0450086010435181450d0e0dca5d6c6f312012b7e2f98614909700bc42547ff829a2b7a2f4c57b0bd1184e31186128f831f043ff4031816e00c25d5c0b51c7928f63578a3c95931abc5644ba981da38c259ec03b28dd2ce617191ce966b00eca4c4b1d807247023c0c1e70f01211e01c884695bf079485c482d82a6398c2139127105a005400292e494cb15c44094a579b220c5c89e4a55821a47c251dc57522852346349931a919f4c4c35448c785d64e42450ceb31b9e053c787489f9be217fa44bc3550d152246063808290a348842b540a7814e30042ba8c108ef31c7c370460f8d1e33a22c6c5f10d150876270850082f308241d941458d4617ea051d47f11a1007e4288b8c803b007c1f8821d003a028c974825d0492007c1f48601028a05e42c6860f0a12545c467803528ba31bc75688968c1f07740ef94f703ee08a48f5830f0fb6199a2c6c145003a007c051860125d209740bc821d07d2167c2c68ead0b1f1a8c8678a648b1b028c00f801d028a045c0ef94d103ba1804974825d02f209249b2818d0a461634467803518de225a2c6c01f028a045c0ef80a30b1a192c326909a8b1b007c051801d028a045c0ef92e904ba087410f921d14a905e61be8377022e1a8c0bc858c843b007405192e904ba007c1f486011f12464c46840a589d213b40db40a3814a007c0a2821d0b1e006c0518ead06fa227c08b81b709d216322c7c01d003e05141f488c7119602948678027022a07740ef81a501ea163430780ad061a47ac23c86670b1e496a307cf5d05160da22c6d4f506f9087600e801f028a231c46580a506ee0ebc1468891003a05141f488c71196009c08a81dd034a087416a8b1d0b1e163487a8666843b00741f48145118e232c013811503ba03ec0d281df03ee433c187830d0cca196c43286a5083a087434585a108fd029600e860f11961de419282a9003e0fa445088d10036026c05248d1a19e3cec01348a1803e0fa400e860f11961de418791931141232e2d2825d0b85228619288c5219e0eac7a993728ef300741548779003e05141f482a1054a28ec462477991962342307c01d028a231a02ececd0fb617da00fc01d00ba4ba4300825d003e0f9c3bc860f0fb6199c267848d27f23c2c76647db8c8a193415d477980ba007c1f3801d25d2097430081450552183c1508f890ef2125426784d70cb24fe402182890fb623123bcc3e70c021de459e848d090225dc2ae8667071e4da470e460f803a007c02e866514ae446ca83401f80ba0fcc1e6801f0c02167c99a913f1142183a52bc6650cb637aa450c3770d46350c1a685fa80bb00740a2805d11422b7c52b8b3904ba0b345d485c1166a1964246932a95bf00740a288c715be2ce41668b3509ae08a40cf81fb03ba0e3c078811c95bf231c15482d50cca0f9ca838779096e44644bb9463268a391ca4848a180ba00740a288a114ae097459c8adf17530aec04f8f5a95bf00740a2805d06fa228452b8b3929ee2b7c8f582bd0372182c5d4935107e60f34a414ba9828a007452b824928ca2ce4a7b825d0ca64cac5d49003004e499c80a4ba9967211e4011811d03ba2d3e0fb81b695bf0b3400e48a180ba00740a282a911420b341508b390b822b7a59cc1df165f076c077811c95bf53dc8f58b4e91430b54330913f0b860474343949703be067c432434ba05a312202ec01d06962cbc0a288a114ae170459a90f9091a133c1f3841d276609740a582bd0a760a0c02e865926563d3415d802701520bbc08880f50b2206341bb833b15bd2cd6a838667167a187492d4b2f803a05141a588a114ae052c2e083e7083a440415e81b90cca517a57fc4cf27e922860a5801d057a0514154853b0506228412e8aff276601741f38b2e80bb06e40ee81db113e01748358d30965f068c7e74aff8cca2bfc59795069143051400e82a9057a06e416a93b3061e199402f950711422cbe3bc8977113d231e330914c869700740a288c714ae0974597834b163b4e3415d809f015a0bc458e434ba66a4d449c6858f06961592597c145003a231c2e08a56963b136c3334a57a80e170c81885a10c2d231e00e81450a760a0c52b88c70b8241ba57fc66120dd231e00e81450a760a0c52b82a90296227c0d388c70b120ddc192833b0b820fcc96b83cd06b60d641aa82cd15bf42c473990192082423485190bb1e5e01a425180b703ea396c28b948a94af0b5433085c30d0e19fc96b4a3b876e0ed40fd81da919b169489148cb806a47dc46588cc918f434c3bc48c5804e068ca4848a19b9e3f1469882951fed21fe088925c8fe33f7c6fa82952031185e16a830d0575163e2c6932a8a9707ec2a44179a876433a00eca3b0039029e2b7857117f900760bc80a7003a347468b88c50d221d5a00ec0a70b1e152c30b801d0a4621fc9a54617850600722a5c0a7003a051430b87f10a963bcc1f4852323f220943c688a12a2e00840db81f703be21fe08b94808fe354142cd90df10fd185e2d086170b86194c99588c7282a448c87240a7814e05e600e83f10505029e0a28179034e029a0bcc1db00f236841e783f302f2458c86040a7803a01e414181791b42)))) (q (q (ReplayFast.packedGroup 6 0x38524d6c49b135a383a1c4c2d90076203c8fa90ef045a1f8c15e863d26c64524305838922754b66001800f25b1525e0fe84bb0b21522e88d8e0ca48b37ec9c0924499fb082c0f281e31bf637f40ef8cfca0bb417470481ed12ee37f282ec4b70c3a4172a43c01105ba031424d803d21f9520e14c8e00a8e3051ca37ce0728cb05b40b88d3b08523842996d2df1c293b960b68e069d074cb41c24bed830a44da2ebc5dd0bad2e9e21b8d3e972b01dc0ef4b5f8a164c449ad4b4d8c5618a45804ae1974e3a0a524ca87072a292255dcb5f17da0e4c5ca4ab396be0e6c1ca8b4c95632ac45598abb073e2b82558cab115720e4c565434b9f0e363c0ab8ee485d30ba41a54b93a1a22e4aa31d01b16ba517e1cf8ba4a8bb16542ea51e18176478260dcc1b021a27424a9c91912a52b7e25e8adf0be60094210545b83ca144409b545789361094265545181be2c72a22c4ab0fcd4eee05993baa58f02fc963544184ae2a7aa1fc4bd084104ee09d80fe9d831914760543da38a211c8b1c015081927de7e48ffb052a374a48ac915021627da6a9ce5722c6354aa0ed41d1b353a8e75185ce9d573aac48f501b872a406a755ca5d042225d2751c185205530967558d6b052e3a8a5e8c0fb036105d61cd817496f72dec5e4839318392dfe5e88b7f07263092a1dca2b14bd50be31682c8a84b18a45714f818c522002743c25922bd2b9e3498ae68a7b14f47434e919d2238aa308c45d0c4a18442a94f079f02054c78353fb89c615526c0c6831b014fe624284c6a7eb06f410c53eb8a120fda928cd8324a2066a78fc6b10c4a15e440047ef9c9e3f0c3f7866f1e3d4f663498d02a7a326dc2bb8bc4a0bf008c277856b20be1592681cd031c9d26d635c91f6936326d42b9856f136126d64da857717854f165e98573136d4ede1529375804e06bca4853618af226da47dc8fb19e54d7e50a857319e54d4e90d881ea1cf439c2dc534f8af64c9a9a2c7e9267f521c99bc6790b71444e2b09112a65f18a42db4a1f81be04d2119c22f04660cca13ec22f052a09f24beca1f04ae25f298dc6950eae43324f4c9e9288a2c928d9d1b315114c4e2dc867906653f463158fd0a5cb1b7c02852db80f60b52953c49301014a660f890b8a50f16549e5527f84724882918c2690ac9233e34a88cea45b285c0868cc2a43f14c465e49fb821627ea4abc53312ad3f1e7e38962a43b0aa415882608fb3095c44e469f8d3e1f62907c317254d0f6e1ed855d090147fea7e802686df0dac1b782051ae6050a6a2c56b1a8a15927e8c2590b6d36966d284291fa147de12b85b6918f12fc4634fbd88de372a7d9c39f0d2a23949df91f89b5312fc25b92e686f3080c1bc48e584e223922e7cfb30b9e36a27d9cfb3052e0a547de4fb39f660a647f651ef83d607bc7994d79806e00e401e8d78a33713a419281af24fd3b86347862b1dc13ce606f81e523350e061cf831d070138d627193d8974f2e9c79c8e348eb31d6418351cf81de03cc2b34c458c8a4b9a5d3c1c31c692d7e6228ba7073e2d7a6f0c4a91bc1473628887fea38302cc02a51ab83ce030c380519585e20aea8c9d091072647ba8c8cfc9204e0a4c7fd4e91a8a24fba743ce111d0e06f47484e359c6a06ec7124f39837e3ce28b1c2971ca142ae01690aaa2bb00b40294f0fa8b6057c0a98f0e906315c4418514d81ce04ca8a1d3ab056544f625b8561282944be100838b25b5448e76784271d89441e25b9414a1cb08fc2f0828aa1bf3b5c28b8ec4a1a7161406e8547036543061e983f4a17b176c34550ab85320142845c433083141d61e284a1081d41c60148052a0d712b46f74383863a0e0a82fc2030361411e1038146a07f008c1fa5033893e0afca6d502d829a381a815c0d3215540960fc8228a03f030c10c5017847e400e1768288a003365404f91ac9fbb51e40fc81d89f9f03d480f4f89828e3d6e04e80629ea712d41ea84209ea3004400b880e9e9b30ec50c821112c53d0e21284c49e7712ac3214f37807200ec1a44ef386923bcc01c929899431c4436684e5217116de650866b0b6d328665086a89e2f04342bb88589e1702f4918805490af0bd442b46d98db2359a77ec28504bd0f7634285670ad60f7463d4ef3868a0d240f881329da34edc8b0492b896e11e2294c92b0a511f7e2c281990e3e1f7a763cbdf073e2e1a760c5a70bed21063f988409d6311dc2b24ead8af23fa2482c527120a4c7a737c041292203d40134e638aa23d2271ec5cd20b535ee16c8d7a9c670abc15080789c6307dc0d846fb806e1bea6d0c5e72599367e01580e1037602ec0cc877900a50906120842124e600941ac828c9b2707cc28790b8935b034c01f82091359364617680ae9ad312841e2840c9abb10cc9564d3181c2078c0cc4247856e0acc12386209a0b07a472a4cfd81ea38ca674c1f3250d32de22980d3173d310e066848f0101304605e805497e31a4c9f24beb834e44ba273c0df09ce147a13bc2770ba52eb630e847a92031dcc1c248f7821a4f7a479c1172881239618e834491bb15dc28148d38a2e3fe2464c6b5062e1b4201ac0351201226e28b882c8de71fdc3094035913623dc3488fdb0f7a00d446488d30de623ca469c8e50fd200d4464889b11ee165446e93fb175a0fac46948dd8b2a1ef43f4803511921c1c9fd86b911a6) (q (ReplayFast.packedGroup 6 0x37ec0ff8dfd00ce078409b8e03007607e46ff80c3040a382416f82071c26108c87e45ed8dfe383c24d81371c0607842f68e111a9237fc06191bb0a2e384c10482031c1237f49b882df0682019c58e814b02a634ec2278f5aa3771bfc7078d491bfe126c061882d1a7617b4708809d2a3638526a4c6ff1c1e126c09b8e0329fe07dc0fe81fb1a7637f47098e09017e145c8b345ed8dfe383c24d81371c0614442f68dff29fe07dc0fd8d3b1bfa382405f91668bdb1bfc70780c32a96055409b8e0328b617b46a446ffaad2385422486ff0832382a37fd36d1c1208046fe80670412384c1028dfb2376385409b8e0303c2129c28b829f0dfd4db670a86ff26da37ec0fc8dff017607fc6fe8067040e384c70a81371c060a5c09b8e0305be00ec0f086550616385ca228754a6db559409b8e031c2a4db414b86fea6db04dc7018e1503c252d405e86fea37707ec1028dff02a637ea77cc433223535261a08e088efb030405e87159bfe53fc69d45ed83c2081410082091bf64dc46a48e12874b534c80b4137a02e534c09b955d0e2904de04e81371c1646ec77c4137a02e4ebc6fd80390152542c145954d0d4617b47028e071c2e0b74a7f8dff01820cec09b81e106a20d34704868b07720c2c3aa877d25720e9470686bd1c2615742c44ef9a02e0ceca7f8dff275e385c6fd954d1c0a030477c8b39a96e382238acdfb026e07840548d3b2aca1c5405d936d1c22559c9cd91270dca015c0288429005a3854705941f1c011c566ff81fb1c1207f470981f71bfa02a411f828b051255ac2e2833b1c2e46c438a87e316714db69b68e17275f08fcab5536d9a7655849d7802d26da38029d7c153026e557405d81e12ada014400693aeaadb559401b813703c202ecaae9239236e37f417182011c11559e69d813701523844ab3850f0a22384c705820303fa37f46ff8e150176507caae9239005a380209bd56d1a76559409b556f8e2e1e6c208556d9c2a027487f46ff8cc63812120c4a91c2d04de9d98e151a7600dc0f085c50bc2179c70b8e0b095204dc6fd820503fe081c0fc8e091bfa384c6ff82e30d7a019c05d86fe826f38542f08e170bce382c2548d3b298604dc709820903fa0902a61c3771c0d09061208dfe826f382c28b8e170b8a078419d81370e2e1e6caaf8413009a004400a8b1d05c6530c704556b815254dea9b828aaad343e469d5565aaca559e708938102be07e46ff556582963854ab1c44d0a85556eaad8e04aac312a424f84a51c16383c706843b2235557e28b841084830904aaec33b202d556e3318e0e8483385469d80bb1c1202ac9b68e010532381470386571c2e3be470585e704813be60f082e309523be428b8e13040637f49b8806716393be64238ef90022104caacc5c527654db670a823726d9550eaa18e0aaaaf0cec14455558bce3852aa9cdfb0a2e384c14282f304120ed2aa8c2050291491e16d82e31c0a385c06c84b3248d553e0a58511026238440f281831bfd55366fd94ff01a246b402f8edd01a2017c8d6814b0676061470890f929fe37fc707954d0872382aaa6c0c328b6552ea2b87b90e2d498606a926089e7010c1b0868b248203e486784f2aa930f14207401383e200e41a081390f2a477c39f8013050104e6006800f0271551e6fd83631c1155161b18149193b03dc64e55439e3238428ced19d00a955062c88e12aa7f38347a98e0aaa7b052c0a9953b828237eaa88c5172a2154e6a5b90c92a6f178470a50fd893a43f2a9ac2090b2154ce30582baa17f1ed43d88711217d54c632b8e14aa5f00fc06880ae9cb7384c72d850d0a4a3842a95c37f037206c272dce1328de1e44020814b0162103400880091c0e014c1ab83530dc6380c72d8e089b5f079c16d87e680830104292952f02d305a4703452582e2381a020c16f008110fe25985908083059c0208e0f1b5e38241af8367087e382c25489ad05ee385a21fc3d7087d01060b680410936126424f8e0b1c1a385c1ea8f532a561a8c2f98524aa5f125c0c8835b069e0d4c7048daf1c1e385424d849f1c16385c2ef9272aa5b45d424d849d1c16525c7094daf9bfe36bc06c80d31c0a34ec0c883b906ae380c14b8a5c9b5f04fc0208ee503220d6c1a78daf1c160f5c21992a09b5f125c2548daf1c2d54ae24b849b093a127c7058e131c2e0f548968059222d54a670383571c05549e9208026aa4b381c1ab8dfaaa47195c70b55218f6238e2a52d4a52549439616b82d905ba380c8728e16aa3f109470884232a3b5294030551ba94a1c6aa89c0cf22ea34eca7a8299005a5422a88c1491bf5542ea5880a10872009489649ad894e26b47095509817e0152a7fd10b1c0d53ee06284caa9eb109c2128d3b22123842a6dc2f10972187432847a3818a1e8c3d884a9084e132aa69c3571c0d53460b790f6a98b0aa413483db896e0f6aa61d017296f0d44703502d9d9a0dfc1c58dfd26e2066c8d893791c26052c81681b9044237faa58c43900bd529e1db8dfca90f07840f492e58bde384a67ec27f237e46bc00192e497db0a5c70a8d3b17da11547074bed8b9a12a40628e15293234ec7038bed221638446ff9457084a1ed48e9840f08220f14a43850d1c1a33f470940e98b9a12a48e9873f081e005c07454a5830a381aa4cc0c505c20a5c2138de0a0d7123483551498caa) (ReplayFast.packedGroup 6 0x557401c80e91c1612a40f5808f00ce47d417687e30042065c1bf82b31d9a0af4305864301d2382c254808b1bf607ac0338039011e0e541844197811637ec03381eb01ba023c58e814b00721be438f8781032e37fc0dc822481d3022c6fd880301d2380c1a08e09067604dc9ac40e9aaaa03a2419c3411c3a3822074c0230842022c6fd808f01ba008c24b84bb096a12bc7098e0d1c1e07cc03486ff1066471420e80e91bf520ce0458dfb0976384c011850f083a10d47084803811637ec04780dd0046200c24b84bb096a12bc7098e0d1c1e07cc03486ff23be143c7088833086a1072419c8030976384c0458dfb092e07cc2578e0f0dfe037404784b51c1a01a48ef850f1c222c740a584170a85200e01190fd22591f866d08e148883110402a4443852e3044220c00704f103a60748d3b2702110470a40e9a9fe110c6a48dfe8117022c07487a985e2385a074c08b01d21c9e1728e0481d303a4701802101ee03e470a8e0706ae0a342f290bc81d3022c04f80e9052e2fb469d8e0b10663852074c77d0e4e022c07a8dfd00ce023c3d48e13095603a469d94ff1bfe00ec3be91f50eb60bbc1858e088f531ea424f84a91c1e357470547a980761df4393808b01ea37f4033808f23ea1d6c1778e0901d234eca7f830b1bfd03a6393803b01ea37f4033808f0f2a022c0568023026e1ea470585cd01d246fc19d94708f53108489685c50846492a393c08b015a027c07a8dfd01f203dc0478023003604dc04381ef03c607b47098dff1c12445ca7f8e4705e6385c69d8e051c060a5c3938e0b1bc252642148e0f23763842393ce15224a10822ebd4f51bc234ea045c08b1c1204dc1da82b586a6381a0cdc49701ba008425e84bf0972382c7098e0d0aa2066c1e2872681170ad4701803b01ea37f403380f7011e00841c881ed0116161c2eb8497097a12fc25c87011c16384c70687a90aa20f1482384628baf022c07c80f70fc2175c70a47e1811603d41c880f700421f84706861d16711f86011808b0fc250fc705858701ea37f4033808f03da0ad4701803b10061c043d483c50ca204dc305909308c51f86045858701ea37f4033808f03da0ad4701803b004603dc07c88030e021ea41c880211c263cec70685511672182c23183c50fc13cee30e85670901200e9d68e13094e1f86a1f8e0a8b0f006c09b80b10dfe02bc2598e0e811703d46fe81ed07220ad470180f7011e006c01081371c2e3d6c05886ff015e383c25784b11c16384c2e686bd0116200c79d408b8dfe383c2588e13095a38342a8808b0fc2161a7adce17265a03d46fe8067011e07b415a8e0300764ebc8fa87e300463d6c709921d0b9a48cc705521d8d7a0e4407b80f5011e008479dcf3b208f182c59c4f5ba75e008c95a8e0b1c0e0ad470185cd007603d46fe8067011e07b43ca86e323a64874823814b02da51947ad8d3aa43b0ad470185cd007603d46fe8067011e07b48fa9197072203e407b802106760d6c14091bf0d1608bc5f6942d1c0238142d0921d27194ebe25484a52a7d4cb670b82b51c0600ec07a8137265a4ebc24b84ab2a814ebe30585c51c2e37f40f68067011e47d43f186430d7a384c6d493ad826e1642996c0f5072203dc0108b39871e0aea15ad4d305691c9e231837f2a651c86010828a856b0084144408f811e0b5c0108289011e0ad470b82e316711b36213951f1a75163619480f506c60e3a15ac08f05ae0084a9b40918bd61632047c2d70036008409b8e0305b23814047809124920ad2048ce0305be382404780912a6a384a048ce0305c2385c30e8e0d0c160b7c7048091071637f41bf82d91c0a04dc16b808f2a5e34ec00d8e471bfe025c06e80230aa2066c39087270dc61ea42318009078a382c78c946b1c22108c96640919c0604dc16f931d1c11023e70182df1c120b5c09b83b305c2385c25c8e0d097a382c1e284bf1c26006c16c8e0505be382404b8091011e0374011837f28fe0e2c6fe855103361c8439387a908c6182c6aa8e01045e1b34016932d1a754e8e0f981ef03d237ec6fe8dff01ea04dc0b48142a5430094919c41d21fb10dc70a4e1b83d243f221ec62f045a009401081370b8a16ac9d1833b0d460a142fb8e030286386c1708281029634ec8d786df087a383c37f92331c02170421b92912236125221ec43d25414e8e0108137029120be24f84a91c1e20bc7054adf83e200e437f86df0f22048c00680150fce0b7c16d8e031c0a4e8c56f8d3aa747553480b51a583e200e437f815327364e8c36f86e30f221c34098800d002a469470b8adf95be382caac8826a7471bfc92080530846109c7058e150bce10729cdc1f100721bfc0018009000a00b40988e010e2e1c449d6879b0b8a209c70585f31c2e469624f82e30f29304614b8c10a1a7143c0aa803b00d207a424e86ff026e0b648d28701274647140dc87e521a637f29b8c2f726db04dc1da52cd81764a760af8052a37705ac8eb4847908e10326a4c1551c2104de70a81371c1602ac1e6929c8e2b3814a918e148dff02fc06187148bdb4b3470a41378dfe383c09b8e03007607842f68dfb040a07fc10381f91c1237f47098dff05be019c0618d491a76109c87e4f5b80a600242074d498bda37ec6a491bb02de3d6a8ddc6ff1c1e17b46fd82071c263844212850d18bd352637f8e0f0bda))) (q (ReplayFast.packedGroup 6 0x53fc69d8d7b0b8a022c6fd808f0072005c009829108c64a3c6b4905d1c1909ae0248e170612380c09c8e13003608d46ff94ff118e34ec14b8e04846b004c0248e1708c604e47098291002e03a4705808b1bf6023c06e81e5105a47143908d3a809304e470980130522005c0cb8dfd01d2382c0458dfb011e037400d8137009238149298e0f046a37fc0f2882d1a7654bc06884b7235a38340a58069238908d611a80130272384c00d80491c0a0c2470194ff272234ec1888295059a380211ac0130272384c00d81971bfa012470292531c1e03a470583091c0617341488017011637ec047823503ca37fca7f85d6809303a470583091c06173409c8e1300260a4400b808b1bf6023c00d8bed046a07946ff94ff25da34eca4c8e0e8027005c1848e0301d2382c0458dfb011e01241788e170b9a004c3a340498efa1c9a00bc1391c26005c3be87270521005e0748e0b011637ec1848e030272384c0cb8dfd01ba006c00b81e5025e37fca7f82eb1a760b9c70b8e0d0b9a0f1402492ed1c1e52644138e050f2e4e4489394f72a9e381a024c0ad24cd005e00b8e0905de012419d801726da3822024c0171c1203a4705808b1bf6144470881391c26023c06e801b026e146c2c38e1708c610fc1759117163a54c40a592a501b5005e0748e0b011637ec2888e110612380c01c808f01ba0d0428d85871c2e118c3ca86f9163a1b8c39f814b002e101c2048e1500921104321404982960c24701808b1bf600e406e826b0d9601249528d3a802f022c6fd808f01ba2c740a580390f2a1cfc8e983091c0603a470591bf0502005c70a840f009e190e89b8d3a8b0f146c1848e030272384c0cb8dfd01d2382c0458dfb0072023c06e801b0b9a161c3ca8b1d237e474c39f814b17da0a04702801724a6103c7078427227234ea2c3c1391c26065c6fe801b026e01a470684b70ac244c4057451b8272384c0cb8dfd026e02b428d8069292a383228dc2e51c0a0c24701808b1bf600e404787950e7e1ea40748e0b011e17345f6827e86130bb40cb8dfd01fa008c00d802105120a2c59f85db1c290bae25f926685cf12dc8894291803604dc05886ff015e12c47074139804204e470182e705e6555c09c8e0305ce0bcc0458dfb03e603a47058517032e37f407e80fb011e03740108ce90e2e1e6c17591df00d2004470684130716171476682910c3e0d9434542eb8042146a173c1391c06008417583090efa3814173851b8c86171414543099c1203a470580dd011637ec17581391c0607cc28b808f23be0bb42318e170d7a23a2175c1391c060cec01090028273022c6fd81390682146c7044139861238140748e0b05d6385c2e682e5011637ec0f98517011e0374321813923bd146e1848e0505ca04dca6443a382962192175c3091c0a0bac1d18463832e37f4011802100d2118c70643a3861238141758587011637ec0f980e91c16145c04780dd23be0cec1a093711c110c260458dfb03e603a47058517011e03743be83091a7653fc6ff851b1c2e0e8c8e28721829605549528e10874700840348e0d07461b3630e91948a371df40458dfb03e603a47058517011e12062e68bed04690e8e0cb8dfd01d2382c0458dfb01ba0dfc1c58e09068233a43bf83a286131df40458dfb03e603a47058517032e37f4047802300420a5c11a85cd1c2e0c240348e0d05e2118e25c861d057606bc2404309811637ec04781f31c0e03a4705851701ba471475791de846b4bcc7a88412832f065c11a8e170612380c0458dfb03d6019c0748e0b011e037400d813705d6161c23180af2a5e035406c8d3b1bfe383c0a9849b205e2c74709833b1065118e11a8e17011637ec0f5806701d2382c01c808f092e12e425f84b30e0238347098e0f0f360f1428b86cd0819065e0458dfb0612380c0cb83411c120cec28d936c832f381428d83091c0603a4705808b1bf6006c09b81971c12118c24b849b135a02bc8ba8d3b105237fa231ce050efa08d470b808b1bf607ac03380e91c16023c06e813723be145c709819b897e16420cbc51b0efa08d470b83091c06022c6fd81eb00ce03a47058039011e006c01081370e421be48b381970e3e1e9428b837f1c26066c15d80af0c16187470683c508c6151c898472181d2382c0458dfb003604dc24b849b015e383c06991751a761e746ff451b8f5208d61848e03011637ec11a87211c0a1df428d83410e8f0bbc704472185ca08d60748e0b0612380c2e6808b1bf6037400d8137046a1c8405886ff0c8602bc7078341096212b47048e131c1a49949284721811637ec1848e030a360d04704823526d9146e0748e0b0952022c6fd81eb011e019c01c87010f3647d48cb83091c06173406e8b1d237e0a045f680171c0a103c211804f220234ea11ac0e91c1612a41848e030b9a022c0c98dfb03d6019c01c808f01ba34b419d832901fe137432191f50e022c748ef91bf232e1e6c28d8bed0502005c1178235081e1d1c027829c8c8703a4705808b1bf6037400d813701621bfc0578e0f096212b47098e531c190c26176872100420c2417994b705110c2670a83090dfe1df4aad43099c2a176c2f0955d01d2382c70b84a9011637ec0f58067011e0374011801b00422c748ef814b0a2238441848e0524062cfc867844d0a810c260458dfb0b8a382470a85e11c2e) (q (ReplayFast.packedGroup 6 0x4dc0a4814302960cec1d28e03001202c41758d3b05be023ea678e011a9a385200bc013026e050c2928013026e05240a1804102960cec00480b101420bac69d80171c1e45d406c8dff032238141ab835306b60d3c7018e0924e60a5c16c81e70b8a33f200bc013026e05240a1800901420bac0478e17002e381406a819106b60d3c93985df1c29023e04780171c09023e1758013026e050c0a480090142026c06a819106b60d3c93983d7087a009a00bc2eb0986004c09b814300120be40b480da8013023c7058017001212ec9d18e128013023c7058017001237ec0f88e09026e01149b94009811e382c22080091c060b641758d3b052e004c09b814902860cec0a580950dbe46bc13f85c5250502560478e0b05d634ec22080091c060a5c3be805708464a5200bc017011e382c22080091c060b641758d3b052e1df401b83cd012a1e540348e0d0272171496c81978846446a09cc08f1c1601a470684b50bd902560478e0b027244b409c8017011e382c1758d3b0882002470182970efa12f425a8e171c1a01a420e85c5012a0e24704413985d634ec22080091c06023c7058423086a08d204ac0170882002470182d905d634ec14b877d006e004c09b880f237e001c19d8341236e10246fd4017802e0a4470740178272384c22080091c060b643be82eb1a760a5c04a8017032e38240478e0b008a127c88b8e168523023c70582911c2e129477c8e0c852304e470984410012380c16c877d05d634ec14b8095002e065c704808f1c16011488b41398882002470182d90efa0bac69d8297012a005c0cb8e09011e382c0228137093a12ac2518e0f1c2e383417b91c8802f023c7058045026e558470b80171c2612742518e0f1c1a10ec8e4864d26ad025600981370271023e0098137011e02541488139828601040a441278676004c09b814b024e54ea094c14b002604dc0948138811f0024701808f1c1e0d8c1758d3b08820a5c16c84130efa1b242148e11002604dca438dff090237ec0f98e130b0f12c4933448182d6050a209c0091c06023c707836308820b641758d3b052e1df40098137052205240a1833b029633f21b1c5cd05d90a460478e0f05220bb68a48e168503129c1404291888200247018dfb011e383c16c877d026e12a4240851725c90a0600b8e12828300dc3f387950df64a3c36f873f000e015c0958278811f002470182eb1a76110470a94990ca6385a004c2ed0011012601383e304c5002602184410efa0bac69d8037026e002470791c91c1a01a40478e0b009212841e282991c2a45247008e071c2e4ea48da8d9506ae0d341ac82dd0b8a176c7048dfb0d1607c43ca91d3081e108c214948d1c21023e0048e0f008604dc92a40498012383c02181370092384c2588d9080930024707844105d634ec0098137009210a48a48e111c2e023c14881e903e637fc6fd816b0281023e16e83c5094201a43be82eb1a7600dc00981370f2a474c0478d8306c6104a047c2dd0efa0bac69d803725721b7c00981370b8a4ea470090ab0296475c6ff82812a79012625080690012383c220877d05d634ec70a91491c2e0b7402486cf0df6171401693a91c0101261758d3b002604dc14881f503e638246fd804902821b7c0a580568013385422082eb1a7604dc0478e0b09364ec42e285e10bca176c70b82dd0b0e002414c8e011c0e1e8c8da8d9506ae190431e8e09069a37ec30586bd0d1607c470986d31c1a12dc2ae923a80131df41758d3b08c6002401688271c021e642e082370eb648f4130458789360bac69d84270efa4b12220c4411c09146e1358dfe88c7109ca8444418cc2385221fc295045e00b4a84825b0e761b9a13ec27d005a4672204c14b0281090e121828a86c75494a8842eb85d63852184c2dd0f290bce21c92ac85d70c2470b82eb1c1611141e68d3e85d74b7c70290e505e637ec22a8e0f29fe37fc37f80111c22115ca8e4011893607940aa84250a220bac008943c86134b7c70290e508aa383c37f94ff1bfe0bcc6fd81e50072127c1848e0b294a38440aa94570a2242fa175c155084a0baa184c4450612381c1b18e03088a522c96f8e0508aa383c1798dfb29fe37fc8698061030a38421b1c4450bce4d9c20f4309a55a384a179c013026e3b940a142eb83ca1444423429183e607d4aa3428182a65492135ce0706760d5c1a88359069a37ec8d28e08846b0a5c16c877d002604dc371873f00ae110c0a59381067605020cbcdfb03e2491209cc1431bf503a61e68ba6811f179c950828a80931c7438684a50c5e116c80b93b306760d441b192e7009237ec058902c81170b549b1404985e6010c3c88069026e17142f385db0bca382c01e83c50fce103caa28dfb1b0607947098dff29ea4bb4707401b802e384c2538e0b094638341ea849725aa37fc69d81530246062448f4017826e125c2c8401381d2382c0cb8dfd0026129c2508e1312ee3832009c1971bfa022c6fd808f01ba006c09b81391c26005c00980491c2e118c25f80af046a383c8ba925301a637fc7028d3b02a6213a11ac26b046a37fa135c26b0026012470b84630272384c14880170612380c0748e0b011637ec01c808f003653fc46394f51a76381494782810f321e6c8cb86e90886049c02b428181d2382c1848e0329ea006c0248e170272384c4638e0504d6) (ReplayFast.packedGroup 6 0x15ec2be8d471701068600e812723f2206c3de86a316fa0fb45b6812907de2dca0b4c3ed003904a626f8527025105263409331264e06840b441298aea13ea093c6810d1a338409481270d4e206c3af814882734c9409c8f4682931a8c5c7934925d1049e3408ce1025223446708127198a137c3408129029105a66d4859082931ef46628d1109f626d45504127824e1a8c5c786830d0233840948d6710361dcc61d909117ce4c9457d813986f25282093ccf719c2049c340812910361ef43af8405198a04e4688814187de007209cc6a3171e433409bc257154104a6293852b0a5e331463588f312c5049e67086a3171e1a0409390d10a46149c9888cc4824f43544b1409b8562009a04bca170aee330a04ad47d1985023e8fd86be81171a1c33f836a809712740fa87e6808300fc227951680370304184401781864b2a009c2831d65003e05d889a801311a49734007800e0ceca61400785d6003c00380090026381406d82dd05d9004e0458e090082380c00d80171bf60bac69d800f1bfe054c00480b1002608fc0258dfd247200b470082cd04bd022e00480d91c1e0104701801b002e37ec1758d3b001e37fc0a98007012e024c05882e32736385c02886df15be528a025d397172a4d8a020c041000d006e003801b1c06010616c82e10e29006e0078dff000e0bac69d81370036382416d92471c0a383c13590168037001c04b8040801f001c00480d51c0a0b6c70482dd1c2e0b64a9c8e02800f0024003800f2a5a006a007c04b1c0a0bac69d8297001e380a00dc00705d6012c00480db002e006c6fd400f8096381400382eb1a76003ca41404b800e0a0470580090142027c09b80d9105e383c24c8e171c1a0f5494d8e14801f08dc004809f05163854a0f85e10482382a003c04b000e380c0078041a96e005c6fd80090162027c1758d3b05120a3c8c48e010532381470a80d901aa179c7078dff1c16554c416400f800e380c025800f0296381c1a88374801f023c00b8dfb03d637f402580071c06003c020809506ba0d9404d823f0115026e004809b0026052204ac08f002e37ec0f58dfd076e012a047c04b000e380c00780171bf6002405882eb1a7600dc8db8005005a2c74700833b0699003e00b8dfb001202c404f82eb1a7604dc033808d000600346fe805107161b7c38692a30261001e1758d3b000e380411780090162012c09c808f0dbe46bc13c833b001e09ec00b8dfb02820edc59e81eb1bf9003e0038e01045e04e404786df235e09e4025800901620bac69d8037024e003c3f3408f800e38041758d3b005a04e400b8dfb001202c405080512702054c6ff917508c6023a003c1390012026c009809502d21b7c00387450e7e465c3cd812900d249fc706412985d634ec00480171bf6054c6ff9175270202c401b8795281604a47098dab1c16109c9468462800f04e400480171bf60bac69d809502a637fc8ba81690dbe001c75e8e06800f0bac69d80090136004c1168007004e118c1e68e0a82d3012c1758d3b002e37ec09c8009016200dc8d7800f0fce07ac6fe838b0bf9003e033800f1bfa146413c40958272012c00b8dfb0012027c09b8141012a07ac6fe838b0765025604a8e050272005c6fd8009016202841758d3b006e1f9c3ca91b7053e1b7c39f800700ae09ec21184070b8a107c7054141802e37ec00480b105d634ec033808d1bfa14648d040958272012c00b8dfb001202c41758d3b01aa37fc0f291a10676010403394a68083005c6fd800901aa37fc0f280d91c1e02c405082eb1a7600dc3f386df00ae010404a413985d634ec14b8295027102562139542811f3c64705404b802e37ec00480b105d634ec704804b1c0a03546ff81530282380c1a0808e809702541758d3b00960a6414b82b51c0208dc701404b801202c41758d3b006e005c6fd8e0903e20a443ca873f0e221f9c39686df014205a47018341296a46fc22182350b8a012c23192831c1505a604a82eb1a7605a40168e01069b08dc00482df813e0a220b4c095002e37ec70481f105d634ec01b800901620a443f386df013e004c09b91b72a7a37fc6ca81691c010a46004809b002601a4706829124fe380215ac009013e0bac69d82970512380a148c095002e37ec70482eb1a760a640a08e03068221a20a0d017012b382404a8e030282004c11f80691c1a002404d922082d30024050816884ff04c48cf90aa82830cec00b8dfb03e2002405882eb1a7600dc3f387950e5a1c440a08235802e37ec0f8800901620bac69d8037002604dc707917501b237fc70291db07721e046fe952b23c1050600b8dfb03e20bac69d8037001202c43f386df0142026c00984c30282381406d8e07069a0d640a48e0102d3544c3f08e0a829308dca93414180120bac69d80d50a35025619d80171bf638240f8800901620bac69d8095296a533c14b81399c0238546a68e04812b0cec00b8dfb1c1207c400480b101420bac69d938102a637fc8ba80d51c0a0a5c78c8e0b084e0504001800f259e3042020c42b02be015a00bc013026e0524a9480951c0a005c7058013026e05240a1814b001202c405082eb1a760a5c02083631c1e109c02b86df0b22396a020c0951c0a0b641758d3b052e005c7058013026e05240a18041001202c4a3786c8812b004c09b8149012a0ad470440958026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xacc15c82f111cd0bb617683091b1a0a547b8430985320a4c6c542ed9eca362414b8f6285d7311487d9430856b192495f42678e72099c2998caa853f12b4247847c84d712dc9c742678e72337a118c23112c108d645082351cf605746bb423582ae05446af4231a9ae252a0f8d32b218218820d0cf0f069505262bb810d288e140a096c62d00da15e48704127864a04e2073c68d0d061a042e28127034207c40738139029204b411882350a4614bc9888958846b049c2e286810d061a340d081f101ce05240968231027236e467783ef18c2108c00e4231857a01e430586af09c615f4118931f10720dc440d881904f60e441d087d50f8e15c41c7851d032638ec1e287a68463148c297826b2622099c1f5895b129215c47c2412d82921a0434180e7027207c4093812d163208c4291852f262224ba118c57d00f21a0c01a931f107209ec1c88571071e2be40d182b11a8104b60d0831502921a0434180e703e213d409386af03721a3411a931f103620643af87d50ed21f1c79b829f09c615f46cb88050a3e20e428e812d07220f241998335071e08c4019810f03261c0c71d80690d8d0a7e09386810d0607c40738139029208d498f88250f1a20643b490d710361d7c15481a1062a1a342e288ed19e6309c84e90cd267245148c18e75018218dc097827284f7138ca754235806a148c13583e1054a545a0a4c6810d06039c09c8cd303e2068409386af0d1a052440c82350736307a0a4c1490d4d08d60d083150d021a0c073813919a607c409386af0d1a052413d823518dd09ee18a814927cd08d63468769068e435c8bd81f309ea06e434081010066037c285827b0a86052c945414984d60fac1f78c8319b218a441840e783e2068409381b90d1a1a040a48bcb063a0e7c11a827b02024ee46b683eb07de320c66c862923661abc8f688170eba039c86b917b0d8212ac3ef854d223d09ee34686810a16148c21a844d263e202c40c862f0ed246042fc4235846a09ac9ee931e84d7148c9889480846b13d40dc82352622142ca40810127c908d61cf831d0a46150c41c93c327ca052c0f9803301be4a2a0a4c1f10342049c346823504d624dc29790d5103620643f487c71b2e2f4c0a0827b17be2f8c0a48bbb0c5216ec11a81f102822f7c148c257149d09ee11a868d03e205047e18bde84d708d40f881a1024e1a0447993110a4609ec135857b0aca0a7c1488be2853f1a040f888f3079e05241fa868103e223cc00e426b824e06840f882350d024c44291931f1032435c1354291803a4f645ef427ba63e206486b8bd30afa09ae7158ba4846b07c427a81a1024e06e4340831d073e08bc11a826b2622148c98f93c31072206c097812d0afa1d7c3b98bf1070a47b40cc80331aad09ae1cf8fc704d508d60d08127073e07c4340823504d7202441c883d0a461d7c773850a846b0684093839f03e21a0411a85230a1e142c08093b8846b1a0409382350341099e291852b26220fbc4a241f18342049c341868104d609ec09c81f1178a0e7c11a94c7073e0c7434686810af6143c2b38347032624043b54235873e0a420f8c6810d06049c0d0826b04f604e4293931f1032435c0f888091c56517a0f8c1270af607c40d0839b073e09ec340868302722e920f8c27b0d02159c0c98565024e09ac293931f10321da434186a3034207c409c829f046a202c31782b505d6099ca5c42eba8220fb45dd857512090ad6293931f10361dcc1c1429f997a2f7c763917f05234c7c41c881b0af61dcc2b3828183260e1213dc26b03e2049c3518683050232f4677917f0afa4c7c41c827b1d8d0a0611a826b0342049c33f85c304920a048cc93cf18250a062938c6e846b049c8fc86830d0209ac0f882350272180413dccbd29da33ba11ac12723f220643b490d704d607c40d0868d0d0209ec18e839f046a3174a6385170af615f41408cef0ace064c73642818bc61a8c301853b075e41f213dc1f10c022f7a135c1f119b21804544826b183e068413d8b1100f20c048c98bca84f706840938c1f073607c466c8cab006a1a8c346867f1196170c1bb8249062a3e343b08c6f0246082c14194d71dba04449f9426b983e07c466c81271afa0924544826b16220aa48af8bca84d709240d08127183e0e6c180929e84bf0ac49f94241a0320d0479741f18d1a07c47ed4235868e143c40441f18342049c3b98381024e06840f882350faa1ef4357824104be2c44669856f09c21014141827b04d63e04641427b8f7a42a2135c07d03ba064c97a84d308b6541a12fc7bd0482049c341852709be4c7c12f8b19158615f42b790e884bf137c29387bd0342049c357826b055209ec2be825f19e509ee293931f10321f1c26f86af0d1a1a0c41c851f067a1d0c2cb87fb21d233ca135c40517a509060d081270d5e1a0c34082410252149c26f8139177605245f1825f8b2e2012120c139179508d611a9199298e0e6c609423599561dcc3af86830d0204e45e2839f045e252c8f883850202064c2b3856b096e420a117c39f063a04ac2978c5c83e31d7c87581a18d4606845c381f103eb3f4455b41f18d4606845c3812723f2206c3de8b7d0d1a07c45b9852717b62db40fa8fc3171507d63518b73029252fa0f8c6a303422e1c09391f910361dcc5be868d16ba3f0c5c582a91692406c9a194c70326) (q (ReplayFast.packedGroup 6 0x3c8c1ab905a826b127c2654119a02e0124227843921f2108c11b803f0676046476790b5213e05442888a1f04c61c5c1f183ed0f3635a4856858d244104669d98155089e108c01f85c5050e046424d81350e2e1e6c67e880f082214447d290bb019e09aa09acce90bd60cec0aa8049089e08dc01f8289026a4e240a5826306da287c28881231ec10db60918e88826b3a4c7d280df02a2144409a4289a36250340a5851127123e9208ccce90bd60554024844f087208dc01f8f9921463b14067910b0232098a091c3e327e603f459f411987da0f8c0a886a302462eb441493f3167e42641b680fd0932445c7af91ef214e143c2a8811882ab01242278439084600fc0f28289202e0cec9d985c519d217ac0aa88350e2e1c443cd873107b6428c20f81b90386399c16891e487b7171424d8cfd101e10441e7861d0a222cfc1ed90ba82ab3b54762849b02aa1444ab74cfd89363402144d0f9084610e484f844f216a14440248ecf239a1c5c3cd8d69215a00fc11b9221079e098c1f6858c809301241448329046e33f49d94d018822552428890b0809308dc01f804899fb03cc9b48262851343e411b918705120bd43334ce9a4be10e46ad435782da0d5c8004c1d8a0e4452608c6af0d6a2fca3bcc7610ef22cf25f8c0a1013a16423f6c7ed1bf12fb62bb810d0b95010e021802705160a242789368812312e430a941509e202425d6c4b91759163680b93b30d4631c4a188ecd08fe16340d78bdb89e203fa5e9c067247d214628786c89067214441989bc8ffb1ff46884bc9a7ba1a9a5d3d0d121b242725ccc269262d0b7e16f805e972f00fc8ff4b61a0ee38f47fd436383260d8a44bcc71112d0d8e067803f06c611d42b4856b222e2d663428620967b00ac05d815900a12cc6a408c68963b181c4634adf8d061a1c2fb4ac580fe12524fdd4e31662189c69049ad849247b24d5c46f25cd266e1d285fe9233064c48c4999865249723b8c3930ee20e0a4b1c69529d125664ed857318c11b5601891cb0da9254e0ba8bb692a3033c02f494f872a245249bcfc520460a4c7fb49199db60ef248bd10f031124561de920523f1240648c8953020e27f246ec629088123464508338918f232c9f948a1937a04345e4489b8b8249e2428c999106720cc42889d290d344fc08f4851873e266a424c0b32799211e423810713f5211e4a8810d122d0e0e1c9838290670e541c989aa906320b41ca93d08e7f0c5c12b873e905f15dc08693bc905b304c2bb89c890530ca49f94827997a188c66047e197fa3c5c4e047cda3a24d0a3e5c2491ddd1f160dd9028866f1f1419b47c981ee554202ec6870d061a249d5805c8cef42bc8598e711be612149dd4045848a011228ec4e30afa1472022c5392236107462288270a72446c89684bb262e0c4c1fe80450f920fc4a3f8c710cee346466f86b309c61f2c5f283091a3a30e468783950b2e3b423e5cf350d422e6233bc5230cee2e5c35388190f8e3374271851d0afa346a33bc5230cee3364a398d028cef1acc291869309c6359c40d88190e861f1c2cb86770afa34423e4d11b225a12ec98b852307fa1f2468c8cdf0612347464b86990f951f2629183fd0f92346c66e857d0d1e138c3e647c987fa148c3f0841d28d61f246418ce10ae2189474d47c98d66148c18983fd008a1a4c271882d193215f428e87c90e86165c4148c90905b1acc2b886251f991f2e27187ca8fc331a462f8c6b18ce313c34784e30afa1f2e3e587e090531a1c34186010bee31c480b48278a7244b488d84bb262e02b420e946b0a46334c67a8c45262e33cc4148601104d20a69ec8cee904f1a1c34185f705760c9480b48178226009a365c1e30d95146e34b851a8827078c209480f894e557a008c0c3002105560aa945a9007030ca2b47fb88d6417a3f0c5711c691f7e348945c8f5307f411447a380423eda390c6850e41072e2bb81ca86c700fc1b1479983f246ea240c1f909011e0605990708eff00a48e0477d82a2364a3b0c1bb1a611d760218d9083ef073c0fb474f83fe463a3a3c0cd254d0c0ea4e83028e8b0ca46b9473f8c464c3a39dc69322c91ce62bb92f684571a44115472781821e02390c4ef16c11c563158d9c8dff18ac3a74327864e4c3208cc1192171106688d841909291bee06480808da710cc94b46cf81922122365c0b527e91b260f5914c8d830f3c24883f48d7f0e2c04e809f22d22b140778b948cfb158488c464985e21874980464382aa39f2320c6811ae918de268864b082e37aa2fec1150b5117b67bc86ac81b71a84203859504e2175202cc05900ee036a22cd28308b1179e27488f28bc30404a3b45df87260e0c0dd8eb88bb714bc75f45d784e240322e9c10d11b906c63448325064e06c442845259e0e371a28dc5990c62174a28ccc1d021a274a281c1a7238512d607b832e88fb3dcc77a81531b59110e34a92008883095c7b5443d8c560964944443b83ca086220fc15b203d104e0ac8d9e88130ca419393f287af165434e867c87930c5c7eb43b39a020fda1d2c3d722590e86010802526460fda1c4c915021a041c4a743818aee3b621bac6071af90dc630385c286cb0b349134363819e4fda1aec393073e2fea1a8cd0523c64b321a6c4a326f50d2e40986710b6907de07781f703650cf65a28b58861347ec68e42b3804a) (ReplayFast.packedGroup 6 0x3f2e9e094b896d715e42b98b6a827706a409d4fc78ce64bea521cc6f148519ce33984fa9f8315dc4ba4fb78aee28627d4c57713453e7604881ab0ad53e3634a8315021614cc9f34f338b7e3cca7c1cb050ade2c627bcc07b0929077e6cf81de9ee3167ca1c83cd28d93d8e1f48f629ed729bc2bc896e9ecb15d44b64aad8d622ab259bc691166d3a867508a389ec7167c7654f618a7606327afcbfd0c5a2b42519c0cb14653d6e151828a9eb304446e8464d8d46193414385f69ea318945f64f3b983e149c6094f039e0627ca79cca130422257279aca130af2324a799c5050d153cb663d82689e4f34248b94f0f9b9e3acc0ac8f8692a306344a8818a9e0f169440b44d789ae133c0574ef9814202ac1134ee7a63e255e40d8773072a4aa24a6c94d12ae32b2772c1011cf539de29c8e77269539ee73d94ba9dc72fc45624edf87c2367276dc0910ad9098601282608ffb1ff46774ed99a8e12dc6a24ed78aea32f276ac187031614e402f4d4589d23512768c57514e53b3e274868a9d97353459f4ec789a213640574ec5a42630ca75fca011e2e32aa02ccd9f015e35b402c4eb187523ac275ec3ab071d3ac61d580ae923b14ac29a891c9d5f0f34a354e8b9a9a142c1f288169a7716242c882030ad531b67458d3b18d93a7e34285fd0a153a4e40b850a8287081c0a14e9181221592745cd3b0c4a3142744d3b519c13a0625783a49cfb08240574e7b9d3e5132118c573046125362978527129939de1f088169ce33f3c1b94e5b850a05125edc1a517b5394e274832707d60f840138b3f0b4e1e8a723c115004d13f635786b11a450cde26f810d066e13f271ec577142138364df857917e9046e077811a838f071c16549d59c1a27544ec4e35903e39ca2a4c81921ae206c3af81a71c5615ec992868929e215246fd810127bd38a60a68f389c2f15bc27094d523e138565b38c689a6334c462b4e0588ee18825cdcc610afa317a5b3cc6b1762318c3ec8a6896a701f40ed47719d221dc42bd81931a8d254e80b941086bb381403e8e0682eb05d45a9817506ba2e6a0bac953072605d45b34d419a824b9a15cd3ab0571384e80783729c23150c7c34e0f9a9a142a706c5730af231324eac57113a9382e4ed8579189d382604f9102907706fc41d4e07a696142c2768a6594ca0772702c50b09d60fd2701d0cd27be0924700c1011935312e2978c4a99374d7464d85f09bff01f4a874dfda2fa3f724cdc6850d12266a516c2bf145937ee100949286db1a4c9004035806a0db21abc03506ad36ce01a8db29bf300d47654119806a0462048c035012137ce01a916a902f00d440b4b1d806a2c7244bc035112d231e01a88c68bfb00d42fe41b1806a06c212fc03504bd102601a8408874300d41d045a9806a16a215ac035056937b601a91c89bc300d4a934db9806a4eda59fc035167d36a601a93749b4300d498c48c5806a23126cfc0352135028e01a80a29b3b00d4a8b4c71806a31c2266c0350999365e01a947e9b2700d4a484d91806a4c8a6a1c0351a85363601a920c9b1700d49404d89806a48826c1c03527e535ee01a93f69aef00d49c84d75806a4dca6b9c0351c8d35b601a92489acf00d47ac4d5f806a4bb26abc035222d02be01a80ae804f00d40134d4d806a433a6a4c62b04b22fb2573c62515cd350688d85fe9a7f18aca124d3b8c52188c6294d318aee276a696d0df1d01227e2d3889e99fb00d41588091006a0ac467e83e726e934063578c6a99fb0e2c9984beb97d63d1a674c46f225e15a264ec03501223ac4013409b806a0fd499881af01352e5e116936e969f00d484b4a65969e077a13fc0bd04fd06d61c581b492c700d403e85f1061a0c3c9ae81dd1d96133ca838469096e119c4b182690c2d258e01082a5169d23961428e8a828732740a14895820e53a241ad41d0386354a414c49b0819203e03480671dbd1e4e31292008e2f1acc53246d9862a258a2f8c07d05a9021e04380528bd7149c36c85e98aee10422c7c0bb017a46122c6c1e904311576284811c89e73f042e68fca893f526c34293268823149c8a043db853236da1b6c2b101210d9631082f122850cd695d83350cea19ec7c143618c5e22521abd4fd0a0e45aa17ac39311ca4efc9d242df9622149c582400f8bd237b485690991f3a003c7934289941628042be8a1880873ccc7d48e7725d63b5a01fc04300be028494a803e8093174c0868336807f00fc11b804305be017c04f93a9009217ac13182f50d460a2496b83250fb50a2601f823700860b7c02f809f275201242f5826305ea0184351828912a20f9c6388027172e2cfc07e8361236a0d5a1b0c53b03150d5e1c787da85eb0fa42c7428986c2046427940498086017c04f93a9046e0b7c024804300be027c9d48237246d09ae03280691c51099e2ae84b7210d08c60ca94cc82ab126424284c5241601ca091c26704610466345809189e213bc013404388a2010a024c2371ab6098a021d0f90232010c79690f906ae41a2021c23704c609ac17a8d95046e18542f585c50be20d9404884230872012408c8155093600fc1f183ed1052010c09184f31d023c9c7828ee32a9203143c9918d0512387c1688890851300bc0df937c84d70d9487c86668123024480b8ce9276502461e7803f046e488417a8d9518e202441f6925e82ab))) (q (ReplayFast.packedGroup 6 0xa9440b4347872236e2097c399025e0d1a12ac1030d2a1aa440c876910361d7c7e18a9904aa0e6c688433f99b214ac631415b88ba122a081c34902b6431c45f8737105a16c434a86a710321f1c41087f310361d7c35893df219a200412480330c4e4ba419f88f702062fdc60788bd182e166420384e51d290cfe4df89c513860cfc4e64737917e16c434a90c70d4e20843f9881b0ebe206435890cd04920fc49748737286a480239bd3df00661ac4313862517ea22ec5ff8c07138216642038e95020613962ea84e504e24e9c119825b8e6e096a45fd0c7213630ca1a4c15b06920fbc1f686951e761a9c40d94350ebe3cec48788bf11ee2712487c9c31e3e2ff21a4c15b0d2a0d241f58f3b0d4e206c4168c33112b1ac47be434982b650d435886951866188c900415b82b600741a4415b8692056c6098c1f112a0fb460148958d622b9a1a4c15b0d2a3cec1a4415b8d2a2254863815b1fb522560a08894921b13a47da8d46912b1a541a4c6a710361fa47278c3282b71fa472783ef186503ae0ad895f01d614bc66e815b8692056c49a48778d62115ea399200869303ac0ad852f16f9056e34a86a910361d7c1a484570d6203ac29486270886056c27c93de82b70d2407584570a52056c34a86a910361d7c794891a86930d240754635940215cc6694633928e14ac4a14533922214ac48744578a66115c34a80eb0d52206c3af8349122623dc4a5453381d614cc22b86950c6627cc18a889488af03ac22b815b069218d242ac6251fd118d634a86a9104a1e3440d875f0d624f7c70189490c4a110c27c894a86931a54354881b0fd2520472783ef29f1056e07584570c6614cc29786950d5220943c688190ed2206c3af8315219a4f7c0a8815b06920f041498a7c8c6703ac31985350a5e0fbc62f463381d614bc34a86a910361fa47278cd888af24f4075852f183d03ae0758b8b01d6115c4a089230d2a1a9c40c876910361d7c12a839b12c9115e22b80eb0d2a1a9c40d875f27c2285222bc6950d4e206c3af80eb2252115c28ac1411981115e22b80eb0a29146e66383891505145634a86a710361d7c40c8769153a09541c4839b1a45115e07586950d4e206c3af8457187e05048948c1888af03ac53086950d4e206c3af838984ae4332075c0eb071224d20b0c10702c20ce21c4c38901d6145422b837b044a146c10889a282c30a640b0451b9f0e24847c5451581d62d7222bc38901d6050481683c782d240021c4c0eb147e2e1c2cb862304ae515212ac695219a1b5c14994b881d721dc22b893b01d5092e88c826881d703ac1248c6e81d7089434a86a710421fcc1bd92e901d604842a28eb31f0e0e2475582710a363d32075d2e90c6618d4112837b1c221a54353881b0ebe43341258255062a20643b488210fe61ac479c890d0b3209c474a85d5069203ac1e3851510aa3bca486c3151e7247cc7b64635844a0dec7558e108c670dec34a86a710361d7c2a1863307e218d44868f1f127124ee22b860706f641bc498c3ef0a7d2486303854290ef115c0a0837b003a181c84b45db9b12541a22bc37b0bb6272c49f86950d4e206c3af90cd08ae21dc9f089311e52248222bc2bd0d2a1a9c40d875f27be433401988250f1a08946c88f8b1f0e0f0475c8543072e108c22b893b1b1d24fe49f89cb1f1a32f249fc5db13961a54353881b0ebe43349ef803309ea06e440c87691a22410c8c18e29042a256a49dc2991e15176e34a86a710361d7c2ed909b127624fa2edc6950d4e20643b4837b2136297c49f831518421a5409583491bfa09c461e812b0bb6539c7894f439e9a3e9267fc625159d272e34a8fc292774f844e5442d8c5a15d47e3433f89be1a542cc8cff080e175419f842c8c6b18d47c485da8c6b176c0a391fd03f23c3a319c93b27c22712205c5990c66102c2e842778b3218d413b4d9194224b0c619413b865a04ea09ac0c502690bd634882f48a3b1a6428e4c1d81863d0a472c3e71b2108062d588e4836b08040da47c987a230723d4c0d70f511e8e01187a284d7019c135435f86be1f22650c0eb194142ae35893c89d4700dc8db41b1865206c26d7c0c11b5d005e0f4801684fb0a5413e4b5f9d464642052c0a516bd18462b886109e87126c7a150a98d6a447a84fcb0d165537f68fe8dfca1371ab440d87e91c9d3b6647d8e4f22f135166a2847b01564d6c76c5099824641ba604cc090af2273a4e9c9d30af2303284bc53f20dd424e50a85791929421e6a688f2a05b40b449a942716e53e367c6895aa10715d43d74ed19da229fa509ccbf0aee284a838d07114212ab63578aaca0e315cc677505fa60a343282ec1ad1db5411e0d690470ad21a241bc5047835a15aa817c0231b260a840d480ae957709a42b44ab395662aea816c9350a662dca76bced71921406e3588d1aa03306bc89d5003835e51a24b6c96d0c4a25e2800cb6d0aea2dca63fc9a30af22db24f6cc7f13fa15d44f64c7f8aee15e463f4fffa73a15dc2ba89c09f533ea45b94a23a1a220943c68ba7144639d27b5d3fd1ffd2da6a6c8b070c4e331a4cfcf6b16d215e44cf4f6b8aee15d44ce4f659ed615dc7b24e3d9c7a32f27e0cfc114fd01de0d188c503ba076407f8077283635ea7ebc57119e13f362bb810d25092bbe6a2934a95c73f34571862515dd3f36313862d18a5) (q (ReplayFast.packedGroup 6 0x49f431049a39d5a0e7a45dc8bb1a9d26860d58566873f26841cf839b173926865a0839516a9267e2f78ee2933b02442b3498b834e13bc23b856a92cb2f9c61d8393171d0cf65bf833d073e2d145d0495398c6487c6874941928218a43158af2928f34fc628862d15d5250e6ef9089084e42024a0cb070c5a31da49fcb7b16ae0e541cd8b429277084461c49398736267a492d0851bb6109c83e4923883650849ab80ad048d24867768620923b362477681f092371abc80d490f8b12243a488ccbb0acd243e184906c91ef3e3c68b48bb917639aa467cfa1084e3e6241ac835184922fe6e1903b084e40d245ec64512a6311244fc645113d0906846824120a519c6338906e917710ac2138e6490ef16d443b47fb8ff636b22efc5df166114b648e852c8bbf52042ef47cd8b121f320abcff702ae3bd243cc5cd1bed21de82b94e11b9d1fee7f884271fe91f3639b906c87b70f6ca338da7052e3eea1edcfeb07b63ec23e2cda71fb2109c7e947838f0636d42128db08f0710a421590088eb336dc805842720210d068278f1106823fe23a1ce9b150d1b7616686dc8e6f2e6c63546d1805600a4003469f8176086a296c9250a5a2a3a338d4af1ba5177e4b0852d19bd16d62da8dcd084a37222dac42929b916ce6e99069084e416a2c7cc810ae627922a4cfd7192513de4e98e0d09ee15e44e289951399145628a851b8ae215e4505451593ce15cc64444f9989a265464644f7981a2ffc272cbf5132a301a22bc4570af215c44c54457930a15cc57b4399873230042b989c0838f1ae490a830104a2071a208c4e9121a0f3c2b543c7864a1fec63843478d263f9a081d3430f8a47c2075c10301d62e2a109cb6b133a15c44d040eb8426040c075834707e20f1c7d4434784261ae40818b8723ee28fa109c347042603ac0818b7316fa17ac0b489a2868f03ac1f8821382061ac45c3862308ad03ae08180eb0426400463f8fad07de0fa44868193034e43145ae8b490f9a2e3a109c10316da1ac4312845681d7040c0758213200231fc08b8b7d0d263eb49a585231a062e1a109c103042621da127d4730d51084e311862516dd071666085771429040e0818695038a1aa440d875f16523ca40818a9c838b1a54081831529d213940e283f109f2043466041c582060c5420884e50d2a03ac28a86a929d2206c3af81c50a92043428d41c582960fac2a483150d2a1aa440d877329d2071470a91b90bbe2f8a0e2c695062a53a40e284f71a1a1adc98d83150d2a53a408086a910361d7c15e8389049e16cc3a184dd0a16148c109839b1a35084e18a86950d5220643b48f37104a1e3498d94e900660ef41dd94b9278623f4109820d05b232843ac41c587ca4d7c0e28347119d13de34a86a910361fa427b844286971aa440d87e9103a0d2a2a4c6950d52206c3af8a1b071225e228acc3f0d2a1aa440d875f0712298227cc10308222852272c4f909ca040c98d8249062a1a5435488190ed24ba454e8d13272a346a27cc103192a040c2088549192a13e42bc8a1489f31a54354881b0fd2110c33885b51a1913de33885b509f9104634a84e50d52206c412875f0f1a380c0818c9509ee15d434a86a910361ef4081841119b913de08185150206139434a86a9192a206c3b9909109ca040c34a86a909f213dc2a4c6291a1913e647d8d1b0a922f8a27bcfe91a3513960818c36881750046d643d3843e2e521e5c5990c621a7a1ccc5790ae2271a155c4f9197901667638058851b2c7400e4255997a15bc677410382060954155825502060a3434a86a910361d7c9ef810107323c0c78f88f718e90e66291934b07960fbc1cc43cb8d2a1aa440e881b0c4a3c7c38b8a0a8733313c1c1c52b19050aae1f8828f87da0a0a146c6950d52206c3af93df2636092418a810304aa2064358814125d21a54141860706e2164c1bb94f327661b449f684f7197d09de2ba8af8846702fc029410384660aac13b825502064c6c12492e907da14ec1bb90db20ae0a3c1468d311426101c75f428f8d2a3f2c7fb83911b0a0a3c7049502851b1a54354881b0f7a1e0c78b9141140609c44b84233855609dc9a682550d2a040c354881b0f7a1ac498d92fd0492189c31292e9119a08cc29d8377051a3fdc1c18f17228227921c1cc7904e229ba119d31b0492233497486950d52206c3af93df006616c430383710b260f4c40280e504664b445118c98855709540b482aa84b7500496f82d4846709241bb828d20de418c7fd844f00d20f2c11993a713ee096a155c25504ee040c98d8249119a1a54354881b0ebe4f7c08086b1003a0dc42c988050706166c9cf92fd0c4e18941cc82ab15ed0e66303837107a61a1c34286950d52206c3b99091163a16241bb907320de418c22380770a9e288c5ee43838f46360a13bc3990d2a040c354881b04aa4c6c12483f101d6052c1f792e90706382c79a827714023c7c64142778d2a1aa441087f304ee166498d881b0ebe4f7c019831510321da43cf812f080e102c2ea842f04e2163c43c8ea28707095434a83f10d624bf43128c830d621a5497e86252636092412a92e90d520fc440c8383192632242cc848b89c63a521c1c6b10d2a040c97e825507e20fa448681930706122ca6043838d2a1aa440d877307061ac497e86251775122e48683b71b710e660a082548693) (ReplayFast.packedGroup 6 0x1ef4419852505da3d7c66282e50cc216248cc83db126e05fc7f042e586ea0704466832505065164353881b0f7a20cc29d913f1afa0b9402f92df019e2a0c317934d0a4a0bb47af8cc5101650a47b742eda2823c5c4c4862d13c90b961ba828328b21a9c40d87bd0a7616849d989c305ca38247939153067a174c1ed8ae70c5a22ec53342e5a8b20dd414186a710361ef429d88690b42270c9a680851afa070478a82ed03120b944fa865706b60cf4310868b15ce158c26e853d09f6260c31689e285db51642d093b30296270c17686b91ffe3d94353881b0e9a1ef42e9830104a20b1a176d4590d4e206c3de875f0b424ecc4e185d305da1d0c18dc251260d0bb604285250c5a0bb41288afd0fc20ce433d831b060213ec4398e408ba7260c2e98ae516062c24517840712e323645b78da292df2bbc9a583cf1a89029627480a4923b2474635493fa9fa047a15cc6a31a7a0adc87682b9015a266a49ccae30489146e74d8b3725f9118e28d8462923b14ac67040a5814a244242cc58920da415c8328dcf084e1cda299c5330a6a14bc4eb46338c6614d4625484987c6231203bcd971b3a3534013850900ed07060e080ea8f270ac405141c18b422e8c0e046738e2e2be22eec6b10f2516d608688588b1f017c06882d48a5b41fc51842999f8a373c14c902288c7163c29589d4887f12fc995433d9a0234ac69b84271a71070619e83ed07e20a0c0758d7d03820cf41bb83f105520ebc4e3846286cb4d4c424433d867a03ac0e082a9075e0af46be85b106ca0ddc80b8283086e112422889c717b90d9619e852301d6070415485a1087e4d2c97486a51d9e53f4153832e867b03ac0e082a9075e35f4a39836506ee1a9c40d87bd067a118e1cf904c867b24e449f914106790d9629680eb03820d941548d7d0b420fa4274837725d2270c3528ecf0bba142423185b501ee03ec6a3891117e207f476a45dd875e413482b8175867a05d42038ab28b6b0a9c013452d81d6070415483651afa168421f94b3227e0cbc5c58ba10bba3624995443f81d60fa40e08d7d0ca6198499582d508f202840404365857a35f42d88423089a11242288377202e3f147fb9065087e373a122cd011c163a620e0d2e90381084e53d8717152d07060758d7d0b42070410986532935084e0758d7d03820fc430387c12956084c1228c30842703ac6be81c107e2405c1bb8f6910361ef410983651f8a3fdc5ca829325be408a1b2cd7d07e2181c29d42138426174c53f421392e610144b741c1842607040758d7d0c0e52ac618934d048b2c34a82801f1fd24c6c1cd86728427070429180eb0b4235f430389c3202e0ddc1f4852d04264d2c4858245004e205c0768061044a35fc0d086630b6a2512122c2450426247407542138a5a03ac1f485a106ca301c109490ba80a3fa45504213a95628f49008213280914b607583e90382148c2d08d7d0c0e270c80b837712164d2c4b88027102e03b40308225034225142da86630a5925c612280eb121624762d08c16921703ac6be901706ee181c33094ab0d52206c41287730f1a242c6bf805f014250546ea490b8b420fa41b2808506ee3a845fe82b1075e1b149548a4490674d347e38e9b19891d0e7b28fc70e85149635c85252282174c4b84525945e18b453741c1838203ac6be8607227e23346c48dd4838303ac1f48c0d09d235f4a5586a710361dcc3af8085202e0ddc3038bf50d06365c1d781c10a1219848a18245013e02a4704891d00be2f4457080f7030e35fc48588330a49305e3528ece981f3e1c5ca8eaa981b03ac1f485a117ea0d9634486831b2e0d9423c80ad22852fd607585a117ea301e1588bfd9a9a4e0a5fac0eb29561a9c40d87730ebe0ddc2d08bf5038119ce16086d6873f113429d42c38ce620020e0c3af010a34d47e28e5d209a2ac4419839f058601b474c8b71177e4f7c0e0930297eb14149c14bef9c260e3a5eecdc71fde412c7df85b5087d2f5e40d87731ea92e8e1b8801c97431a944224a59a9662472524ca4914b12e762468655265522ee3e282c1058622fc45d82e524452e566e78fc5052a4ecc7fb4ab58a6210124d1c6290c562ad21cfcab110660e7c31689a2948b1b145ca917714892e6e9b08bba972b1b1472c8a2893f31914622901721f617e24dec6a710361eac9008e9b0d6a26f456589f9177d2e2e2d0884496ff2ca43118b2496f7368408c452d844a35fc755852d1f0d2dbe46c8db1052636fa4c3cd510d9e06224c2c5a71a81260e4c38985131228ec4c149ff88d202ba4f8c2c729ca45ba4f7cc0b188e117461743998c0a199a17ac27117ad084e2a48213278a0bd41cc44e189c227bc27189f089c3138426f89fe96d7404c6604b57951214bc48f4b55a9e62a7a2ebc4070bad257e66e852f12bd2d167558f86958f2b1c6394b438d020bbc0bc4b319962332c2038c5a95e71acc35a8ba295d71ad43588bee88c7558c9a5402d805a118a422d24110892b9e9a692fc950f14fc84c41799eba05e42b34a83969e38140134a7d9f6e3312530c5532726297e2708cac94473c945e2431d863a0e4c9e14a1b8aea2f12501c211131927b631486ba92cb518c4b249d3911a43ba49dc93b142d1bce66486310de620f24e6d1231ad5272e315862915f1271e419893f067a17ac174493993da24e47ff49c3a6ae)))) (q (q (ReplayFast.packedGroup 6 0x410c7158e7527de42740f984ab05ba03044e948c99fa22cb245cc68f0d2a22e245dc4d71ef1122e5938ab71622122c58c48b99fa22ae244fc89f054e02422b9cb190ae6263244fd49b264e18bca8646bf90e601b435f8c9090e701b435f887327aa22e4349889f240122e603686bf10e64f547f48ce6913f1abc35f806d1a2121ce316887300da1afc44f82a920bd227e35f806d164921ce03686bf10d330cc68891f914222f7c41bc81b104a1d7c3b9878d020520ce421909c8a3715f428d47d789d20c9c73b46bf8d7e47dca02834a8d7f1f5c3118c950d7e0aa44e546bf8d7e1f5c64c46bf8fae1afc8fc881b0ebe20943c687731776040c60146bf938241e44d7463399ae3f0a296c5a7167d0b0e35f89b50fae1afc161852d16e10b0e35f87d723f23fa440d82c30ebe0e2435f80eb0fb218ca3ebc6bf0e8726d433646bf94e65014336c62906970d2c3358669279518ce1548b408917165424546119f5e19a433a94e88bbb0c5c19b45d3807232822c7c0c31c350cde2bb83368a671afc0da404187c20102296c2572635149629885b485870b0c8ab89a28a37138c30844f98aea3e0227bc3790b21139688d889e88c728e47e88aa487074ca471c431b936a3b5a161c38913450ab623a8268848b14c43eb41c18aea14c4161406da5d201b20cecd891d2101b612283ef00da0ab412281c106e2233458e86850d0e0c6c291838302460dd430b83710cfe1a1c3428b1d0c0e04f443f819d03a24ecc7ac8373089649ec90c86668707068c43f8122863701b41228375055a2c74466860706e207041c1867f0d0e4ecc18d813d216e0dca1c1c3710d0e1a1458e8607034621fc18dc37d212d0ab612283ef05590bb679d839514450ab6122806d17460dd446686870cfe0ab42cd8524855b1e8c5bd4245803a01b2109c3251ce20e3a0e3c3250346044409e90dd01fd055605c815482ff0df4837413b8d163c1c285406d80da05fc0e083ef038e148c1098ca30d52206c412875f0ee61e3448e9481106e1abc156813b298248041c18e0a82770fbc19283e9054a353440b8027027a497409d89870b1d084e0e3817f07de01b4a2c891d0d521abc40d92250c4a3c7c9008e0b0a5628020e3c06d038e51649c28c990bba346a0e3c1c700da5164353881b104a1e3441087f30ee61d7c0bf83ef07d2091417682131fd2146ca1a8b9b121a064c9a14213992a084c5dd810313cd0bb60bf83e90d4e20643e388210fe60fbc0e08325054a009c22b851505da320c13d84f8848b01b4a2c86a710421fcc0bf83ef0636118c7f4824521263cd42bc89951401118e412878d10361dcc3af862508c62f8c0818a1488c7189461b431b82fe0fa40e381c100da51643538325054a009c22b851b0d721894679827b19b904ee192813d24ba374409d898728260b52176c31b18a5084e31284e51065071e036817f07de516435388210fe6206c10988250f1a1d3449c94c11fd2424ca028f35132a071c1764457835e104218dcc9f191e423c6434213a8b2084c7f484f71811084e45c8cff15b901b60bf945907de01b41548213123a20dc354881b104a1d7c3b9878d055b0ab42958bb10206276a156cbcb02062802109c17f07de084c1be8742842707040bf83e928b21a9c40d87730ebe01b4154821317ce47c40808c71054e4c0c6a6802703264972109c17f07de07042d083e918e201b415494590d4e206c3b98213138635f415393b31a9a009c40b925d03264c0c5278bb117c2101c092866111b1084e5e5831728ea307a036c17f28b20fbc109806d123a20dc354881b104a1d7c3b9878d055a0c6c4858fe908062e6a18dc6a9104a1e3441b852d0c5a100c5dd42ad9586040c4c6406d842602140e0817f28b20fbc156806d123a3fa418d8462838f071c500406d86fa18cc299892900da15e46979200855b0fa41f782ad0a460ac46a68e9286370fa42e942ad8c6618b449442139afa084c15694590b42194c310845b137a50d49c2907917350ab6a2c86a710361d7c18d862d055a3a846ee8bbe855b1a9c40d875f17763b9c156431b958636f45964213838205fc109866c85db262457a8b170af23a6a109c2ed038205fc1f4837d0ba65164353881d08ae146c93b831b0425146e28a8e9a88af115c28d8e9b0d662c8a176c1c102fe0bb4336c3ef0cda1d0e2a18061044a303a336c3e918e214f401084ed022604f49d980ff26c60da22e9d19b0a7b0ac401342ed86fa1ae40e0817f07d231c4a2c86a70562009c8cd82ed0a7a322413d8c988a7b1ae43168b1904f62cb2176cb110c5a320a161c2c310361a9c334866c85871ef4161417fa69a05fc141943706ea3fa4a5e87af0a4e189466e417fa8b24d3429e817f297a0bb20bfc53d28b21aa4412878d10361dcc3af817f0552304c5e28cc5020627ca29ed4590d52206c3de8773269a05fc29e82ed2282174c3128c828ba716d4502453d855213ec8a0867b0ba614f4a3a87429067308c3128bfe8fc3137c46447439e2e28222e9c5b5136514f62da89c482ff05fc9a68525a8b2530448d920085db4bf474d86b1199e16d451242e5a7660dca0bfc17f044a0dd4030837d05061514607417f86ea05fc1c8934d05061ab440d88250f7a1e34419852505da3d7c8b78b0482ff0dd489f8a5927660dd49a68d7d050614eca2c86a71036) (q (ReplayFast.packedGroup 6 0x489a3aec75d20d512d66be85a1081208e408c423b847612d211bd06b046e35f412084ad282a16843ae809105da159a3aec2391af917f611c8026846f1b4c26c906b1afa12b4a0a82410d0208dc21985fc846f08dc6c489a10eb91b4e8358d7d095a505412085a126a228f48f584db09d2351c06982ed0da608dc6c48d8d01de03d46ca83591ac11b4e83585a11afa12b4a0a935109d209046a382ed079e1a340c984db01b2034c06684f523d628f412490311b1236346d480dd01de148c2a1938b02960af436987afa83a20d46128d53005e4acc5d546d38da62f2452746d3955e298c7778a528bfb1cf435242ed8d16447407d8d88848317bc25694150ac202740fe82070da63424225844707de199432c80a91afa09241e790311b264e2c16881db0bfa0ddc6ad828b04822d54a0e8d53124e1ebc17694368f5f2f9479f81bd142d19465318a53072a2aba2fec18f150d16a601e806909421e5226ac2d905263a9a15cc0c1057e47741088304833728aca1d825115b105de0a58f391869049e9858b068083261407586a3130a03ac0bb8041057213a4093819b26950ae64c2817713f20ae20cdc7a309d20c9c0ce85a91b12066c6d58ecd0bfd0ae61a582b78c4601763148c948083045c08a898501d6141c49c837d064e0174283898501d6045c2d8817706fa0c9c02085090202181432f83f5079a21dc63691f70fde29aa02ec0eb00ba1942020c11700820182142c079056d05de4c2817709d203ac15c8177130a03ac4e486870b5217f43d78e530a8505de14285931d3e17f4291817712c6092487386ac82ef148c4c281770c56527a0bbc52302ee393c51a85b8850b0a141f28b3f049d0ae61f28b3e850b261434489e1049e353414284d507d60ae226ac4d5249d0ae6a8380790571278634484d31d0235341279321050a19540a24985930a0ac42d389e10d460c946a6868a93f326d4a65498593c231141e789850d46169c4fc8c711d9e299a4fcc6a314de13924c2c645188a11b44fc8a6f1be214b4302898494df169c1538eca93f3311423685a70c8a080476549e193c229bc32288bd202e093c2fc89f90bce0dec54ac43520dd278630285b1049e278462249858d022612537cc450b62148c5378605049e4a446c54a6f8a4631146c5823f01ce3b02533c60505d61a8c4fc4a59803a09923bac6011179129e38687910a2e129c8b18d588d8b1b143ba4a459bae10946ec49f1860227c22a5c54b071d28f604f92c0944b10946e047579aaa485a1ebc76707ad16663ab833886df1a041b7451b954e2aac2cc851a83370674a80819a9447359c16a4a1587d2205a502c8cb004d146e5478aaf14f22a5428d8aaa93ff18044ea49e78d4618049748efd1ee1279626b849493c70fc403649d78b42526a09dc4e907d231c409d49d58d4637c476049d394fe15bc54849c989d20c9c4de49c784ae338a4e2cb050aee26322eec9db18be2ec42ee8c569383183c8b0436f8d0a1a241b749bd87ca367219bc337144d09de13b8b0493673ac481749af856a0abc4ff862093474c9ca4d933117e2080c6d94989958e349a3d7c13d17b511a63d78c74848f11a412344ff89fe304a4c1c90b00f124e61928d4289cb139462249298222077a462c8f310b30a9c6a6431b86363b42328d0b71d9a0daa1e9c11707a5122e05480ab0ca1118e2ba8c12861b0694129c1112385093e075824f05520b0c12785b1061a1994129430d858603ac12785b104a61984187950708da11a41bb830d16ce017c89685b2861b0ddc12782c301d616c4129865b054e1984a8384691ada0c3480b830f075e01f41f585db04c6075c4b191ad1306187ca7e89f71aee1a345ab853f0d4e3ee45eb4253a5a617c2127c2c301d6093c12988590cb2118c1bd85b104ca24a2231c90b099e43d4245425390b20ebc2d8837704ca41447e48ab104a61b142314859849e134c2d880eb0caa18242d38c45293643d2245c6211c66367c49c8b4e849f262416180eb0b620ddc245824f1346182432288e710b21e4c29448598c8a239c158890b118a31147b3806310b1268e2d8826506ee24a24cdc3e51171093e16180eb13120f7c45c8f6725c2093c3228398925327a47e4448b858603ac4c4824f0c8a31144948e3308d2367a127c2c301d6242c127848b103121662a1911b10b126262d883af06ee09944f489651f7d122e7e8848b1659261e3af87730bc1260e03e8b2f26b9242e9998685121524a649c892892e7405464e4939834604440ec4937a3ee53ca494c8e70a7914a67e8852889171abc245490b88de526c7de9047033523662f78494919b009413145e1a3e217841c248c3806a4c9245cc2b1118922b672885cd1ccd20ce84085cd20090c1e848949b0ef618bc41942c38712227c1c482c3060e2e3c4b28a1917ce22e467b4307857a47e4412878d10361d7c4b288c3298e0ec419984ab04ae23341dd83bd01820b740f4830720f21d5445788ad0fcd23365d28b5d1392309c45cc1951cd9227e15480ea85870e2416180eb055211bc62294ab0d52206c3b9889f09d24c5c998857b03264c0c5f38965298d227e07582c308de3114a5586a910361dcc1c482a9138e22e444f94c70d0a4d3a45ccc3b171e1b6484888a08713232445c8ee10d5220943c688190ed2435c40d875f156e0c541c48f3715ae) (ReplayFast.packedGroup 6 0x468c3ff4097884601cc7fa80b10ff63fc406880c7019e00f424d8fe51c963dcc7fd8065012e463412a8ffd05ba1be40f181e51e9238bc77a426182de3bd212ac0d11fca031c72580731fea033c7b9809704aa1bd43dc849b0162132212ac0731fea08f62418485106a3fca04bc23d090612147f983cf012e0fcc2848e9c847b214c74e817b226d025e04b884b0b823eaa0e2c4291ff603a47f840d9837206f47a480ef1ac501ce03986591ff9035e3c0814b08fa0564130407381b23f9416e80d31b5a00dc0668e4b0052019406b8f730162422c7f884a900e63fdc21492cd0dbe1b843738daf0fce46343ad8fef03d2078c0f28ff91e923bd40e28fab23ba0afc1068d7f0609071606980d7038a06447e741c581ea034c06b809d1ae20d7c1b38de1248208f488e83570abe11c2039d08b1fe212a406c8fe505ba034c6d68037019a392c014806501ae3dcc058809d088e071473086f90dc6463412a80731d462cf4155c14b08fa09868f48e9c80e700a4a8a85c1012e098415e80731756120c74e8509124909560328dad006e1f9c3aa86f9231a00a47f28d7f1f560ae475141c581ae3dcc0f48bf11ff1025e1fa93eb0906214c74e4095812a071404b8169058e025c0e28255057a260c1558097038a095415e8983060e2f947438c38860f3f4412a42ab98662f7c687903d05563b9a163c2551a3a3f44688409593a6025427f81c50906095412886b906020c1c354866f058e2bf2183c30104a21ae440d88250e9a1d7c3a582ca838b0954768838704a20c1c0e29000863752ec1c889f0860f09541838ed106021ae479482c78ec61d4416341c5860e166c12a80971fa2127c76b881b104a01b43af878d04920ce48f681011cf6071213bc46329360a9c343867f1bc1095604b827704aa0e1c2cd8393063652ec3a98391298e15ec99294c51b950c6e12a81c504aa127c18d881a893f0e1c35486ad0d26420c65544799d52077218dc75f070e47b4124806d06350e4e12a8307070e09dc07590010d2a1aa440d8773055242440e2425584ee09541c9824f012e30e45c6849f171a30e404a8255012e242c0d393411a322d4c080933d04164f7c124875f0be21e247a5439384ee09541c98c3908f21f045f244799a3a30e43e58096872709dc12a86b908f20e4c27f8c3b0d1e3f0c61b846f188a1c1c61a447984aa0c94154809700fa16dc12485f1061e4c24134847906f212dc6ba45b78d7216da1c9c27704aa1ae41c9882da3ee293a1c9c277012e0a04a1b882c850347e44a783951036082c3b9828116a5095604b81691866343c1c9825510622f7a12ac09702d209540d394bb16a634441c8820b122920c604b81691e1220b618b86ad27d2401c51e88248727025c0b48d0f186609540758b8712160e4c5ef47c1870e025404b81a7268252ec5a981010722082c1de87890ebe510419c449f97ca0e4e1c9891884ef2cac04b8f8304ee260c5618ad7165a0e5434787c10af60ec4317849f165205a47e18b248f832cac04b8f8304ee260c5618d6515ad118e0d284f126610c1e2318c02838b286c5dd4097838a0c1c71e82c3012d0c1e53e81c51f524d343e0882d012e03ac2d0830719fa4f420e2ca7d012e47e4347881921ae2a5c2bd91611062025c55389c5038a3f4471e41c5952e0c943e0934d012e1a3c8fc881921ae15ec8b08391071e386467e9369038a33245094a97a69a025c55389c515560714559863114263b8454b8e3c95672aac9a68097038a47e440d87f7154e1ae46528d3d1426184c3518e3d07da18047b84aab8f824d3404b9327093e13bc3178ce9076220c41588da8954f2aac71e8aa7012d2aae3e0934d012e29f48fc881921ae2ac40e28aab142618042cf83e71196024459f4ab1854e024499d4aab812e29f48fc881b0fee1ae46524aa7936a3f023a5c33906021e343a5916f242a0a740ac81e711c52a5e1f689e694d7060c1124a45854a0ac403c4a3d84921e347004a358d761dec95449199232040434d491980fa4d740ee820b12311f2e1ca807d0f961e243af877323e240841c247cba052484c10582f916a617c40c987ca945709248af44cd899a176a507c4cd2a0d27e6357935493b302ec8d349a987da37ba492c5c107f51e0e4928783148924ae62a810d13b112264d4810d16f1121e01592c685fb1584495424d8de2121c24484a300d202d45d58217049a0bf487149e1896239f23c1c42b085241ea3acc7830eb127260cc863f8a8e1622009c54500250e9e17184ab074e1af431f4931a44e2e8a404c9310a851db635d8e9724011a6e50791f0868b1a6c1a2876d101126863de875f130b15dc68f49398d463d8c19292d6924f143428b8f2e884f109c18847c58f8a369421584251b45233e3c687670ef6040a23cc38f055209064bb8268846f08dc1e7824108fe11e46be80ad014212e4a248666906b0f3c5d6475d8bbe0fbc0914241879e08dc1208bad0ccd1b4e12e80268da334645f293e32151185e06f8de487bb126c26543118da2014a120c311048225dc1e783dd25ba17f22d2c8cf1b350f769c683118b860f3c6be847b0b4a09042b189771afa02847d38da90102185c188424187ba09042e144b59e06285a1eec5a107b909061e78d93271908de83584ad282a09043698237096a1d746c486810ace35f40d58ec70546))) (q (ReplayFast.packedGroup 6 0x45c88d8ff31ff24c5c630900f1cc502962848ff700963fd421281470002317c286851101ae3fe477a8113022e081c95e858909d206c46a18c650b22029463584b7097e3ff43188c6703e20aa456241479ff6108c2848ff700963fd427a804700020fac28383e108a210dc6d68ff1028e392c04088f301ae25520a3c0470f021b9437487330f72051c28685111ff23bd45d48f730d9630747a4848505fa3fca0a3c0470f021b943e88536826b127496340d78a1a14447fc922b1de903562248ffa812f19947f240938b123fe2025c65f1ff5011e0238f73012636b404b80471ee6052c11280d70372035472580931b5a00a4059803700ca012c7fa80471ee6052c7fd86550cc63ff47f282dd026a01bc37591d70f520784a228ff8826b0af415f8a591f5503a68458ff081af012c2238ff481ab011c7b980d503aa3a7406b8dad029e3bd40ae8ff700961e647fa40d7808e3dcc06a81d103aa3a740258ff50296508c2298ff702a23f7477a40d5808e3dcc0a58001044649ac6d680471ee6052c0fc8ef5029e49b474e404b808e3dcc0a582250096011c7b9814b0002075474e80d51b5a053c8128ef481ab49ac025c0d5009602ac0498dad02ae3c6406a80931b5a055c77a80471ee6012c0fe8ff909863fc43fd85171ff6113462f404b8096011c1d18f7281ab011c7b9814b17523a740498dad02ba03542a18ff68127052c04940d5808e3dcc5d48e9d02ba3fdc063c44d1ff5012e0238f73029600048d68dad012e00040a591ad0986011c7b980d51dea07e406384230ff63fec1e6804b083a051c1b79124818f031c0dc8e4b0002052c8d68dad00523f9406b8fab1afe477490d950881af031c0dc8e4b0002052c8d68dad00523f9405c80e905721b848c680d700dd03a62e092d281ab031c0dc8001029646b46d680471ee6053c74e81cf1e9207ac06a8ffa81af0af491340d58a12392c6d680290986113406b8ff10ff6126c06a83fb0906015206bcdad006e3f9403280e911363ff47d58d7f206503567f28e4b0b823eac6bf82d51459031e0a58047044a3dca04bcff702ae05745d48e9c80ab02e402a40478296000402391ad1b59024e00091ac80eb4a947fb40738002018a023c0470416057c7fb81591d3a11f4076814b0ab90156a6f8070809703dc240403183ce07947f7835f1de900b624c8ff2802f1ee4401400b9e9244f47f9400197e201cc7fa8ff9093a025c0008ff1005a392c00b8f73019e03546d68fe5005200c47f984850016055417d8e7e8063033c6d6802901aa012c0398ff5093a025c0588093098a39fc3d98d7f231a207c15e8648802f019401e80731fea025c2c7804b00e63fd424e809700aa36b40688fe505b63fbc00b87b50f66474c3d2918d00623fcc1e284851ad20d3422f85171e92151c77a838b0e9d00c6058809f0c3a024c0188fab04724c0436682bd071606f403a4093890620d200bc09700e6005c7fa4055809601cc7fa849d012e02c402a87b5047a131202ac0470416025c04e805480973ff40258fe501a236b406a8f73012e01cc7fa809d1c721ed402ac6e301ad012e032803d00e63fd424e809701620b7409a858f0f6a1ec47b986e30fce2f4c06781f31e9236b477a83050f0100b60008ff11ff2032c06380731fea027c025802d05a24c046a585c11dd100b66d68d7f005a3eaa025c6e90f72025c0398ff5093a005e05884ca80033fe400080171fe60f540258e4b01963f9416e8ffd09222eb2025cff900e63fd424e809701261bbc37a86e30f7201547f280d501a23dcc6d687810096056474e40939ff2000400b8ff307aa024c6d680d1019e3f947b982dd1ffa2eb430e8483226a00c44298fab1d3a473c2fe4093802e3fcc04980731fea127404b80b1060e3f9406a8f7305563a740ac81c3255e1e02183c3d5012e0b7402a8ffd0f6a2eb437184830efe0bec40f42ab80e63fd424e809701624b1402541bd837a3d22025c047012e02741838780802f01cc7fa849d012e027400b87b50f661b8c8c6804b1fca032c06a80d11c963dcc6d6848510a60aac3c04307829647a423e404b85ba012a15cd5150efd012e0258ffa802f025c0398ff5016213142428e4b019653ec7f2400180e63fd47fc849d0002392c06380cb01923f9402a8dad006e3dcc0398ff5093a025c05887b100062f4c0a5847d1f9e3d22001c0370f6a1ec437180170006014a02ac09700e653ec7fa400180e63fd47fc849d012e02c4050806500023bd401c81f30fce1c043d887e5098a120c2428ff321f6151c2c2850f1e323fda000c0731fea3fe424e80970162028404f80011ee6033c9308dad1fca00dc01482b917a63d2418380550dd21ee4a7d43079b5a3f9404b80731fea545418287810dd21ee409a804a860b052c7e742b98052025c0398ff501621b7c3d88055026a5454025c0e91ff9002e6d68029006e01940398ff5093a025c058809f090a05542628e7f057a1ec46bf8bd300964e2c7a4838b1fdd000603280731fea3fe424e8097013e0ae43c78017006e00040058dad01a23f941828ff3090a055423082bd057e182c9808faa860b00dc163cdad223611147fd42b9812e01cc7fa80b101421b7c3d884c5090a3fcc78c911b1fee10e46d680292539025e0398ff50142108c04b8ff7084a4a547f84097812e028478c42558386) (q (ReplayFast.packedGroup 6 0x124421c807080ab035c7fc8ff71fe2143406a800303923fd402a8c5f08a23fea06ac0d71ff2116c06a40d7814a392c24884b701ae029472580030002020493381d881af029472580d71ff212dc2b0941681af035c7fa80a51c963fdc0238173026a07447b981e90186086439a87b900aa38e209ac0a51c96116c09a80d482e70294725845b01aa06e409ac4911aa1035e09a85630002029472580d702e62d443a34173800237b400080a51c96035c7fc848f095a116c1e7847b01aa0a8c4484135814a392c256941681af123c2b0820305fa0a7c01181b70552020a052c0a51ee604d47fc80d7014a3dcc0018e9d0386002c07081e3036206f2052cff700063a74023818b1b5a02947f884290f0208cc7a481bf03da05cc005423388b6062c06a819785ce3fe2052c45b031603547fc8dad014a0b9c7a440a587aa000c74e81bf032e02920c5c18b03df0004a58418b9fee000c7f881c91fea10947f880031d3a011c7fa800b017206e40df8f49221a3bd41738ff90936129c926407382ce01ca09ac45b01aa000c74e81c30392002a06acff71fe6000c74e8dad0056011c05981351fe902ce00084ad091a035426d4071879e38dc87d4055884a065c7f8400b9fea02e40018e9d005e01c40c583cd03de3fdc7fa80031d3a00bc023819700163fe424e8055258e120c6d690fb087238da005c18b032e3fd40598f7300160b1a059c18b032e0f3400080b3014b000c74e802f008e1e04052848321f60bf42a381ed1e91062e0f78ff71fea02e40018e9d005e01ac0238ff1084a126c02a8483090a3fcc1e782331ee6062c17e8267220e31ec7a4850b0a8e08f46d681ed084d08f61e7836307f20fcc303823683173fd47f8849b1fee109402380011ff24b1c2658dad0f62129c0c58ef48467126c0018e9d005e109402a84851fe6120c05c804710061edc39982190d9607a47a482fd1ff101c67f9848509322c8403841ef83de088e000844f00bd07be7fa80031d3a00bc0238dad03de1e0405286e9090a1ee47f981f71fe202e41ee41f7886a446a0f7c4230ff601167fd90db0bc617641e6853b0a861414022868a83db000c74e81bf01c21b7c38e8199000207bc0f68ff91fde12dc6bd41d5800208a20c5c167235900660018e9d008e3bd40f280190906238a00ccef50032082c01ccef5000643dc845818b1fe232dc469401983ca000c74e80df0072070c0178069008e000469987ff0e1e1c44893918d0e0a1cc4429810f090613d422583f3173e0f0c7fc824d0031074e0dc81c30e8e392a0d8c72f0e3e06c20dec0031d3a06ec7fb81bd039236b20e7c8531c9507261e7844b1c9906f60018e9d03c6107c7fa8d051ff2357487a8ff10a8e10a420941b1833205ce2a390f482c73bd406f8d5882bf143428b82611fed057624183f282b3000c74e8047040e07f41018ef51ee63d240dd843a828f198c7f24133a1f236b2059d4b11b5900b62418491005a1312005c0b3008e1e0400586e51ff21ccc2c6411b83d6011c386871d0fce46c49bc82d7073a0cec1bf83ad1fdd03660f2843b0a22005439640d792ee3d22052c78101664b2202dd51916a9001639682ff0435000e06b80d51fea035c052800502ba3bd4001849b0053015c7f8400380063fe400281591fee00a428894971fe100a600280a500b63fc401481eb1e92073c764405b81ae015e21b8ffa805305647fb8ff501ae108c023912b002a1b7c01482331b5900a6908800582b23fdc7fa80d70846011c0008f73000a10e402d8ff11dea144424d81e5002a1ec440140158f221c342068015026500167fa8f730186000c7fc815901ae108c0238dad000a00a472580570f02002c0c786e9040e1ee406c8ff309324fe2014c0c3008e000403f8081090612447f98499098a1ed4371915d05a23eaa002cdad1fea3dcc0018ff901ae108c0dc800b000a392a005c0c3008e00a43c086e10dca4634399807126fe1b2c241800a800b06e46d680031ff205647fb8ff501ae108c02381d31e92078c80f87310e5e1b8c38f92cd000a2722001c1591fee3fd406b8001000606e408d8ef500b636b40af81471ee5057e052811b1dea057607681630239051e21183831a09046e00181b91fea12740ac8ff701ae108c02381f30a1e051c6d6811b0e1a057c0998f73000a0d420a3c1591fee143c00181b91fea035c211804708723fc40a3895502e63dca001cff5093a05647fb80d7014a011c0018f73220a3bd4287815f02ba046e211811a82bf143c0f980470e1a1f7442885851e92151c0fb411b817e127492640039fea05647fb80d7008e000c77a850f12aa3bd41058423008e063c21c8ff1094e548202bc0a5008e046c0de891280073fd406b84230002016c6d68e3903d2030c02387b50f6e000c37187330f02015c8ae869f1c960bfc7d592071fc905766d6817312a9056606380d682af000400d82db1ffa355c7f74151a41227da0a3c0c3094e1cb421d406382f6018a06bc0a505064be2052c101008e13d40258ff50a123fdc0a380a51fe2035c77a815102ae36b405f83cd128a045c0c789db0416056429b87cf0fa21c3437286c90f02457439581c882b3143c9558ff882af051c0aac00100bd0546000842b00be36b206bc5091fee012c7fa800101ae10ac7fd8dad02ca1c6a06bc147014a3fc49568047128a) (ReplayFast.packedGroup 6 0x186c005d1e71b59000600c8f73005207e4000822700323dcc01481f9001605ac00c81d51ee5002e7f880191ee600a40fc80550016500c9b2856b1fee1434049400b80323dcc01481f9000200b47f88ff70a1a3fe41148dad0852000c74e802b037201547f983c5007a01a4023813d0062002c72581d11e9203842f78ff5017e0f440298b97004d002e00c8f73005207e400540319fe23fdc2868ff9037200647b9802903f200c4725800b8bde002a018c0191ee63fc47fb850d1ff201540e8856b0b1100b600c8f7323ce00a67f880191ee6000477a8029005a145c2888ff91fee060411081b924ea00647b98e4b00e2002a016cff100aa3fcc77a802d1ad2108c0aa8028805f0e2c85b402d80063a740238797224e287c364929906763d241db8fee80533bd47f880551fe6000c74e80471b5a00ac014802f005a35a2017c04b0ff500a66d680291dea3fc400c8f730a2e3fe40fe802f0bde1fea017c0031d3a00ac02a8ff31fe21284023802f1fea02fc91a8052805f00642c38f72805b1e5c3cd91270dd2021c85c40299dea00a40258ff48053120c02a8ff300323dcc00084851c961bec04186cf03723d2401480c5005900a60f580031d3a037c7f880191ee601547f980290e1e1c4438f85a903320b5c2a88ff903fa359c25f8ffd05ba00b61678fe4805307ac26180031d3a037c02a8ff31fe2128401e80191ee601a402390b91ab214447fc8ff703fa44246d687fb0056014c08d86de8033000c74e8047000200bc0f480191fea02cc0618e4b005a120c04081b904321cc438880291fe200c40b14029805e00647fa80c30166392c000802d090602040dc8083005215ec105805500063a741e6815d09ea4c5c0ec80371dea38a4015840a806f1d3c1528076805b00640598e4b005200b401b840a805b00bc00c8ff5018601547f984a303d201a493480190166392c014802f1fea030c02a8ff3094607a4023802d1dea01bc0188eaf1ffa0b747f2884d03720b4a018c029003202cc7258ff51fe200e43fd84250062508a01cc0551fe60f1437191d300323fd406180031d3a011c41480390c3636b2037c0191fea030c02a8ff30f6a4442016c0031d3a037c00c802f1fea030c02a8ff3094607a402384c90f6a1edc388873302621df46ac821b06763fdc7f883971e32495c7f740298052108c00c80b31c9600bc7fa80c303d201547f9804700020f140638ff70a1a20a43cb91d30e661ed40168218807300bc286815f00e900c60b78ff6803300bc10580031d3a011c0188019084600e477a80df00de1ffc3878705014a02243218ff721f236b40c3802b021e13d42a240a5805e00e477a806f00063a7406f8019084601547f984a303d201a402391c5109e02ec7f291011b5901be28b80e8807343e46d68ffb00723d2401b803100aa3fcc01784a303d201a402389d903fe000416b80af09663ff416e8146807336b405d80031d3a00ac01b803100aa3fcc01784a303d201a402385510ef21d84391871d0de2026439682d7042e0bfc7f2866313ea054415e806f1c95006601880a51fee006401c94d11b5900e601781e900063a74023802b01764abc0294019805e000c74e80471dea00646d6802b0176014c36f84a701d100660528ff7088e082c02a8ff30032392c249803918bd0296018802f03d2000c74e813300564b348f18e548063000c0e98e9c805f01547f98ff9005e128424c8ff11aba3fd2017c0311ff2029401780d71fe900be0178ffd00623fdc05281c5026502960178ffd00623fdc7fc80031d3a00040528dad005602ec96686e50e6605646d940a580063a747fc802f1ffa00040528db304063d240dd82071dea00c47fb804701b20bcc7f840a5818603047f2865d1fe900be0528fef03ce00c47fb80551fe601a40018e9d05c6038c725802f016a02cc06a8133006e04d206ac0311fee3fe421181571b5a10a406a415781c6392c05984551ff5038e0188ff90002038c21180d71fea12c491740e3814a3fbc17181e700623fdc02a8ff300d2000c74e80e31b5a00dc01580bb026b462c96640e3814a3fbc1718ff900020bcc7f8803d01c63fd425884930896136a071c1e700aa3fcc03480470002030c8d591a70f7200b60dc802d010102967fc8209000202942588d74814b00c47fb80031d3a011c7fa80a5090e36b2052cffb08a202cc05240d79fee108c21280d5a55a3fc2018cff91b56031c018804b016602943fd40b9861636bc3aa40a5a802392a018cff9018e000c74e80470002088c6d6802b0176014c370918d006212c426d84830926073a018c04700063a747fc82231b5a00ac05d80530dd21ee436f86e31b563fc47fa80b31c9600c477a81e5014900c67fc80b31c963fd40638c5f1b563fc402a8ff309420f1402380031d3a088c6d6802b0176014c36f8791081e1a7437487b90dc600f42918069000234cc05281e30062079c7a48fef01ea4d946ab83671ffa49042e38027045a1b1c07180e5101a139a052c0551fe6128401e80690fce055c7f280a5098d02ce0018e9d0386002a052c483273101c60c0902a80ab01540018e9d008e01c472581f71fe202cc7fa800b0172070c0df8f731e9244246d687fb06221b7c0528ef5094e065a052c0f5090101c602a80c70002124404083cf07e6050436040558006029472580d500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2f94026804f8492278a026cbb1149e2f94074811b02662f8434886a710421d24082829d009e013414d826f10321f1c40d875f06660ce433c867b0d220cec4578bcb080e45c409a873a820b2f945d88a4f01d204cc5f086910d4e20843f9881b0ebe0ccc33c810517ca2ec4074813317c21a4435388210f3e2f2c203842e820b0a5c08285d4826b148425581f328a104ce5f280e90d5a206c3af8be501c6167c4f1824902361a8c099833306263b3c9e2860107e20bac5f38bbb10aa2f8a099c01d01c5046e5f280e901c62d2434a86a710361d7c9a489e281d32f940748bb081c72ec45f280e301d314ac5e540e397ca1ab440d80e3028e2f7a071cbb117be03a45f280e30266046c4db810d005a2f2c34986a7103610f456187e907ca0cec7278be3026a29bc5f041358d261a9c41087f30f3e206c3f48595080e1cec86185b90fbe2aa4217411b826a04045d28fd10d5a2b0c40d88250fd21e3464d82490235051e14894a8826b0a443bb4133949e2ec45ef8be50a6a1ab440d87e904ae046e99b900681d303a45f24105880e2f2a074cbbb17be18a441640e3976216c407582c3049e2eec31481c1005a1c1c1a58be1146e039c2d38ecf207e4a4419740e1915a39e206ccec70731031e29c80c712c1035e241887281ab01bc12540cb80822572063c3eb0a720fbc4ad89490c5247dc48f40c589d24cd2061ceb101d502e60868334816f18c41e58841213902ce28b8254814b0c945f740978c5a204a044c1951e3501ce02086be80df01cc1f2806f09d20fc41f5809b1b2e260c5cc808906f2267a049d519153d01ce037898300e611bc04b9047055e135c7714073814a024c059802507ee134c03985ab011201bc4c180b880e70294059802507ee024c05b8072817312545198ac4816f0ff404484d300de260c24a8ac501960284333925b047e17ec5f89314816701bc0598d89033a411c0378983133d02ce0109002814b024c0378cfd07da0f9c6cb80a50742406447240a580de489a049c65f014a1254037898323ca194c330807307fa025405b80971d22159426e86810d0a0e7c11f82390bfe02e41f6809301663452049c09528b21aa440d87bd012620041a584fc8173025414183db01725164354881b0f7a13ec53f40b99a2a2a3c2038a6c816716744fd876f250e1fd46928ca51a41024e04a8b6901260b7c27d40a588de0226059826880e702e404b826901724b740ce832b012e0224052865f0ca6198403789830ad2159424a8ac50d023bec050839f01860e2c69e823900e5030e21b83a480e725c45aa90a5201642547ca903520fa129401d80728173022405bc06f0166411c32f8983020a2b12052c65f00de260c8f290ff092a11bc5f88268811301bc4c1808923ca43e424a846f014a09a2044c06f011202964c18bf100fe0294059c46f08ce11ac33e95351b25029682388d8811301bc04b8d3d0111025e23782b11d21024e7b58b690c4e18ac2f58ce48113024c04a806f1306099404b86810d0a02242698091056209a424a8ac5109a028433385cf24b62ab45aa8a310bf63c640528e991fbe0b0482040a5954625ec6a48a84812f4c9c918409399fa0fb4134856501131c8486d82830a76428a03dd037201a3c8c7cc90810f3a37a203ad2ef154a0944599407380d202e2037c07500de02240d7807d00e63864823807b044e0aa415282a1005e0e341678db3004e135c1f383df07ca490429d82830cce024c9b286a50dfa179443640938cce4dac30440898ad60a94048407580ea11ac043c2a5004d01d6039846b08ce0084a9a8da880e70aa41348dcb0ad21594277912f1b7101c60918eb280df411c24a82a109ad015e15084cc80ab02d405b8f7e80a70fb4036404b846e13c40bc404780fa11e2022cb6b1a3100b653f802d197a330c01c824f0e8631d2016ccc3005a01b4124803926362dca016ccc300722dcc0168b05198a1a540b489f30d52206c40c877321ae01141548ab1178a32d40ca8810808b330c0758039998a01145e280391982330c04a868f23f23fa44108819104e1fcc86b8047197e18c466483b1072250ac0168b05195646644ca81af163a315a023d1f9064a00b458280950d464ba49b4825d1bc213c4655827b196901166098cc320f2331201cccc31826331401c9079178900e601682a9160900de31790aa805b304c0168b7319861a5453f80318d52206c3af8f28805b33140168cc100622f1401b862b197a18b463a8039198624b467e9198807300dc0168cc10c5632f43168c7507da330c018833b012a18bc99589d708b632d4662801d0d1e47e44f9881b104a1f543c6948907760f041d385570aa606ec33d94e8806f330c04a8fe9198900c60168cc119860dfc15e8fd1197a27fc65f86910d52206c3af8ddd14fd00b63588627012a330c7808cc480532cfca07401981d60ddc005c2e920a10006000805700063a740058dad0056000402383cd211644b47fa849700324b1c7fb4019808a0002005c1ef000300647b98029001600040b390f68003002c00c8f73005207e47f88dad000210a48dd8ff68003000c74e800b000201547f98ff1008e35a43cd86e90c3602f404b400b801600647b98029084601cc3fd400b80323dcc7fa8029005a02fc005402d80aa3fcc0008ff11ad21e6c37480191ee600a40018e9d008e) (q (ReplayFast.packedGroup 6 0x194a174129920604a43d5823d11c2240c3d5823d0c5220943c6877303ea230403380652686229c1238fe90af2217c1548e7b110a040437f42478c52207438b88da83eb091c48188fd03ea4bfa123c8fd1206091c0fac7f9103a07d2123c903048e23e4125866b0cf21aa440d875f11ea4bc4974424b848e23e403486190c5e23d448180eb25d218046ad908b0dba199a123c0691e82241a11fc06900ca2eb4734423d80d20194314934684431dcc394806700ca36ec11042339b7622c2114c7d50ee6019c03482331b7608a2119c7731b76229a117c87d0faa1d7c3a6806700d2019412482c906661ae4313862d0cf622cc45285591f2211bc4554229a5ea22aa111c8a507e2229a110c1cb10b9086e44281cb02d2216a0fac06b0d59060615488a482e71e8c146412b9c4617347a98e2681c323e4095806529b60382095c06900ca39a206dc1410129032e07583890552032c314870728e6038c354881b0ee604ac61a90911711032e7e8824f15f2032c07585b10552036c70a412b830204a206dc24f28e61aa441087f319062db409580db14e504ae1618129049e088a094c0cb049e02540168129189e09146414129805a032c04a80eb1fa216c4314817315d20aa45b340cb83ea04ac065824f0252300a0fac12b019603ac1618fd103ea14bc56b88c5127907d609580cb049e03ac16181f52352086c2f38b5d01c624f41178c3a83eb032c1278c03019651ec40d80eb1fa218a456b93c7038b0aa4071412b983e032e0958b7d0256093c16180eb0442032c10d8fad0d2607d44628b6d170224d431486b30a5e4bf2095c2c301d60884065821b049e3f440e28af91632272c09541c5913e032a095c6b30ae2110a065c0cb045218a48fb8a88819708a43148fd101c6071409580cb045b47dc51840cb844203ac16188c50e0e032a095c52f02560c720e2c22105861c1c0e242298452038c9d2881b049e2db43b990908453088412782c3044701046494129805a1a4c09485270d55088604a866d049e11a4356881b1fa22be444f8773049e088483c8bba84432dc48488bbe843b0ffc3d3421b93161e4a10cc5b104c9085e056824684131f143ac8293052a0f6c5128970840708e416a41ffa16239cc24290b483f302ec0608dc483ef302c6238c4913de432a05ec0bd05b244cc26a41ef908e3a320f6c93b12c1078e152807883ab436c403418b94420434666415b821a269209dc37d046a062a035c06b16d6056c78481e30d620a0c09d81d483c70a0c31283ed08d107563b6824900a5056e0358b6b0c4624da035c0eb03aa056c0358101027618441f5805c83ab0fbc0adc06b020204ec91286110c460cfc4f1824906721d9c41291f9123901ae09d806b03aa09240f1815a83ab01ac291934b1a0e04ec3b6805d07d64894671833e80d7148c03583252696341c09d89e3049207543b694c104ba0fbc7b1922528b21894354891d190609ec64441e387d601ac29186bf00f20a9476f406b80d6038c0ea86bf049247b444e8767104a2d2c35441d582760fac1f8815ba44a4f4c19f406b8a464d2c683813b03c601ac0ad8a1d07d648949e981d482b70db41a5876d15160944589406b83c6074c291931109da4d2c683813b1bfe381c035805d102a0db41a587ad19ca33540ad8c8480bb417c982805c83c7148c0e993112696341c09d89e307e209243b681e32981075609d878b03aa33620f1c4ed09d61b4c4f141d5a0be0db20e9c12303a653e41f7948083a7257c311813b1fd23a220dbc9450a5e317a09dc1d303aa074c04a8523269604040db85df244a1b6486287ef067e278c09d82490d1a16620dbc09509d20fac1f083ef036e424c35f845727aa37cc3468fc283a7025429181d32696040408b948112be0fbc3f794f883a7074c04a83eb07de23ec9498fc322f107668f880e283a707540e980950a46177c912891d2622137427584ed0d1e3f0c04a81d903c6278c12486d300f2079e44e80e283c733bc8788c9083b30fc43c541d58c6a14ac4ac851507d602520e9c09503aa076404a852303a61ff44f1825d1a9a3b7c98885de83a7074c9498fc311f5074e04a816903a61e2c670905519b9076604a81d9123a0fac93b41d99dfe076403c80e3012a1fa43b981e30a56074c39b83ef1db1078e669854d2605076604a81d58a2a18d40e9c52b07d61cda0e8c92f14062b5a0e7c315279e0e6ca298293068907268f680e2838b01045c441c187ce23320dfd32b075e08da074cea5020203a44b141bd8d2a3662063c0c70a8506de1f5896e8363188c780419788de34ec99341958fd2095c99f418b9afe247a0c0c041058505ce29885ec82d713a457d9325034e05ac1e78c7b0552470a0b5d3411305035606a8f2c82cf0ca443f4163896e0ab20afc5ab1cb505762b7821c82b300847ce40098c9e00220abc53108590556228825a825f1a8409741518d2a0e6c36b4147906e2fda09ad15b171904ce04a85250059012e15182a7188a0aa430093511b06012c533411b8d3a3cc2082c3e71409038e0718be481d3092498940e381c602540168be7120a2f2a071c04d01c60fbc5ef40e397ca038c4da8a4e81c72f9402683eb0cda2eea026c04d17ca4544074802d01c600741c089b681d303a412480e302d201b45f240e9936e2f940268095005a45442da404d81c6) (ReplayFast.packedGroup 6 0xa0a0e5c1cb1bc60684974825d0b3e0744029817b10361d7c8f691510d461ef419983390cf60c4c08c89b10c02228429d8589217613ec5e041d180a6279c4f1825d1ec5072e029801c8343279c029c3ef012a014c1f7817b10361d7c12483330cf61ef40d0806b09f600b20d0c1a107de0fb402541a1a44e014a0c6c37d005106060bd881b10023fa43598cf6804b0c946dc8025023105ee356806b0a461aa434886930d1a47e448e94371d1233ac3eb86050c8a0bac1008e8a82cb2324688415f84ca1afa0a9cabd176a318c7708bb6829f1db4334867523a9001e00391a68037001c00d412b800e174a094c00704e5046e003884e822b001c59a40e1800e502a069c0070e4d034600387008133001c04c40cf800e1e52064c00723e902fe00387408053167c1b8859f0c0602fc0a280c920b6057c0698028819302fc30180d11af902fe01486030b3e1a8c20a85f30e8a02fc6be86d3244d02fe30180290d46167c2f98745118e180c2e284391ba6108c01485f300020cec2199069017e09f47e4859f0c9a4c02014c0c90c06167c35185f71ab608041438415086a10e42cf86030bee00a46c180f929fa08d40c6896081930324067859f00a6180c0af814520b60344069c603007e374c0699063097226a2069c4230b8a41d43cb91270812180c2cf86a326d2360c19d80dd01f203f4a7e8f131eae3adc0f5814f02610346301859f028a00fc6e9828702be108c35183e30052360c07c80fd29fa3c4c7ab8eb71dd248a40a782bd1076397a067c603019218bc35185f3152a0fbc204836b07220ec4a1b40c98b3e180c1f686a31ab6080454a806b2656102408c90fa816b0014a8c40b383a23f446c840b1834225840e9906e8137483c071408d9a9a2854285401799da0cdc6684015a4ae54d2008c1e9038602d49578b3c800b017c050929520b6018402f80d320d2126c0678f8b01a2409c058940102960234837842514d2005c0b28f130a2200440f280150009005e7c58e5f1d6e02cc5d580170de90236003805f0296034c834849b007a033c7c580d1204e02c4a008e5f02de05ec7898eb703ca026c83980b3011a4bac5d583b906761bac82887e71c3a0b7483b40b3a04e397c15e82bf244e3f2204dc1e5016501c629f8070811b052ca00817b1cbe4e1c1368eb6810b342c54c8271170d020e1be806480ff0404023406980f2019e2d0893080cb048411281ed03dd0156184901d1a29013e39b8589217500360fc80551c7d001e481800710360032003c007120600368fc86a90d2623a2003c00d000e04a43b9804f07e208ca027c129000e003403287731b76013a032c4830ee636ec27a875f0fd20ccc33c82230b7208ca006c0070ee636ec481812910321f1c41087f30faa1d7c0fa860b00ce01a4452800d10fa019419c8333219a040433c867b0626224c99788a904661684036825d1a9a1a2c9b488f91eb622dc71d88ab26962d0c1f785c11386148c451917102360e9c41940658ee636ec0038903049201b4119804f84ae21aa006c7730e9a240c0328715047a013c1194007800e060448181290e9a0194006806d11ea1c54446400d92061d7c3a681f504920ce419990cd02020c4c9a2800d07d20fbc03f808d1102221c295809b010602140648503238614cc45c409b8b820fbc1f4806900ca08fc7348e731cbe446c6ad80e106b23cca046c74d047a235203fc899047a21ea006c88f047a235a003c1810252001c1f88264800f04a41f2875f0252072c0c087731b761f543f481f50c16019c0348065043619e433d83150562353400683f107d6026c03f8007066216e47228e2111de18741c5855b1c920e9c721407f83ea0ac41f88d4d00ce01a403f84911d0a0cc47a2400d83ea0ac40138315001a023403380690202045407780ed067204ac8de91e5289e124479e880f1b0e3d3c0a9827e825707d4158802701de205c033806504d6389430e861f06f638b476594fd11f20d64095421b82520fc40c0821a80ff07d41588027092249641f594090716068c07a807f23ca213411080a10a5a106c114867f05c908a60fa88c100d218845f88653001e4112110c903049e23d210dc9030ebe0ccc47a8fd110cd072e1f28d9683030aa40fa41298ee607d409481cb048e04a40e5821b030209240fa82a90ee61d7c3f48333266e08ca0c0c77303ea060411081f5055208a2110c1f500d2019423782a9044201f42f890492a0d086e0e58773043607d40c0cdbb0301086e0b481f5055208820e5c24b0436092412681cb00d2019c3ea92f504921dcc3a688c100ca0b14180886f10ea36ec037822e849b1d344608065110a0b14180887084971d3446080650496093444293f110e10936125874d00ca1c540e5c88300d2019c3ea92f511121dcc39481f500ca36ec0e5887d1216216a10dc7291206019c032806d04361d344608065049a3aec438424d80d2019c3ea92f5120601b40fa85a11746088403788ec84971f543b988c100ce01a446f88d725ea23bc0378909268622c2094c8250f1a240c2418129049615d4126825500da223c31688010d5e242212ac06900ce1f5497a87730ebe1d3439488c100ca092411e8889219a36ec0e5833910f621f4772885a849b1dcc6dd81c503e9092e24187730e9a07d448188df00da092411e8885048f36ec15488a6847b))) (q (ReplayFast.packedGroup 6 0xa449f80a50612020c1a98189029600b437d80450ced016e0758377121e0b3402d408d828a03ac1bb830920e5016678c844f0bf2051432d80eb06ee024a02ac011001a09a46e580030b862c7416882a11196212431b8055013a0eac0eb80c306ee1d74404890e80ab18dc1da80590319003600180110b86232c0068b1d1092068c15082d103b6077490881fb02223b1ca7b880908b10036001801107c609a44658055001a495c21082a1076a018e82e80f2801b000c13488cb163a00340d78eda801b004402a83a907563b1c58e83250006170c03187450d1603f43ab800d0ccd018e00180110b8609241f783ed005a341c02283a907563b1c3468249059a199c3178381011d015600183e30b86232c6c98db91cde2c746cb82a1059a03f40d4868b1d8e1a943338369001b506400640118cfe168c00880550b3e1a1434382a100c6090c046838f163a06bc05280ef01ea0fbc18483770682122475a408d81d636e405240638b46167c20e868700220a8433f86850006232c1218e6f06e603ac68a8c69153e337c2eb8b8c80ab1a1c00881eb071d004602a9257015602841c8868504d2000c4658565016e18bc32d84b3097a033400e8227022600441848c691e56018c04682832175018e29d806302de061476a4011800618bc089806b022a14ec00889e2822b000c465808d217607d439b41138a86177c08983b11e85044e18481ed1f450336342856524ae028400188cb07da2c7406683090b7e0b54017808102ce0fbc091853f217503362df806c816f1a1413485651a0e015405583910d0e167c00180cd21b612bc1f68b1d0cce0be408a82490eae068c1f7802d008a044c3858739016d044e28a8d071a2a0c2408941159a0e167c0368d1506123ddc089c1f721e60eec076878721ae2702066c0a10982199426884cf003a16fc04082d480ab1a1c2cf867f0d0a09a4001925b24e615940798d6d0cce015475880cd0b7e0b5202ac0eb00a903ce92d809d0756030c02ad0c900a903b665486251a51035640d80bd8ebe0722043c631162901c629d8916803f0a0c2ee40038b82000a00bc37d024201c2009c06f01aa09a423283790b15000e00b801f017a0aa40b486070c0216f41f383f102aa365c08a80130242047c0798ec901da4ecc1c78003112e044c0c7400381d60ddc09a80028027007c00b83e71b2e05541f880bd02d2181c08a808706fa0a3c2a280131e1e3bdc4a54087802e05a400f80bd07ce365c08a815500de181c043900f02260622043c01702d2007c05e83e71b2e04540aa8607071e021c150812506ee21840c341258226374208ace091df237e41138ebd0a9502f618792da816f3dec4e7401fa80e005c1f881690e8e02dc00f86072802180415e86530cc24ecc05e90b7263a08140fd8021023e044c0c4813a817b0fc404a833b0226436c141811507b629a43288a490eb21f1445f9459048a02f4092887919b5045686d82830f06074205bc0170922375200fc6072802198430093b301d6005c3008d150c0e044c07583f1022a30c400f9505153e02dc68c411587b62a7a089c3f10a75034e3128d18802f181c300866105aa4ecca00806d21b6345454f897119be101c63440118cb60fa412e800d1a9a31c4369881726d204f407f8615036a0da2006c62f0676097415e865300220dfc192801709ea0fa46a685890da64da41be80dd027a044c4d98615287e052c1f783f101fe125c3238ef90966017c04081b51af21ebc534851b0b4a250c7958a9d01a623dc00683471e0a04547f640178022194c12e81ef0552005c4d9925b163a24e200bc0110ca607bc1548249005a192c683862f002e011603584b5008a3d4464b40178702023c33794590c1e005a047c09509c213ec3dd87c321ae208c0bd808f144d07be32c8105136612e416884948023194c12e8249057a0df40a581ef09ea0fbc1f48d4d07e21624a35805f18e21b4c40b808101ba04f407f86590fb64ecc81c8e8f011a0dcc3d785230d1a29a42d28f2b153e23dc5e48011149507be12481ef03ce05ec40d875f03f347b446841ef942e33d40168249021a0ce43b287c302b905ce0b481728253427471584ab07360c543c687670db60eec1de90cd228a03040f4812883d7068c14641d39452259c0a48a2e83a30f6c53440118fda34b420380111ccd055e029815729e2072a0abc05302ae072c62281632a6a230a0e5c06f02bd055e03781568343264c78b8b0a82af014c0af83a90509049e037805302f620943c6881b0f7a1d7c13286bf034e52ec1c88127161a074c73d8101067201d441c857b11862aea093c2650d7e52ec1c8817b104a1e347e88c63024e30148b78a74824f05ec40d87bd02ae18b40938c1506362a02029c1cb0b3e1a8c192868b00a606841528d4c80a7014c0e889e683a72b3c5688ad314762b320e8c1d10396167c35183250d161374029817b10361ef415281190c02025429d93350f9200742c481d303d613ec85d919914123c5c65941eb8b1202540b4893f064a1a2c26e837f02f620643e3881b0faa0cec34981ef19ee07d428f8ed30aaa037c0f589010326052ca1581310a320e4438793ff0e3e49ba0f7c16903de07d6099828883df1a4c192868b02f6206486b916107220e3c07e884483a7162429d809518be1cdc6358ed304f624aa0e8c05303a2) (q (ReplayFast.packedGroup 6 0x31ac02691ed04924ba404f8a55028d027e4df808713b9025e0068bb323e247b4080824900da0fc44b18c59126605244ef4093806231a468080eb02f6207404988130c46319a049c09718d1023e4a7820b012500c60188c6318d2032c0188c691a0205ec40e808f18d6027c4098c630c52027c634817b104a276c5fc8c4f119e038c192806f18be09ec630409f98d2318c04bc9b514d1023e6348031011e025c04f8ae90552029c0508c6108de09dc32c9506814f5414618828122a10286634817b00ab015440d409f813a028403e8aff0546029403e8543013e26f43328202813f31a40db85432a0e11bc04f40a5822e077a050cc6915e2054c83c8acc813b0f943c9409798d200c4047809d012d027e1be87cc812f027c634803118c6025c020808f02f6206c3af80a10a860d7408081d88143318c0528c68813f31a40188c63012e0104047809f014202964a3870715d9028608b83d3252240fc05088b5056a2a0a050c117207e0f4c6348c63008205ec40c90d70b12299439b86c103e20a8c167862f0c8e194c15a83031b3e37ec8228bfa813f31a4018808f013b0aa4574409798d200c40bd881d18c6340404a88130c52313a049c3950bc1023e7e88c62806331a4680803102f6206c40e875f0126007453482510672025c705808e812f31a40bd881b0ebe29a46ee801d012e01bc026409793b631a40bd881b14d220943c687d518c225645fc921518be1cdc0dd93fa81272ba4634803102f6206c3af85a10006170c12482a9039100c66348b630062278c124931a806300c45b18093012e09246be800315d1025e634950518dd024e0188b6318d206f4635883f02a2427457482f90c5e02040018667265612340df403198d22d8c34a803114d1023e04b8c4e811b069c20840838aee02e2040c2a9001501ee0bd881b012a01c640086b7029d01ae298802c80cb029c579880080c715040bf405b8d2a1a445bb89a716ca01662988f1680ab1004016404f93d20722021c0050b6500fe4dc862712fd006634e87e0802b00540368249001a007c0054015802a034c64b4015a8860034575800b0006232c00c8d4d0d761dec0718a0d2152040412485c307de00546d085431d52266200cc00d003100be0bd806d1036092405e40199592325c00c8be5012a034c5068c1b004b0e5451a401995922fcc0768a27105e334200ac00d002a009402f40158006005486d800b0022003401780190046168c1f483e7079e0f44141803f1e4e38c4403856d009d00fe887807115b6064200cc003002a00bc86d800b00220af400c8283008600fc85d40438006281201fcdf52146052c19d80dd227e04f42418f2f124e07cc0988c5f0e1e201c8c687471c690066005800311960fc440b8019004e3c9c6e8402f8bbe05fa00cd0db001a00940018807001a0fcc4b7847f0031009600188cb013e0aea00cc08118d2313c03581fe802b000c465800d0016167c32682ba801700341bb80eb00060ebc0054011801a000c465801101520aea008c011001a000c465916d0b1216442f780ad097612fc6f5817305160054342867f12224b8c1b98018802b000c2f78591097e199c465800d015a12ec6f5858902e612dc00885c30232482435284950492005400fc0d502f50056a2186d080232fc40218011235a00541be8003101202c200ac6870d06050a008c0430b122fc400186870b8609240068011002a017c012823b040e4ab463885ef07d205cc2d9801e804b063ca568186802b2c7407880f71db90046008840906ed004602f817306ee0d3c63883e900e100360128003001a1624021803f002200bc00a84f7097e05cc1be8b611a2a01ac7c58a8720de05dc0634015801a1624012800311961a1c192832d0b8603ac00a8d890da62fac1f48082807f00fc0064025801a010c012403f80aa1a1c1968b1d007d01561bc84f70bde12ec25f8deb2765010e0fe8bf10b1205cc1134025801a16240128b1d065a13c40d78379122100be6c085f9097e13da012c00d0b1201bc5f88b9f000603140178163097e3d1c333856b220206bc6d081af0006170c36983e9221e01c429d819126ca0d6c1a98024805f16240628def1a75004600184bb09ee1a0c1968b1d1ee2436a006c0030022170c006803f005e3dc4351837701d60b340028092805f00440068003005e010c02a83e90ded015600185c31b26365c36980fd2705010e0178003001a436c13488cb00860a841da4043a4ae018a017c00d000600441348325008600bc1f483d124824adc1aa801d0a76443c4a88054805f000c2e186d307520eac19288cb05a200bc00e89e5227e353495b889701fe0d24284805580c2089405840438676000c00690db002200fc2e1826911960af4a15801d05420b341688045201e02941b4868d00aa1b4c07781a913ca03741be814b008a341c89f851509ea383c53581850f5e2a7c53486a900f6010c40d88f71002101c4b68a711e3e2a3202ac02303822e140d9403fa766405c00185c3007e232c19286a300a64da47b189391bc253f407e80f902d20e3c8da8f6100c9003600180110b86232c1f1800d00aa364c58e8d9701fa4ecc9b4901680ab41848c491b50051003600188cb001a011696e819c801b01540018011001a18dc1f783ed0846170c1248269057a341c02c808d211610e402d86a300a6) (ReplayFast.packedGroup 6 0x22fc0e982c11d3100a6014803c809700d43ba803500160014018806b2956012c3538055007900a6202802c801700d4002803100d601b449283f326a24cac622862f10ae20ac12482a9059a0ddc0144005806a00142e089e2800b00d40028ee901d5001601a800b00060ddc2d08d7d0eea02041f88249202e270c0df862f059a0014014c0b5005100160188523000a19c2049c03d169a1c5c21e8b00806b032c019cc331a222e1c1cd8315012649c401a91831e1a4f0c40c8825029a00ca049cb8702960cfc01a8819104a00ce86b876900650196599916f154900ce7868c6f00660c5434a8f370f1a1abc8c18ba7073620e462e81291cea451425582dd03d2172413a80c1019e04ac4024035a63e2e4a002c377000900a63628a9f1016290a010c03d0052012c2d080350c4208dc01083e31afa168401a82390c4211d41778045812205e40228d9709ed00d69d9806505ee191ca9a803507163d7201ac567006a0ebc93d836f027e1902032c021009635f43238237047202446c1856b0aca06ac2c84021a062012c06280211b1232740498d3a8043012c06285a100ca15946be856705da1a940258021018a01942b285a1008a35f42b382ed276603d45a1836880cb35f40329154812711d421f40658096031403280211eb60aa42d0823716861d141d74065a65615ac0d58bf10569012e2d08d7d07ce11bc4eb82f1047202440139331264e05640d78db311762482014c03d00523ba446580910096008c29688bc80973624622402980520f8c1f6803d1afa405c39e841704720244013804b25ce2b7c032899d09ee06fa032c3b7046d012e30e83d901f615aa023c6af012500f667b8047016e33d401e80eb00960af40338cee8097011c6778065013233d401e80eb016e05a40a082a906ee012c5a38a4d27660bd40004065813201940238cf5007a03ac05b8c2916b605a40a08a5b00963ecc6154099808e33d401e80eb016e019c58d4065a0f233d2023ccf5019600f667a80471fa200f40238cf5016e218c06d806519ea41e46144065807a011c31382bd0c1633d405b818100f2036c5ea404780ca038c04c80b7163200f43058cf502f6206c3af91ed23e20924080896300da011a04cc03d20aa33d2032cb19016e00f43058cf506fe0c9400680650d72188c054808f802601f4150832526122794101819f07562ce2032ccf502f6206c3fb803d194a1a3c0328fc319f10196677803d19ea1abc05b8041012a06c201eccf502f620943c6881921ae20843f9881b0ee60cec34780b70372019405f808f15aa2b044a79213162a523c0f482dd018212ac01e408f99ea05ec03280bf016e02640338fd1011d026605f806519ea05ec412878d013102fe03280b700f202dc0328cf500ce2c647e88cee813330b45ec8b1f08062a4a047cc2912ae2f52032c0d319de02dc03280d3011e026406180bf1859030e03e83eb05462bfc0528543054e26f205fc0b70f962f6204cc3eb05520f94061408f811e0aa4679408f811e33d483c80e2811f33d4600862923520602032c0b700ca02540698cf502f6206c3de875f0fd2023c04c80e3055203a465c409999f60aa45ea408f80ca034c67a817b10361abc677808f05520334647408f977213e45e1406581a6019201ec39528ea0e1433c83230642066439287230fc602fc04c863d007a1752032c37f016e33d40bd881b0ee61d7c8f691f1049204044b180e1011e0192070ccf5016e03846148629180103860bd881b01ab1dcc3af808e81a733d40bd881b016e03460b4806d0492031c05e40cd89f232e2023ccf5016e33ec8fc903d103604043b98047191645e431293c6818f0aa400640c380fa365c06180132612080a061c07707ed02be1928eb1071e0abc0cf80ae8173206c3b99474812f1b540e640938126025a05bcc27141633d405b80eb1a0e33cc0bd881b1e3e322467b80b9012a04cc0d8803107da33ba05cc0eb141633cc0bd881b1e3e32241f8863319dd02de67b8cf51416030c063803119ae02dc353852b19a502de5058cf5018602e44f182490b62031c018881b1032209441b875f0f8e1e3407190cd06660aa45c086790cf62c6466980b70a561cec8b88a910d7a45ba05cca0b19de02e47e8817b163220dc0e240c794160fbc67b80b902f620dc07183eb0075030e01685eb19a502e600d82c3170502de678805319dd02c63118ca48153182c7f4862515ee2ee40068c8a807714540c0805d0552057a00dc33b058630cc19d82c31a22006c1cd833b01d61a5435483b1298e206441287690f1a0eec16e84ab0736182c9f781e9018218f43c287e301a2038401d834280370cec16186950d5220943c688190ed220843f9839b076218e4a6388f114224fbc1dd8211041a006c3888a9904e24e541a18679063e35642ea40a782b62dd2050c5291299027e2748138800f0e6c3b58789107a45148ac812f077638ac84e82e10182160c003409790021aec41e812881271aec3b38801107a1dac34b8595077e42749ef839b208638ac92189f901ca18ec31c814d0a26046a018c09318c600740498c63006202541f88e0a806331a401880971a02027c0bd881b1002319c3138ae8813f31a401880ea812f31a40498c6300623404005800d02f6206c3af8801012e189404f806d135a2eba04fc16907e231a40bd881b0ebe)))) (q (q (ReplayFast.packedGroup 6 0x1a3c27e805d2401007e124801f01d500a60758079005100ee12481c8802f012c01d817b10361ef44ba8017005a17a454440178076005c0298017009625d401d817b10361d7c02786bf04920ce408383ef00620ccc18c866f0cf619e454d8a8902f620643e388210fe60cec295840722e217442ea852105c209e43898616809f0fc400b404b807605ec0078a9914ba012c03480e3062e02e4550404b801e2a6401d817b01a2206a020c3ed000900ee52e803b01d6005c001800506ea02041f68aa1147e09241b081be807703ac00b803b000a0dd41f68aa1146225d412480b514e500ee00b806701d5005e54c800f8196005c01d91c70082003c12b8a9a801f012c0078072808305ec40d87e9016e00ee01d800f180500ee01d800f193100ee83c80e3009e03ac8fc881b0fee003c02585b100ae017ca638c950af602c498b803b008223da02fc00f009603ac8fc881b0fee1f543f483912856064c64a87a10162184c12486bd0d7e01040d38cdb007a15249fd405780ae0e44120942a80af531c2bd8268809f0aa4027404b81960254007804b1fd247dc3368a7a8097013c007817b10361d7c02b804b009e003c311862900be29dc1548a4680bf05ec0ca881a80af188c3148ca714f652141548bbe809705ec3ec831701722972007c24f02f6206c0ca87e91c9e003c54e403987ca01da007c24f001e005e0bd881b04924d12007c04b009e16c40078039002e0ecc4b14039801e0df4025803101660f9403080390086015c33185430ce1015e018854310ed010e20e911b188900e62a182250bbe0a645a2400f809e093c0bd881b10421e7c02580390166015c154805f0b6200c41538e8b015a311424a860921b65004284804301224d144e68a6b0b1205c401e83311e5623dc007854f045502b624882d480bf0cec15184d7027e12342d882a71d16148c15184d703c2130c0a5803109060af4622860927662d7c1f28493268a10c4013836501ba395c13f8e1e80af1994027824f0166015c62285a7054e11b47654057809e093c025830f055200c40bd881b0b62182486d804300be02b49a281d5007a16240be8f2b139a23dc198822b09c646ca01cc04f007202fc1548056817f258c33282a70222176a02bc04b0062093c0bd881b0f7a013c02b80ad88de0a9c62280908073093c02785f1055202b405f8039054e024201cc04b0062093c0bd881b0f7a00f455a8038817f17c462286450cce310c16a40ad809600c4127817b10361ef42d88609188a11bc02bc03d156a00b2025c24f02f6206c9a2804f032a1fa4727804b07d60254016881b0f7a1d7c2d889a11d4a25ac4be8979066202e415489688097093c0bd881b0fd2013c025896304924cfa025c04f049e05ec40d87730ebe012c02b87f702020444a5482490be201f426993090bb6116c1538a45228e02b202bc3eb049e05ec40d87bd009e02fc0608057020252a412485f10542030ca158b53075635cc0168a0f08ce057401e40c38346047202bc07d26ba07740cf8865033e068c03e820300ad0306127817b10361dcc3af804f017e012c07140bf87d6005e12780171dee00e2056c25714a102461e3809126624c9c4d1819725c645b433f80ad04860dca059c0c3009d02862b2803c812f4d0ca4781930af61534049cd470079013e7e8809301422b2c050804f1fa2025a050c09301c616c4065817b009e1d7c18b91ed0172066a04bc75f290a28e2049cfd101261ae41164093812616c405080b3018218a4065817b104a1e34411871910361d7c3948fd115f22b5c4c6892f077a0f0403782db02ca00f4347810900720fac0188535020e52a40b080968143030431480bf0c16032c0bd88250f1a206c3de85b11fa2024c062803d15f22b5c445892f02ca03341c883ab07520ef41dd94c70762135c107821505f215fc31782dd0192199c3f1863d0b8a18241f580a100720e2c9eb810128f103360bd881b0f7a266c0508405007103164c189ca81833f447f48b2c817f032c0bd881b1fa202fc44a8b28817f01e47e880bf0ae5026e40c87c721ae206c3ea85810afa0334171917a81270304049809b0585030604980c104321afc30583eb01ae01bc7e88031058605ec40c87c721ae206c3ea8b2d0ae600f4062917b125a0b8ca308b11019b138c28e9171043a4e4a062c03d29de2cb2060c093018200f435982c302f6206c2d88fd10ae62dfc40040c1812602fe2d881ca8127024c05f85b101963f4404a817b064a2c3c7f48941130600f413d8b028127045c03c816b013a032c0bd881d103600f41928fd10ce6024c35c862904f62bd205fc0bf058613d404d40bf80f202fc060803d061a262c29e40c1819613d404a85471396060205fc0cb02f6206c3de890b007a2ad401883df11720eac1c582b1004e059c0e38685043e26ba05bc6290b7502d6357812c815307ec6b98a2281373f440bd881b0f7a1d7c01c89851319026601c8a1113d23e4a03fd4410135016e0868e8280ab05ec002404f903605ec065404b80fe47c2014c17b10361d7c027400b92ca026a002c0eb006a1684002800301021dd41bb83af138641440ba905a800b00c401a800500d6012c300801d00b61a9c40d87bd005200d402586010b42270c0058b9d0b82405c002801d012a00c4035806f08de526c24a839f0cae500410487c5067a) (q (ReplayFast.packedGroup 6 0xc5403680e30ee2082c4c3800680eb019404c8055012e0244311803f008a011c0468074813301540338099012e024402a80e30e7e013a04cc325013e00f404084e321e2017a04bc3f102820052002c005245901fe002807e81230014687408f800a2582045c0051a29021e0028988810b00145984081800a0c2203dc005182101de002944a80eb00147bb4073800a4e82038c005288501b600288fe80d700145e74067800a337a032c0051871018e0028c7c80c30014605405f800a325a02cc00513d5015e0028a1680ab001468c404f800a2a7a026c005155d012e0028b2a808b00145c64041800a32a201fc0051a3900ee0028cd0806b00145de4033800a2742017c005137500a60028a5280470014513401b800a29e200cc00514c5005e0028a40801f0014503400ba02a00f2004c4e900790016005817b10361d7c007800502d201b412480090391002e007800502d201b412480090015003e0078d110012038c0078c33002e206c0bd8f9f0075005e06a80048013006400480050552019a004c0170012003c1bb93b3010a000200bc005064a006415482b1002e53c41c880290af625ca00bc00f00320024002801702f6206c3ea82a900460ac49d983250ffa00a41c8838f0326067c00d90871e3900a60bd88250f1a003c014402382f620943c6800f0032001401188b90ffa0e44014d4c70065005e00c82a9005200d419280090c12005c0078265005e19fc9d9803f01160dcc1099067067e05b43f8403f805200d40048005003200bc2d785ad0d0a18240079363169e028c0b3895300c500be0028019005200d40bd881b0faa0c940048609001e00fc310845b05620cfc0209363008a1e4c0138063005e094a022c029006a0c940048609000a0064007898b08e63e6c6b787fd06aa41ca020d4f111720e3c01e87fd11ce064c8bc8556807f001400c8029006a099419280090c12003c3178647015e00fc1c894f122621ff449680751fc500fe0bd88250f1a003c1d8803380ca3102014c01d000b006401482a900661afc124803f000a05ec40d875f23da013201fc02900661afc12480190552079c014803f00320fbc01982a90d7e092400481f90ece20949d28d16806700fc1f68031003200fc1f88009195e206c3de806b012a1684019802c807f003c4348019055200a201dc009001e4e945c84033956a13ec01e84dd134500a600b803b04a200cc014800f0012498c657931b0eee206c053875f013100ee0198029001e263c5838f170a4e2c4a019c029001e2c9401482650d7e0fac02a881b0ebe0024304800f002e09446ee803300de1ff42c48fe280670f941f5803112462fa47ea8407179900a601d801704a200cc020817b10361d7c0e48033007600fc241806f07da00f401883f10266286400b8251012a053c035817b0052280201fc0190082001435f915504bd00ee01983ed07e2427c0168f17131900ce91386be805f025422d846f007a1ff4530401b807a02543fe855527f6297a004c0190c8a00bc00480330076039c00d403b801e2e1a019c0190b4e002480b802f001e00cc30285f680130024192831302f6206c3b9802f001e2f7c0228d1080130024025802f00321a8c2d3868b188a116c26e817b10361f54007803f1d9e00f48bc803a807f1a8c2d3868b09ba05ec04a803f009e181409384e4809f055c4ea40098032169c351868b09ba05ec40d87d5005e003c00483eb009d002600c80090b4e1a8c34583a500ae19149588d4c80af00642d386a30d1613740bd881b0faa00bc007804f812a191462289ab08b600ec01e404b803200bc154800f02f6206c3b98d1101c60c5c022d475186500fe40d87d5001e00f4622845b00771ff42a9402f80324ba4913801f8c0231141e792e90472191415182cd0cce12b424690f5008a08da00cc01f009e00bc1f8804f01c6007c027802f07da00c4099801f002e012c01d804f005e00fc00180eb02f6206c3af91ed0492170c2c992e923e2206402b818b13fa0064504405780961ae483c802d120a307a01fc0eb02f6206c3af83ed00620fc4035803f1bba47b40d0824925d2015c4c08997010e264202bc81b0ebe2954016403f807e016455f8627178d00be01780ea809f00ec025801f001a013ca60800d01d605ec40d87bd07da01bc018803d0a624f5c0869432809f007c02783f10059013e00f800d2982012a01dc01f0076003403c403b803e03ac0bd881b0ebe05a401d806c809703ac00f80170096036c0bd881b0ebe06044008fe902e6013a025c0eb02f6206c00f805700be01b4124882b00f64f6c0308b9b00961452030c17b00e2206a02fc0eb02f6206c02f8181100201bc564405f80a6007a02bc0eb02f6206c006801515922004029c3f10129013e33a86b115fa2cea025c5c1121a06b42748f2d173234ec2f784bf0dd900a640c90d710361f54014809a803f007c0078d10803f003c00f8d0c805315f49c9860d0b01007e00f802901d60c940078a1123f2206c78f8c9119b201bc01e907104f500a6007801f142247e4412878d10361dcc3af80e3020630ca00fc01f0052012c0758325011d012e00f805d001e34448fc881b09fa03ac1928801012a027c8bc401f803e00a40078d1101c647e440d8819104a1dcc86b878d009e012c61980970129013e00785f105f23b12025c00f1a22) (ReplayFast.packedGroup 6 0xa8c57f8017014a18fc03b85430bbe4282006c03f00ca002c01c80910026038c743804a800f0074009802f00ea017c007803f0d720034033801d0026002c0038064801f017c00680910c520112006c01d005e002c1fe803910b200343518c450b4e191419385f504c6181433086c105a90036005801d005e00e40338065054e0244006800b003a00cc01f805f072a02048a589c1004615ec0468027001d00ce00e801301c500be00e801300d1008e34c91610af615f4049401d80ca00cc000807b003a00dc048803b004601640178629004900ee019801d006e00ec000807b012200f40208629026e42a201ec8cf13da017a01dc033000201ec00e8037012200d431488130052029c3f54033807e00c602586af005b00dc037401d803a002c1f586af0d66246c0358086803b007401b809100433e14025401d803a000403f8090803b00fc042803c8013002c004809300e615ec03886c30c46015200bc00900e234ec00ac071001d0046128804a801f0024050400b80ca003c04a800b0d6a1dbc8ec831728ea00fa007c00f008e038a007c00b005a020c02b400b8016003c316804a801f003c02f400b801e00ec00b805d00220054005828c802f00f400b81b9001e019400e8031012218a4020839500c61a6a00ec249002e1ae418b83330eca1f0c033802d021a02a200bc03b001e005c030801d0065005e00780210062005a010c2490042457c01140218076003c02f801d801e18a40488003003a01b401088c706fa0ddc046816680770004071800f0092010401d86290c4a024402a8003011235f401182491c2e0b440808eeb1e7d0126016800f00be022402980568063000c6be400f8092016c018800f0122188c02a86b9062e022c01d8c311f9a4a140118101021601f4151808f15fe077a045c05b06fe003c048807f00b602161ca8064810320f43b992a880b7003c048862b007a012a024c00f012218ac0254031801e0244315804b006200f600080e28063019c016800f0122188c02a86b9007a295c047805700fa0a8c57f8929006100f6269800f0122188c02a86b7007a268404587890c0a1914032803f26ee484a01ec31709be0f5c52a403189a6541c1538d88801f05a40168031001e0154313804b00ce0044001803f00ae01940718105072a08c402d8049007900c600780550c4e0004025400f87da14ec141800f07ce010c040801f0062279c3ba4031811600c403340819dd201c46ea401f80ee18fc850400f8b4205a400183ed003e031c86d85c3050614ec045824921460214018800e80db01244639334804f01b401340018552246c00080c701220154311807900ae00b404d8bec80f30aa4051406b80e23112031c063021a0162034c04b012218ac07182590791014e03286290c4a024402a801d14560dd2023c00100d2004e02980130122020402386b31f09014e035802d00a60202035c001013a01e2009c095000201e404f806b00260ac472391c2810300040254053808e15bc359805300df3e140484053800201a2023c06b000201e4029806f008e01cc25f8b5880a7000403c80130562365c01384f70015004e029806d00e5000600980c701220aa402a8597010201ac15b8001071e00e4344809500e6116c77840818026017c01f808105520152040c0c7012218a4009809f0d5e1f4c22e8f7500cd011e035808080270aa40f180990542011c0098269065a25dc2ed8d5f16a5011e03e82a102d2279424a80ab033e134c0ee8b531b3e0eca022c03f00ca011c022409985520262054c4df0a01029e12b809080ef01dc01f409f8ae2017a01ec193007900c62038030807b159c01e40818ad200f2039c56b007901c6237803c80df11d401e406d88ee00f2035c1a70079014e277803c809313c401e4037806e014c038403780e201cc037801981221ae4071804f04ae0f22007c06b062e003c1418048802f0244006c62900bd0016357803e8003001400082cf0716027c0ed82a9001a017400082f900aa0e44358807121e60192000c2a900aa1ac4002800d012201742cb800100e24f2a000c0050002005a002c2a90716027c5a9806f00e60154358800d013202443118813229e1efc01680051d49005e154800d00720fea000c2a900aa0e2c04f800d012200045a9806c80030aa402a800d0122165c311838b05de000400b807100aa42ac778862f0cce13644f08abb015e00f200bc0010552015400680910b2e188c15282ef04c600e404a801707563b1c01b8666802f405c1bb9191002d0006154800d054a098c05386052766022c1548055001a024431182a507160bbc01c809501020eac24583770002005c12b8d7f088a13ca00bc0170032011c026408180720254006809101020152053c2a9001a024403893d300a9027e05380a901620aa402a8039013d020632980ad0af62674040409f812a027a058c0c7014d02a67048ef901520aa41248055001a02442cb86230d6244840518094815f117402f40ad81b2022c37989c70099029e0fd931c814700e404c807100aa025c04fd3d30121026e12b804e8133025c02a8091007201b6037807327a500e6036807d013201bc2c482692612080c01c409980da01d603a8064811b069401e407581c61f2c01f406d80aa025c0488623013201d4032806700be00fc003c965229600f402289650372))) (q (ReplayFast.packedGroup 3 0x1940488441004a0132004c07b000e024446e8034800f0034025800700121acc016400d80020194006803f072a038a006c0010012003401f80670462038a006c00700ad002601f80070016002403c8030801300fc0718085000e01ec01b809111d6002c0048193070a1dec42186bb22c2188c2bd801500a9001e007800d0026002c00380170c8e085a003c00b07d60034009800f0566010c01f8065000e18fc03b9059003a007c2ef93110d02139430490a6803b06e400584f50a86052c08b8ec3030a060c0b88de71f2e3c8401580bb03ca037c08787030e121c343728131039e0142007c00d00160fac003807d0832) (q (ReplayFast.packedGroup 2 0x38c1ca8eef0326008a003c065007e012c00380090c5a017a003c6af0096001c01b86bb0f1a20543a8804f0022172c18092150596070c02b4009800a0fc40054007800a050400540058122002c0038079002600dc0028020800f01ec00c8007001200a2003c065000e024400686290082006c053915e801b) (ReplayFast.packedGroup 1 0xe00140058003012e35f4124806500ce001c00080bd000e00fc000800b107a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40175 : (runProg 6 (evenMask 217) (s40175,get4 s40175 0) p40175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,Z7601,(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5600 u96 96),Z1768,Z1768⟩,⟨(R u120 Z2693 120),Z6887,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4207,(R Z7780 u52 52),(R (R Z295 u66 66) u69 69)⟩,⟨Z943,(R Z5151 u84 84),Z943,Z943⟩,⟨(R Z1923 u69 69),(R Z5717 u107 107),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2956 121),(R Z7051 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R (R Z4666 u48 48) u112 112) u124 124),Z440,Z440⟩,⟨Z1193,(R Z5267 u127 127),Z1193,Z1193⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z5830 u124 124),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩,⟨⟨Z590,(R Z4924 u96 96),Z590,Z590⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5481 u48 48) u112 112),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2417,Z6764,Z2417,Z2417⟩,⟨Z3611,(R Z7444 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7692 u28 28),(R u65 Z31 65)⟩,⟨(R Z805 u96 96),(R Z5050 u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1817 u107 107),(R (R Z5619 u96 96) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6918,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4374,Z7827,(R u71 Z322 71)⟩,⟨(R u85 Z1051 85),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1990 7),(R Z5745 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7102,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4762 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u57 Z1253 57),(R Z5290 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R Z5858 u124 124),Z2213,Z2213⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩,⟨⟨Z629,Z4958,Z629,Z629⟩,⟨Z1571,(R (R Z5512 u96 96) u107 107),Z1571,Z1571⟩,⟨(R u121 Z2538 121),(R Z6796 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,(R Z7481 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R Z7728 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5100 u84 84) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1852,(R (R Z5642 u96 96) u127 127),Z1852,Z1852⟩,⟨(R Z2850 u56 56),Z6948,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7852 u52 52),(R u7 Z342 7)⟩,⟨Z1089,Z5227,Z1089,Z1089⟩,⟨Z2024,(R (R Z5770 u48 48) u112 112),Z2024,Z2024⟩,⟨(R Z3233 u64 64),Z7154,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z540,(R Z4834 u96 96),Z540,Z540⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R (R Z2292 u107 107) u124 124),Z6716,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3503,(R Z7305 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z659,(R Z4980 u96 96),Z659,Z659⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5542 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z6834,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3712,(R Z7524 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4086 u107 107),(R Z7756 u28 28),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5123 u84 84) u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1894,(R (R Z5680 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7002,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4587 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5246 u96 96) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4887 u48 48) u112 112) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,(R (R Z5441 u96 96) u124 124),Z1381,Z1381⟩,⟨Z2336,Z6741,Z2336,Z2336⟩,⟨Z3566,(R Z7393 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z5000 u124 124),Z705,Z705⟩,⟨(R u98 Z1740 98),(R (R Z5567 u48 48) u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2646,Z6863,Z2646,Z2646⟩,⟨Z3754,Z7563,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7613,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z5028 u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5604 u96 96),Z1779,Z1779⟩,⟨(R (R Z2716 u84 84) u124 124),Z6892,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z4223,(R Z7789 u52 52),(R u7 Z305 7)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R (R Z5725 u48 48) u112 112),Z1934,Z1934⟩,⟨(R u121 Z2963 121),(R Z7066 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R Z4691 u127 127),Z453,Z453⟩,⟨(R Z1206 u56 56),Z5272,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u98 Z2177 98),(R (R Z5837 u124 124) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3417,(R Z7250 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z594,(R Z4928 u107 107),Z594,Z594⟩,⟨(R u85 Z1484 85),(R (R Z5489 u48 48) u112 112),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6779,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3615,(R Z7450 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7696 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5059 u84 84),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1827,(R Z5626 u96 96),Z1827,Z1827⟩,⟨(R u62 Z2789 62),Z6926,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4387 u107 107),Z7831,(R u71 Z330 71)⟩,⟨(R u85 Z1058 85),(R (R Z5186 u84 84) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1996 7),(R (R Z5752 u124 124) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7123,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z500,Z4772,Z500,Z500⟩,⟨(R u121 Z1277 121),(R (R Z5294 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,(R (R Z5871 u124 124) u127 127),Z2246,Z2246⟩,⟨Z3452,Z7283,Z3452,Z3452⟩⟩,⟨⟨Z637,(R Z4964 u124 124),Z637,Z637⟩,⟨Z1590,(R Z5517 u96 96),Z1590,Z1590⟩,⟨(R u121 Z2547 121),(R Z6804 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7486 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z155,Z3931,(R Z7735 u28 28),Z155⟩,⟨Z864,(R Z5105 u84 84),Z864,Z864⟩,⟨(R u98 Z1856 98),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u120 Z2855 120),Z6958,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4486 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5233 u124 124),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5777 u124 124),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4852 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1365 u28 28),(R (R Z5424 u48 48) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2296,Z6724,Z2296,Z2296⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4984 u48 48) u96 96) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1675 1),(R Z5550 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2626,(R Z6841 u28 28),Z2626,Z2626⟩,⟨Z3718,(R (R Z7529 u28 28) u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),(R (R Z7761 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z919,(R (R (R Z5131 u48 48) u84 84) u112 112),Z919,Z919⟩,⟨Z1900,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1900,Z1900⟩,⟨(R u57 Z2938 57),(R Z7025 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4619 u107 107) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),(R (R Z5251 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R (R Z5809 u107 107) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩,⟨⟨Z578,(R Z4907 u84 84),Z578,Z578⟩,⟨Z1388,Z5454,Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z6745,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,Z7402,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),Z5008,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1746 98),Z5572,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2651,(R Z6867 u52 52),Z2651,Z2651⟩,⟨Z3776,Z7583,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7623,(R u1 Z14 1)⟩,⟨Z770,(R (R Z5036 u48 48) u112 112),Z770,Z770⟩,⟨Z1790,(R Z5609 u96 96),Z1790,Z1790⟩,⟨Z2740,Z6897,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z312 7),Z4314,Z7795,(R u7 Z312 7)⟩,⟨Z969,(R (R (R Z5165 u48 48) u84 84) u112 112),Z969,Z969⟩,⟨(R u98 Z1957 98),(R (R Z5732 u48 48) u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3020 57),Z7078,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z467,(R Z4742 u107 107),Z467,Z467⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5278 u48 48) u107 107) u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2198,(R (R (R Z5842 u48 48) u112 112) u127 127),Z2198,Z2198⟩,⟨Z3425,(R Z7254 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z598,Z4932,Z598,Z598⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6784,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3642,Z7457,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7712,(R u1 Z41 1)⟩,⟨(R u1 Z821 1),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5631 u96 96) u127 127),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2836,Z6933,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4399,(R Z7838 u52 52),Z334⟩,⟨(R u85 Z1067 85),Z5208,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u71 Z2012 71),(R (R Z5759 u107 107) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z514,Z4778,Z514,Z514⟩,⟨(R u26 Z1296 26),(R Z5301 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2256,Z6151,Z2256,Z2256⟩,⟨Z3471,Z7289,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u69 69),Z4969,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5525 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2560,Z6811,Z2560,Z2560⟩,⟨Z3689,Z7497,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z162,Z4002,(R (R Z7739 u28 28) u52 52),Z162⟩,⟨(R u26 Z875 26),(R Z5111 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u98 Z1860 98),Z5657,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2877 u127 127),(R Z6969 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4510 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u85 Z1108 85),(R Z5237 u96 96),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u120 Z2062 120),(R (R Z5788 u124 124) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3323,Z7166,Z3323,Z3323⟩⟩,⟨⟨Z550,(R Z4866 u124 124),Z550,Z550⟩,⟨Z1372,(R Z5429 u124 124),Z1372,Z1372⟩,⟨Z2310,Z6728,Z2310,Z2310⟩,⟨Z3531,(R Z7353 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z680,(R (R Z4989 u96 96) u124 124),Z680,Z680⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5558 u107 107) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2634 u52 52),(R Z6845 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3729,Z7547,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z269,(R Z4151 u84 84),(R Z7765 u28 28),Z269⟩,⟨Z926,(R (R Z5139 u84 84) u107 107),Z926,Z926⟩,⟨Z1908,(R Z5700 u124 124),Z1908,Z1908⟩,⟨(R u57 Z2942 57),Z7031,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4649 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5257 u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2128 121),(R (R Z5818 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7210,Z3376,Z3376⟩⟩,⟨⟨Z582,(R (R Z4912 u84 84) u107 107),Z582,Z582⟩,⟨Z1392,(R Z5463 u127 127),Z1392,Z1392⟩,⟨(R u62 Z2356 62),Z6750,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z5013,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1755 98),(R Z5583 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2657,(R Z6876 u52 52),Z2657,Z2657⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7628 u52 52),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),(R (R (R Z5041 u48 48) u112 112) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1813 u107 107),(R Z5613 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2745 u21 21),Z6910,(R Z2745 u21 21),(R Z2745 u21 21)⟩⟩,⟨⟨(R u7 Z317 7),Z4327,(R Z7821 u52 52),(R u7 Z317 7)⟩,⟨Z982,(R (R (R Z5172 u48 48) u84 84) u112 112),Z982,Z982⟩,⟨(R u7 Z1981 7),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7088,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4750 u127 127),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5285 u48 48) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2208,(R (R (R Z5848 u48 48) u112 112) u124 124),Z2208,Z2208⟩,⟨Z3437,Z7262,Z3437,Z3437⟩⟩,⟨⟨Z621,Z4952,Z621,Z621⟩,⟨Z1559,(R (R Z5508 u124 124) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z6790,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7472 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,Z7718,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z5072 u84 84) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u98 Z1848 98),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2842,Z6940,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),(R Z4422 u96 96),(R Z7846 u52 52),(R u7 Z338 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5221 u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u71 Z2019 71),Z5764,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),(R Z7136 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R Z4827 u96 96),Z519,Z519⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5308 u124 124),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2283,Z6675,Z2283,Z2283⟩,⟨Z3489,(R Z7297 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z652,Z4975,Z652,Z652⟩,⟨Z1614,Z5534,Z1614,Z1614⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z6815,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3696,Z7517,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,(R Z4042 u124 124),(R Z7751 u28 28),Z185⟩,⟨(R u26 Z882 26),(R (R Z5117 u84 84) u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1869,Z5668,Z1869,Z1869⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6992 u28 28),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R Z5241 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3337,(R Z7172 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z557,(R (R Z4876 u48 48) u112 112),Z557,Z557⟩,⟨Z1376,(R (R Z5434 u96 96) u107 107),Z1376,Z1376⟩,⟨Z2320,Z6733,Z2320,Z2320⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4994,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5562,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6851,Z2642,Z2642⟩,⟨Z3738,Z7557,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z288,(R (R (R Z4163 u48 48) u84 84) u112 112),Z7776,Z288⟩,⟨Z938,(R (R Z5146 u84 84) u124 124),Z938,Z938⟩,⟨(R Z1919 u69 69),Z5712,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7036 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4655 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5261 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2149,Z5823,Z2149,Z2149⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨Z586,(R Z4917 u84 84),Z586,Z586⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5471 u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2368 62),Z6757,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3595,(R Z7421 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),Z5017,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2662,(R Z6881 u52 52),Z2662,Z2662⟩,⟨Z3805,(R Z7594 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,Z7602,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z5024 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1770,Z1770⟩,⟨Z2695,Z6888,Z2695,Z2695⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4211,Z7783,(R (R Z296 u66 66) u69 69)⟩,⟨Z954,(R Z5153 u84 84),Z954,Z954⟩,⟨Z1924,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1196,(R Z5268 u107 107),Z1196,Z1196⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z5831 u127 127),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3412,Z7244,Z3412,Z3412⟩⟩,⟨⟨Z591,Z4925,Z591,Z591⟩,⟨(R Z1470 u30 30),Z5482,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2418,Z6766,Z2418,Z2418⟩,⟨Z3612,(R Z7446 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨(R Z806 u112 112),(R Z5052 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1818,(R (R Z5621 u96 96) u107 107),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6919,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4375,(R Z7828 u52 52),(R u71 Z327 71)⟩,⟨(R u85 Z1053 85),(R (R Z5181 u84 84) u124 124),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1992 7),(R Z5746 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z7105 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R Z4764 u84 84),Z493,Z493⟩,⟨(R u57 Z1254 57),(R Z5291 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z5859 u127 127),Z2242,Z2242⟩,⟨Z3446,(R Z7276 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z631,(R (R Z4959 u48 48) u112 112),Z631,Z631⟩,⟨Z1574,(R Z5513 u96 96),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6799,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7483,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,Z7729,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z5101 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R (R Z5645 u96 96) u124 124),Z1853,Z1853⟩,⟨Z2851,Z6950,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4462 u96 96) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1095,(R (R Z5228 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2030,(R (R (R Z5772 u48 48) u112 112) u124 124),Z2030,Z2030⟩,⟨(R Z3234 u64 64),Z7155,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4838,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1362 u28 28),Z5421,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6718,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3505,Z7313,Z3505,Z3505⟩⟩,⟨⟨Z663,(R Z4981 u96 96),Z663,Z663⟩,⟨Z1659,Z5543,Z1659,Z1659⟩,⟨(R (R Z2608 u118 118) u122 122),Z6835,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3713,(R Z7526 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4094 u48 48) u112 112),(R (R Z7757 u28 28) u52 52),(R Z192 u84 84)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1897,(R (R Z5687 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u120 Z2923 120),Z7017,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4590 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1149 7),Z5247,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5802 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7186 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z573,(R (R (R Z4888 u48 48) u112 112) u127 127),Z573,Z573⟩,⟨Z1384,(R (R Z5447 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2339,Z6742,Z2339,Z2339⟩,⟨Z3568,Z7398,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1741 98),(R (R Z5568 u48 48) u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2647,Z6864,Z2647,Z2647⟩,⟨Z3756,(R Z7564 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7614,(R u1 Z11 1)⟩,⟨Z758,(R (R Z5029 u48 48) u112 112),Z758,Z758⟩,⟨Z1782,(R (R Z5606 u96 96) u124 124),Z1782,Z1782⟩,⟨Z2719,Z6894,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4225 u48 48) u112 112),Z7791,(R u7 Z306 7)⟩,⟨(R Z966 u84 84),(R (R Z5159 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u34 34),Z5726,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7067,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4733 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1207 u56 56),Z5273,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5838 u48 48) u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3418,(R Z7251 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z595,Z4929,Z595,Z595⟩,⟨(R u85 Z1487 85),(R (R Z5490 u48 48) u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6780,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3616,(R (R Z7451 u28 28) u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7698,(R u1 Z37 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5060 u84 84) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1836,(R Z5627 u96 96),Z1836,Z1836⟩,⟨(R u62 Z2790 62),Z6928,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4391,Z7834,(R u71 Z331 71)⟩,⟨(R u85 Z1060 85),(R (R Z5188 u84 84) u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1997 7),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7126 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4774,Z503,Z503⟩,⟨(R u121 Z1279 121),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6015,Z2250,Z2250⟩,⟨Z3454,Z7284,Z3454,Z3454⟩⟩,⟨⟨Z638,(R Z4965 u127 127),Z638,Z638⟩,⟨Z1591,(R (R Z5519 u96 96) u124 124),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z6807,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7491 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,(R Z3939 u107 107),(R Z7736 u28 28),Z156⟩,⟨(R u26 Z866 26),(R (R Z5106 u84 84) u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u98 Z1857 98),(R Z5654 u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2857 120),(R Z6961 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1102 u30 30),(R Z5234 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5781 u124 124),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3319,(R Z7161 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4861 u48 48) u112 112),Z546,Z546⟩,⟨(R Z1366 u28 28),Z5425,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2297,Z6725,Z2297,Z2297⟩,⟨Z3515,Z7325,Z3515,Z3515⟩⟩,⟨⟨(R Z677 u30 30),(R Z4985 u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1677 1),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2629,(R Z6842 u28 28),Z2629,Z2629⟩,⟨Z3719,(R Z7530 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,(R Z4135 u84 84),(R Z7762 u28 28),Z247⟩,⟨Z921,(R Z5134 u84 84),Z921,Z921⟩,⟨Z1902,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z7027,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4622 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5810 u107 107) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7200 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z579,(R (R Z4908 u84 84) u96 96),Z579,Z579⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6746 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,Z7404,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z5010 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1749 98),(R Z5579 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩,⟨Z3778,Z7584,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,Z7624,(R u1 Z15 1)⟩,⟨Z772,(R (R Z5037 u48 48) u112 112),Z772,Z772⟩,⟨Z1791,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1791,Z1791⟩,⟨(R Z2741 u21 21),Z6898,(R Z2741 u21 21),(R Z2741 u21 21)⟩⟩,⟨⟨(R u7 Z314 7),Z4315,Z7818,(R u7 Z314 7)⟩,⟨Z971,(R Z5168 u84 84),Z971,Z971⟩,⟨(R u98 Z1963 98),(R (R Z5733 u48 48) u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3021 57),(R Z7080 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z470,(R (R Z4744 u48 48) u112 112),Z470,Z470⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨Z2202,(R (R Z5843 u48 48) u112 112),Z2202,Z2202⟩,⟨Z3427,(R (R Z7255 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z599,Z4933,Z599,Z599⟩,⟨Z1554,(R Z5498 u127 127),Z1554,Z1554⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,⟨Z3644,(R Z7459 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,Z7713,(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R Z5068 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1845 98),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2837,Z6935,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),Z4407,Z7843,(R u7 Z335 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5209 u96 96),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u71 Z2013 71),(R (R Z5760 u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z515,(R Z4782 u124 124),Z515,Z515⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,(R Z6411 u28 28),Z2258,Z2258⟩,⟨Z3472,(R Z7290 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u69 69),(R Z4970 u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5528,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2567,Z6812,Z2567,Z2567⟩,⟨Z3690,(R Z7499 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z163,(R Z4014 u107 107),(R Z7740 u28 28),Z163⟩,⟨Z877,(R (R Z5113 u84 84) u124 124),Z877,Z877⟩,⟨Z1862,Z5659,Z1862,Z1862⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6985,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4526 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R (R Z5238 u96 96) u107 107),Z1114,Z1114⟩,⟨(R u120 Z2068 120),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3326,Z7167,Z3326,Z3326⟩⟩,⟨⟨Z551,(R Z4867 u127 127),Z551,Z551⟩,⟨Z1373,(R Z5431 u96 96),Z1373,Z1373⟩,⟨Z2316,(R Z6729 u52 52),Z2316,Z2316⟩,⟨Z3534,(R Z7358 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z683,(R (R Z4990 u96 96) u127 127),Z683,Z683⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5559 u48 48) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2635 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,Z7548,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4154 u84 84) u107 107),(R (R Z7766 u28 28) u52 52),Z270⟩,⟨Z928,(R (R (R Z5141 u48 48) u84 84) u112 112),Z928,Z928⟩,⟨Z1909,(R (R Z5707 u124 124) u127 127),Z1909,Z1909⟩,⟨(R u57 Z2943 57),(R Z7032 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4650 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5258,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R (R Z5819 u48 48) u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3378,Z7211,Z3378,Z3378⟩⟩,⟨⟨Z583,(R Z4913 u84 84),Z583,Z583⟩,⟨Z1393,(R (R Z5466 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z6751,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,(R Z7413 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5014 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5586 u124 124) u127 127),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2658,Z6878,Z2658,Z2658⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,Z7629,(R u65 Z25 65)⟩,⟨(R Z783 u48 48),Z5043,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1814,(R (R Z5615 u96 96) u124 124),Z1814,Z1814⟩,⟨(R u85 Z2758 85),Z6912,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4342 u48 48) u112 112),Z7822,(R u71 Z319 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7090,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4758 u84 84),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5286,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2209,(R (R (R Z5849 u48 48) u112 112) u127 127),Z2209,Z2209⟩,⟨Z3439,Z7272,Z3439,Z3439⟩⟩,⟨⟨Z625,(R Z4953 u96 96),Z625,Z625⟩,⟨Z1560,(R Z5509 u96 96),Z1560,Z1560⟩,⟨(R u57 Z2524 57),(R Z6791 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,Z7474,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,Z7723,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),(R Z5088 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1849,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1849,Z1849⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z339 7),(R Z4427 u96 96),(R Z7849 u52 52),(R u7 Z339 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5222 u96 96),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2021 71),(R Z5767 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7141,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z520,(R (R Z4829 u96 96) u107 107),Z520,Z520⟩,⟨Z1341,(R Z5309 u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6713,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3495,Z7300,Z3495,Z3495⟩⟩,⟨⟨Z653,(R Z4977 u124 124),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5535 u48 48) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u58 58),(R Z6816 u52 52),(R (R (R Z2586 u34 34) u52 52) u58 58),(R (R (R Z2586 u34 34) u52 52) u58 58)⟩,⟨Z3707,Z7518,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4055,(R (R Z7752 u28 28) u52 52),(R (R Z188 u66 66) u84 84)⟩,⟨Z887,(R (R Z5119 u84 84) u96 96),Z887,Z887⟩,⟨Z1871,(R Z5670 u124 124),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z6996 u28 28),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z386,Z4559,Z386,Z386⟩,⟨(R u7 Z1137 7),(R Z5242 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u112 112),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩,⟨⟨Z559,(R (R Z4883 u48 48) u112 112),Z559,Z559⟩,⟨Z1377,(R Z5435 u96 96),Z1377,Z1377⟩,⟨Z2321,Z6735,Z2321,Z2321⟩,⟨Z3550,Z7377,Z3550,Z3550⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4995 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5564 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z6852,Z2643,Z2643⟩,⟨Z3739,(R Z7559 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z289,Z4195,Z7777,Z289⟩,⟨Z940,(R (R Z5147 u84 84) u127 127),Z940,Z940⟩,⟨(R Z1920 u69 69),Z5713,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2947 57),(R Z7043 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4658 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1183,Z5262,Z1183,Z1183⟩,⟨(R (R Z2157 u34 34) u58 58),Z5824,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨Z587,(R (R Z4919 u84 84) u124 124),Z587,Z587⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5472 u127 127),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),(R Z5019 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5597 u96 96) u127 127),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2663,Z6884,Z2663,Z2663⟩,⟨Z3806,(R (R Z7595 u28 28) u52 52),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7603 u52 52),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z5025 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,(R Z5602 u96 96),Z1771,Z1771⟩,⟨(R u120 Z2698 120),Z6890,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4215,Z7787,(R (R Z298 u66 66) u69 69)⟩,⟨Z958,(R (R Z5155 u84 84) u124 124),Z958,Z958⟩,⟨Z1928,(R Z5719 u107 107),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1203,(R (R Z5270 u48 48) u112 112),Z1203,Z1203⟩,⟨(R u98 Z2164 98),(R Z5833 u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3413,(R Z7246 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z592,Z4926,Z592,Z592⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z5487 u127 127),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R Z2423 u48 48),Z6772,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3613,(R Z7448 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5053 u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1823,(R (R (R Z5624 u96 96) u107 107) u127 127),Z1823,Z1823⟩,⟨(R u62 Z2780 62),(R Z6922 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4379,Z7829,(R u71 Z328 71)⟩,⟨(R u85 Z1054 85),(R (R Z5182 u84 84) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1993 7),(R Z5748 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7118 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z496,(R (R Z4766 u84 84) u124 124),Z496,Z496⟩,⟨(R u121 Z1274 121),(R (R Z5292 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,(R (R Z5862 u124 124) u127 127),Z2244,Z2244⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩,⟨⟨Z632,Z4960,Z632,Z632⟩,⟨Z1578,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1578,Z1578⟩,⟨(R u121 Z2542 121),Z6801,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7484 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R Z7730 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z5102 u84 84) u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1854,(R (R Z5646 u96 96) u127 127),Z1854,Z1854⟩,⟨(R u120 Z2852 120),Z6953,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5230,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R Z2052 u48 48),(R (R (R Z5773 u48 48) u112 112) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3235 u64 64),(R Z7156 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4842 u48 48) u112 112),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5422 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6720,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3506,Z7314,Z3506,Z3506⟩⟩,⟨⟨Z665,(R (R Z4982 u96 96) u107 107),Z665,Z665⟩,⟨(R u1 Z1672 1),(R (R Z5544 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6837 u52 52),Z2613,Z2613⟩,⟨Z3715,(R Z7527 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R Z7759 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1898,(R (R Z5688 u48 48) u112 112),Z1898,Z1898⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7018,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5248,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u57 Z2097 57),(R Z5803 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,(R Z7192 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z574,(R Z4900 u127 127),Z574,Z574⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),Z6743,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,Z7400,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z5003 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1743 98),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2648,Z6865,Z2648,Z2648⟩,⟨Z3757,(R Z7578 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7616 u52 52),(R u1 Z12 1)⟩,⟨Z761,Z5030,Z761,Z761⟩,⟨Z1787,(R (R Z5607 u96 96) u127 127),Z1787,Z1787⟩,⟨Z2722,Z6895,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4227 u48 48) u112 112),(R Z7792 u52 52),(R u7 Z308 7)⟩,⟨(R Z967 u84 84),(R (R Z5161 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1951 98),Z5727,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z459 26),(R Z4738 u96 96),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u120 Z1212 120),(R Z5275 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2194,(R (R Z5839 u48 48) u112 112),Z2194,Z2194⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z596,(R (R Z4930 u48 48) u112 112),Z596,Z596⟩,⟨(R u85 Z1490 85),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6782,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3619,(R Z7452 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7701,(R u1 Z38 1)⟩,⟨Z811,(R Z5061 u84 84),Z811,Z811⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5628 u96 96),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u62 Z2792 62),Z6931,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4393 u48 48) u112 112),(R Z7835 u52 52),(R u71 Z332 71)⟩,⟨(R u85 Z1062 85),(R (R Z5189 u84 84) u127 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u71 Z2007 71),(R Z5755 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7128 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z509,(R Z4775 u107 107),Z509,Z509⟩,⟨(R u121 Z1280 121),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,Z6031,Z2251,Z2251⟩,⟨Z3469,(R Z7285 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z641,(R Z4966 u96 96),Z641,Z641⟩,⟨(R Z1600 u96 96),(R (R Z5520 u96 96) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),(R Z6808 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,Z7494,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3947 u48 48) u112 112),(R Z7737 u28 28),Z160⟩,⟨(R u26 Z869 26),(R Z5107 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u98 Z1858 98),Z5655,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u120 Z2858 120),Z6964,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4498,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u85 Z1103 85),(R Z5235 u96 96),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2057,(R Z5782 u127 127),Z2057,Z2057⟩,⟨Z3321,Z7163,Z3321,Z3321⟩⟩,⟨⟨Z547,Z4862,Z547,Z547⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2299,Z6726,Z2299,Z2299⟩,⟨Z3528,Z7346,Z3528,Z3528⟩⟩,⟨⟨(R Z678 u30 30),(R Z4986 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5553 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,⟨Z3722,Z7532,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z267,(R Z4142 u84 84),(R Z7763 u28 28),Z267⟩,⟨Z922,(R (R Z5136 u84 84) u124 124),Z922,Z922⟩,⟨Z1903,Z5694,Z1903,Z1903⟩,⟨(R u57 Z2940 57),Z7028,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4623 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5253,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2119 121),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z7205 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z580,(R Z4910 u84 84),Z580,Z580⟩,⟨Z1390,(R (R Z5457 u48 48) u112 112),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z6747,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,Z7406,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R Z5011 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1750 98),(R Z5580 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2655,(R Z6872 u52 52),Z2655,Z2655⟩,⟨Z3780,(R Z7586 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R Z7625 u52 52),(R u1 Z16 1)⟩,⟨Z775,(R (R Z5038 u48 48) u112 112),Z775,Z775⟩,⟨Z1794,(R Z5611 u96 96),Z1794,Z1794⟩,⟨(R Z2743 u21 21),(R Z6899 u52 52),(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4318 u96 96),Z7819,(R u7 Z315 7)⟩,⟨Z973,(R (R Z5170 u84 84) u124 124),Z973,Z973⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5734 u48 48) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z7081,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4746,Z473,Z473⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5283 u107 107) u124 124),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2204,(R (R (R Z5845 u48 48) u112 112) u124 124),Z2204,Z2204⟩,⟨Z3428,(R Z7256 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z4935 u124 124),Z609,Z609⟩,⟨Z1557,(R Z5502 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7470,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7714,Z88⟩,⟨(R u1 Z827 1),(R Z5069 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1846 98),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2838,(R Z6936 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),(R Z4414 u124 124),(R Z7844 u52 52),(R u7 Z336 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5211,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u71 Z2016 71),(R (R Z5761 u48 48) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z517,(R (R Z4806 u48 48) u112 112),Z517,Z517⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5305 u124 124),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z6555 u28 28),Z2262,Z2262⟩,⟨Z3475,(R Z7292 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R Z649 u69 69),Z4971,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5530 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u58 58),Z6813,(R (R (R Z2581 u34 34) u52 52) u58 58),(R (R (R Z2581 u34 34) u52 52) u58 58)⟩,⟨Z3691,(R Z7512 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R Z4015 u107 107),(R Z7749 u28 28),Z164⟩,⟨(R u26 Z878 26),(R (R Z5114 u84 84) u127 127),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1863,Z5664,Z1863,Z1863⟩,⟨(R u120 Z2910 120),Z6989,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4527 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5239 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2069,(R Z5790 u107 107),Z2069,Z2069⟩,⟨Z3328,(R Z7168 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z553,(R (R (R Z4869 u48 48) u107 107) u112 112),Z553,Z553⟩,⟨Z1374,(R Z5432 u96 96),Z1374,Z1374⟩,⟨Z2318,Z6730,Z2318,Z2318⟩,⟨Z3545,(R Z7359 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z689,Z4991,Z689,Z689⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),(R Z6847 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3735,(R Z7550 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z271,(R Z4159 u84 84),(R Z7767 u28 28),Z271⟩,⟨Z932,(R Z5142 u84 84),Z932,Z932⟩,⟨Z1911,(R (R Z5710 u48 48) u112 112),Z1911,Z1911⟩,⟨(R u57 Z2944 57),Z7033,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4651 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5259 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R (R Z5821 u48 48) u112 112) u124 124),Z2136,Z2136⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z584,(R (R (R Z4914 u48 48) u84 84) u112 112),Z584,Z584⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5467,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2365 62),Z6753,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,Z7416,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),Z5015,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z5587 u96 96),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2660,(R Z6879 u52 52),Z2660,Z2660⟩,⟨Z3801,(R Z7592 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7630 u52 52),(R u65 Z26 65)⟩,⟨Z785,(R Z5045 u124 124),Z785,Z785⟩,⟨(R Z1815 u107 107),(R (R Z5616 u96 96) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u85 Z2761 85),Z6913,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4366 u127 127),Z7823,(R u71 Z320 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5174 u48 48) u84 84) u112 112),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5741 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4759 u84 84) u107 107),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u57 Z1248 57),Z5287,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z2210,Z2210⟩,⟨Z3441,Z7273,Z3441,Z3441⟩⟩,⟨⟨Z626,Z4955,Z626,Z626⟩,⟨Z1564,(R Z5510 u96 96),Z1564,Z1564⟩,⟨(R u57 Z2525 57),Z6792,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3653,(R Z7477 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R Z7725 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z5089 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R Z5638 u96 96),Z1850,Z1850⟩,⟨(R Z2848 u56 56),Z6942,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4431 u96 96),Z7850,(R u7 Z340 7)⟩,⟨Z1076,Z5223,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z5768 u48 48) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z7152,Z3231,Z3231⟩⟩,⟨⟨Z522,(R (R (R Z4831 u48 48) u96 96) u112 112),Z522,Z522⟩,⟨Z1353,(R (R Z5312 u124 124) u127 127),Z1353,Z1353⟩,⟨(R (R Z2290 u107 107) u112 112),Z6714,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3498,Z7301,Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4978 u127 127),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5540 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),(R Z6829 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3708,(R Z7520 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4067,(R Z7754 u28 28),(R Z189 u66 66)⟩,⟨Z897,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z897,Z897⟩,⟨Z1879,(R Z5671 u127 127),Z1879,Z1879⟩,⟨(R u120 Z2914 120),(R Z6997 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z387,(R (R Z4562 u48 48) u112 112),Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5243 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R (R Z5798 u48 48) u107 107) u112 112),Z2083,Z2083⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨Z561,(R (R Z4884 u48 48) u112 112),Z561,Z561⟩,⟨Z1378,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1378,Z1378⟩,⟨Z2332,Z6737,Z2332,Z2332⟩,⟨Z3563,Z7378,Z3563,Z3563⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4997,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5565 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6853,Z2644,Z2644⟩,⟨Z3750,Z7561,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z293,Z4199,Z7778,Z293⟩,⟨Z941,(R (R Z5148 u84 84) u107 107),Z941,Z941⟩,⟨(R Z1921 u69 69),(R Z5715 u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7046,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4659 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5264,Z1184,Z1184⟩,⟨(R Z2159 u58 58),(R Z5826 u124 124),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3386,(R Z7225 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z588,(R (R Z4920 u84 84) u127 127),Z588,Z588⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5474 u48 48) u107 107) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2413,Z6760,Z2413,Z2413⟩,⟨Z3606,Z7439,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),(R Z5020 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨Z2664,Z6885,Z2664,Z2664⟩,⟨Z3808,(R Z7596 u28 28),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7612,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5027 u107 107) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z5603 u96 96),Z1773,Z1773⟩,⟨(R u120 Z2704 120),(R Z6891 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4219 u107 107),Z7788,(R u7 Z304 7)⟩,⟨Z961,(R (R Z5156 u84 84) u127 127),Z961,Z961⟩,⟨Z1933,(R Z5721 u107 107),Z1933,Z1933⟩,⟨(R u121 Z2962 121),Z7064,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1205 u56 56),Z5271,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u98 Z2171 98),(R Z5834 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3415,(R Z7248 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z593,Z4927,Z593,Z593⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5488 u48 48) u112 112),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2425 u48 48),Z6773,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3614,(R Z7449 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3866,(R (R Z7695 u28 28) u52 52),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5056 u124 124) u127 127),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1825,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6925,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4383,(R Z7830 u52 52),(R u71 Z329 71)⟩,⟨(R u85 Z1056 85),(R (R Z5185 u84 84) u124 124),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1995 7),(R Z5749 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7121,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4767 u84 84) u127 127),Z499,Z499⟩,⟨(R u121 Z1276 121),(R (R Z5293 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R (R Z5868 u124 124) u127 127),Z2245,Z2245⟩,⟨Z3449,(R Z7281 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z635,Z4961,Z635,Z635⟩,⟨Z1579,(R Z5516 u96 96),Z1579,Z1579⟩,⟨(R u121 Z2544 121),Z6802,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3668,Z7485,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),(R Z7734 u28 28),Z141⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5104 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u98 Z1855 98),(R (R Z5648 u96 96) u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u120 Z2854 120),Z6954,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4482,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5231,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z2053 u56 56),Z5775,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3317,Z7157,Z3317,Z3317⟩⟩,⟨⟨(R Z544 u107 107),(R Z4850 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z6721 u28 28),Z2295,Z2295⟩,⟨Z3508,Z7316,Z3508,Z3508⟩⟩,⟨⟨Z667,(R Z4983 u96 96),Z667,Z667⟩,⟨(R u1 Z1674 1),Z5547,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,(R Z6839 u28 28),Z2625,Z2625⟩,⟨Z3716,(R Z7528 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4123 u84 84),(R Z7760 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z5127 u84 84),Z917,Z917⟩,⟨Z1899,(R (R Z5689 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7020 u52 52),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4614 u107 107) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5249 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R (R Z5806 u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩,⟨⟨Z577,(R Z4904 u84 84),Z577,Z577⟩,⟨Z1386,(R Z5453 u127 127),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),Z6744,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,(R Z7401 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5005 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1744 98),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2649,Z6866,Z2649,Z2649⟩,⟨Z3763,Z7581,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7618,(R u1 Z13 1)⟩,⟨Z764,Z5032,Z764,Z764⟩,⟨Z1788,(R (R Z5608 u96 96) u107 107),Z1788,Z1788⟩,⟨Z2731,Z6896,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R Z7794 u52 52),(R u7 Z309 7)⟩,⟨(R Z968 u84 84),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1954,Z5728,Z1954,Z1954⟩,⟨(R u57 Z3019 57),Z7075,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z462,Z4739,Z462,Z462⟩,⟨(R u120 Z1224 120),(R Z5276 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,(R (R (R Z5841 u48 48) u112 112) u124 124),Z2196,Z2196⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z597,Z4931,Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5493 u48 48) u112 112) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6783 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3620,Z7454,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7703 u52 52),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z5630 u96 96) u124 124),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2825,Z6932,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4395 u48 48) u112 112),Z7837,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1064 85),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u71 Z2010 71),(R Z5757 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z512,(R (R Z4777 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1282 u90 90),Z5299,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,(R Z6063 u28 28),Z2252,Z2252⟩,⟨Z3470,(R Z7288 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z644,Z4968,Z644,Z644⟩,⟨(R (R Z1601 u96 96) u127 127),Z5521,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6809,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,Z7496,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z161,Z3974,(R Z7738 u28 28),Z161⟩,⟨(R u26 Z873 26),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u98 Z1859 98),(R (R Z5656 u48 48) u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2863,Z6966,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u85 Z1105 85),(R Z5236 u96 96),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u120 Z2059 120),(R Z5785 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3322,(R Z7165 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z548,Z4863,Z548,Z548⟩,⟨Z1370,Z5427,Z1370,Z1370⟩,⟨Z2306,Z6727,Z2306,Z2306⟩,⟨Z3530,Z7347,Z3530,Z3530⟩⟩,⟨⟨Z679,(R Z4987 u96 96),Z679,Z679⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5557 u107 107) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2633,(R Z6844 u28 28),Z2633,Z2633⟩,⟨Z3725,Z7535,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z268,(R Z4147 u84 84),(R (R Z7764 u28 28) u52 52),Z268⟩,⟨Z924,(R Z5138 u84 84),Z924,Z924⟩,⟨Z1905,(R Z5696 u124 124),Z1905,Z1905⟩,⟨(R u57 Z2941 57),(R Z7029 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5254,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2126 121),(R (R Z5817 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨Z581,(R Z4911 u84 84),Z581,Z581⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z6749,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,Z7407,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z5012 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1752 98),(R Z5582 u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2656,Z6875,Z2656,Z2656⟩,⟨Z3783,(R Z7588 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7627,(R u1 Z17 1)⟩,⟨Z779,(R (R (R Z5040 u48 48) u112 112) u124 124),Z779,Z779⟩,⟨Z1797,(R Z5612 u96 96),Z1797,Z1797⟩,⟨(R Z2744 u21 21),Z6900,(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨(R u7 Z316 7),Z4322,Z7820,(R u7 Z316 7)⟩,⟨Z976,(R (R Z5171 u84 84) u127 127),Z976,Z976⟩,⟨Z1977,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z7085 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z479,(R Z4749 u124 124),Z479,Z479⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5284 u107 107) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2207,(R (R (R Z5846 u48 48) u112 112) u127 127),Z2207,Z2207⟩,⟨Z3430,Z7261,Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4936 u127 127),Z620,Z620⟩,⟨Z1558,(R Z5505 u127 127),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z6788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7471,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R Z7716 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5071 u84 84) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1847 98),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2839,Z6939,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),(R Z4419 u127 127),Z7845,(R u7 Z337 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5215 u48 48) u112 112),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2018 71),Z5762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R (R Z7135 u28 28) u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z518,(R (R Z4819 u48 48) u112 112),Z518,Z518⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5306 u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2264 u48 48),Z6639,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3488,Z7293,Z3488,Z3488⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4972 u48 48) u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1605 u127 127),(R Z5531 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6814,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3692,Z7515,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4022 u48 48) u112 112),(R Z7750 u28 28),Z166⟩,⟨(R u26 Z879 26),(R (R Z5116 u84 84) u96 96),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1864,(R (R Z5665 u48 48) u112 112),Z1864,Z1864⟩,⟨(R u120 Z2911 120),(R Z6990 u52 52),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4531,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1129,Z1129⟩,⟨(R u120 Z2072 120),(R (R Z5795 u107 107) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3333,(R Z7170 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4870 u107 107),Z555,Z555⟩,⟨Z1375,(R Z5433 u96 96),Z1375,Z1375⟩,⟨Z2319,Z6731,Z2319,Z2319⟩,⟨Z3546,(R (R Z7360 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨(R Z700 u110 110),(R Z4993 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),Z5561,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z6849,Z2640,Z2640⟩,⟨Z3737,Z7553,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z287,(R (R (R Z4162 u48 48) u84 84) u112 112),(R (R Z7768 u28 28) u52 52),Z287⟩,⟨Z935,(R Z5144 u84 84),Z935,Z935⟩,⟨Z1914,Z5711,Z1914,Z1914⟩,⟨(R u57 Z2945 57),(R Z7034 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4654 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5260,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2140,Z2140⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨Z585,(R Z4915 u84 84),Z585,Z585⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5468,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2367 62),(R Z6754 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3594,Z7418,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z733 71),Z5016,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5588 u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2661,Z6880,Z2661,Z2661⟩,⟨Z3803,(R Z7593 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7688 u28 28),(R u65 Z27 65)⟩,⟨Z795,(R Z5046 u127 127),Z795,Z795⟩,⟨(R Z1816 u107 107),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u85 Z2764 85),(R Z6915 u52 52),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4370 u96 96),(R Z7825 u52 52),(R u71 Z321 71)⟩,⟨(R u85 Z1050 85),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u7 Z1987 7),Z5743,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7100,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z4761 u48 48) u84 84) u112 112),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u57 Z1251 57),Z5288,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,(R Z5855 u124 124),Z2212,Z2212⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩,⟨⟨Z628,Z4956,Z628,Z628⟩,⟨Z1566,(R Z5511 u96 96),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z7479,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,Z7727,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1851,(R Z5639 u96 96),Z1851,Z1851⟩,⟨(R Z2849 u56 56),(R Z6944 u52 52),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4442 u48 48) u96 96) u112 112),(R Z7851 u52 52),(R u7 Z341 7)⟩,⟨Z1088,Z5225,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5769 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3232 u64 64),Z7153,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z525,(R Z4832 u96 96),Z525,Z525⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6715,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3501,Z7303,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4979 u96 96),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5541 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u98 Z2596 98),Z6832,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3710,(R Z7522 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4083,(R Z7755 u28 28),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5121 u84 84) u96 96),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1893,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1893,Z1893⟩,⟨(R u128 (R u120 Z2921 120) 128),(R (R Z6999 u28 28) u52 52),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4567,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z5245 u96 96) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7182,Z3351,Z3351⟩⟩,⟨⟨Z564,(R (R Z4885 u48 48) u112 112),Z564,Z564⟩,⟨Z1379,(R Z5438 u96 96),Z1379,Z1379⟩,⟨Z2334,(R Z6738 u28 28),Z2334,Z2334⟩,⟨Z3564,(R Z7381 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4998,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1739 98),(R (R Z5566 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2645,(R Z6854 u52 52),Z2645,Z2645⟩,⟨Z3752,(R Z7562 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4206,Z7779,(R (R Z294 u66 66) u69 69)⟩,⟨Z942,(R (R (R Z5150 u48 48) u84 84) u112 112),Z942,Z942⟩,⟨(R Z1922 u69 69),(R Z5716 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R (R Z4665 u48 48) u112 112) u124 124),Z436,Z436⟩,⟨Z1187,(R Z5266 u124 124),Z1187,Z1187⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z5827 u127 127),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩,⟨⟨Z589,Z4923,Z589,Z589⟩,⟨Z1447,(R (R Z5480 u107 107) u127 127),Z1447,Z1447⟩,⟨Z2415,(R Z6762 u52 52),Z2415,Z2415⟩,⟨Z3609,(R Z7442 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R Z5021 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,(R (R Z5599 u96 96) u107 107),Z1767,Z1767⟩,⟨Z2665,Z6886,Z2665,Z2665⟩,⟨Z3809,Z7598,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40175 ok40175)
