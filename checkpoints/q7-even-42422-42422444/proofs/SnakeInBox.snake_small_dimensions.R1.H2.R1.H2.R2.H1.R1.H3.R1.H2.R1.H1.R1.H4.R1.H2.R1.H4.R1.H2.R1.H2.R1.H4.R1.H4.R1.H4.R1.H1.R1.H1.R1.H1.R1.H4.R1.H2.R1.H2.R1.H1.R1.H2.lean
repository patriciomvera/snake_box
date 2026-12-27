import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s19161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495432244) (lf 57349) (lf 57349)) (node (lf 91882494582086001678942224) (lf 1071957877524906022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 140202699612319) (lf 3440987)) (node (node (lf 1302667) (lf 918834384642506806) (lf 1302667) (lf 1302667)) (lf 105015911309487) (lf 6913040425) (lf 1035911484024455192)) (node (node (lf 12416393367) (lf 1053965465221333056) (lf 12416393367) (lf 12416393367)) (lf 99740291179273090748661770) (lf 2023651) (lf 119852807651368)) (node (node (lf 12013887651) (lf 9372062999808240975958) (lf 12013887651) (lf 12013887651)) (lf 8043744303020015894674) (lf 3326221) (lf 819749695013699628))) (node (node (node (lf 1597603) (lf 1053954470104891444) (lf 1597603) (lf 1597603)) (node (lf 3557187621) (lf 999910180299456586) (lf 3557187621) (lf 3557187621)) (lf 1843409) (lf 3457387)) (node (node (lf 1450129) (lf 918836583665762362) (lf 1450129) (lf 1450129)) (lf 13356277955) (lf 8120770601) (lf 774704901304713244)) (node (node (lf 18143888187405) (lf 1117004865827602504) (lf 18143888187405) (lf 18143888187405)) (lf 1495239061920104460) (lf 7986667575) (lf 123151745286184)) (node (node (lf 126455515504802) (lf 9372026979807314968678) (lf 126455515504802) (lf 126455515504802)) (lf 12618104422856248672326) (lf 3195163) (lf 1116987273641459756))) (node (node (node (lf 188423) (lf 1144031961552699444) (lf 188423) (lf 188423)) (lf 9076653869361651925142) (lf 15772442819) (lf 3449251)) (node (node (lf 46732801155093) (lf 119852807815232) (lf 46732801155093) (lf 46732801155093)) (lf 55531042021381) (lf 69826572574827) (lf 819740898383806492)) (node (node (lf 6375596055) (lf 1035953265466703944) (lf 6375596055) (lf 6375596055)) (lf 5302214727) (lf 2039993) (lf 1026932871938015272)) (node (node (lf 26941055082509) (lf 999900282278887444) (lf 26941055082509) (lf 26941055082509)) (lf 15101255833) (lf 3522881) (lf 9150620983040286703660))) (node (node (node (lf 81000834017446539126980612) (lf 1080989262411497524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 532539) (lf 131407143526599) (lf 128652189450292)) (node (node (lf 47832447000599) (lf 1080980466318344256) (lf 47832447000599) (lf 47832447000599)) (lf 1630279) (lf 1144046262788374702) (lf 1144000075715379228)) (node (node (lf 88521357631641) (lf 9150666036628746534988) (lf 88521357631641) (lf 88521357631641)) (lf 123159329734800) (lf 2089201) (lf 819749693805723692)) (node (node (lf 7449600047) (lf 855785095008075808) (lf 7449600047) (lf 7449600047)) (lf 14899962066) (lf 3490125) (lf 981886979388424244)))) (node (node (node (node (lf 548875) (lf 117653516124212) (lf 548875) (lf 548875)) (node (lf 131953275027600) (lf 936849889374634032) (lf 131953275027600) (lf 131953275027600)) (lf 1144037465621446814) (lf 3342687)) (node (node (lf 1187857) (lf 1026920777310011446) (lf 1187857) (lf 1187857)) (lf 1144019321196298414) (lf 8121016393) (lf 83567716073496)) (node (node (lf 1253525) (lf 1080989262411497536) (lf 1253525) (lf 1253525)) (lf 129207314768067) (lf 1859763) (lf 128649974415400)) (node (node (lf 55528894308389) (lf 9372063002007264231514) (lf 55528894308389) (lf 55528894308389)) (lf 186922681647124) (lf 3260687) (lf 8633895976193365557292))) (node (node (node (lf 4630618117) (lf 1008922871206674484) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 8191291225207982391364) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 3342703)) (node (node (lf 14027202705) (lf 1008908577555349562) (lf 14027202705) (lf 14027202705)) (lf 13624729795) (lf 1630363545429098538) (lf 85766202359836)) (node (node (lf 10738704532) (lf 981902372551442504) (lf 10738704532) (lf 10738704532)) (lf 114912724082829) (lf 16712130743) (lf 136347495432232)) (node (node (lf 129204361732267) (lf 9372063014101892137072) (lf 129204361732267) (lf 129204361732267)) (lf 14967038151) (lf 3178785) (lf 1035922479140896812))) (node (node (node (lf 1179780) (lf 1053962166686400564) (lf 1179780) (lf 1179780)) (lf 136901614297241) (lf 55531981545509) (lf 3219847)) (node (node (lf 86321931657363) (lf 128649974579264) (lf 86321931657363) (lf 86321931657363)) (lf 125907840311491) (lf 69826438324327) (lf 954848888547180572)) (node (node (lf 12819095703) (lf 1053968763756265544) (lf 12819095703) (lf 12819095703)) (lf 1712209) (lf 1720444884563640382) (lf 1117009263874179112)) (node (node (lf 95119232770189) (lf 828753600967917590) (lf 95119232770189) (lf 95119232770189)) (lf 136354475983060) (lf 3342661) (lf 918834384642424884))) (node (node (node (lf 112711552868493) (lf 1080990361923141684) (lf 112711552868493) (lf 112711552868493)) (lf 532533) (lf 135805726941351) (lf 117653516124167)) (node (node (lf 100615582834835) (lf 1026938369496236096) (lf 100615582834835) (lf 100615582834835)) (lf 127008023044291) (lf 62129856716849) (lf 94562295316520)) (node (node (lf 123705863938193) (lf 9150611997831264501844) (lf 123705863938193) (lf 123705863938193)) (lf 5839167571) (lf 1974497) (lf 918828887084269612)) (node (node (lf 16040468655) (lf 999900283084193824) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3260753) (lf 1080966172666970164)))) (node (node (node (node (lf 1204357) (lf 126450682888244) (lf 1204357) (lf 1204357)) (node (lf 3691405347) (lf 8781650074967428808752) (lf 3691405347) (lf 3691405347)) (lf 193520556818512) (lf 3490145)) (node (node (lf 3288604689) (lf 1116992771199598646) (lf 3288604689) (lf 3288604689)) (lf 9371806279240076607646) (lf 7584129097) (lf 1080947480969412632)) (node (node (lf 1515673) (lf 1117019159478976576) (lf 1515673) (lf 1515673)) (lf 8634058123378647646346) (lf 8523817079) (lf 100059853537320)) (node (node (lf 94569074278532) (lf 8855473108646722584676) (lf 94569074278532) (lf 94569074278532)) (lf 14295916693) (lf 3227925) (lf 918828887084367916))) (node (node (node (lf 1351813) (lf 1117009263874179124) (lf 1351813) (lf 1351813)) (node (lf 105015777091751) (lf 8781650092559614853200) (lf 105015777091751) (lf 105015777091751)) (lf 7181459491) (lf 3359091)) (node (node (lf 1812127763) (lf 1080966172667019322) (lf 1812127763) (lf 1812127763)) (lf 15235375299) (lf 131407411962059) (lf 981870486713958428)) (node (node (lf 1302559) (lf 1144031961552699464) (lf 1302559) (lf 1302559)) (lf 936861435992506508) (lf 16577781975) (lf 119852807815208)) (node (node (lf 129204361715875) (lf 891813890684928012) (lf 129204361715875) (lf 129204361715875)) (lf 14430036119) (lf 3326241) (lf 9150503889449974857772))) (node (node (node (lf 221195) (lf 1026943867054456884) (lf 221195) (lf 221195)) (lf 136351858475160) (lf 15369781444) (lf 3408255)) (node (node (lf 117108525703317) (lf 1008918473160097856) (lf 117108525703317) (lf 117108525703317)) (lf 125907840311429) (lf 140203907735783) (lf 1026906483658850332)) (node (node (lf 1318945) (lf 1080992560946430024) (lf 1318945) (lf 1318945)) (lf 62128917192777) (lf 17114783967) (lf 1080989262411497512)) (node (node (lf 95119165653132) (lf 747685501624123418) (lf 95119165653132) (lf 95119165653132)) (lf 136354475966616) (lf 3260743) (lf 1053942375476805684))) (node (node (node (lf 112711552966797) (lf 1117021358502264884) (lf 112711552966797) (lf 112711552966797)) (lf 434205) (lf 1108016365720846502) (lf 83566373699608)) (node (node (lf 118209782210711) (lf 1008926169741606976) (lf 118209782210711) (lf 118209782210711)) (lf 126458200121538) (lf 16175194289) (lf 1080958476085461032)) (node (node (lf 1008894837687255184) (lf 9372062998708729348180) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14698586323) (lf 3350935) (lf 1008900880973856812)) (node (node (lf 12819226791) (lf 828755801064947750) (lf 12819226791) (lf 12819226791)) (lf 53332690034719) (lf 3424597) (lf 116553870213172)))) (node (node (node (node (lf 1335435) (lf 139646433034292) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 999906881764573252) (lf 12282388627) (lf 12282388627)) (lf 15101321425) (lf 3457381)) (node (node (lf 10805715085) (lf 9371972910223507357750) (lf 10805715085) (lf 10805715085)) (lf 1441187619047604256) (lf 6778593321) (lf 85766202261532)) (node (node (lf 18143888236565) (lf 1117024657037197376) (lf 18143888236565) (lf 18143888236565)) (lf 44535388921869) (lf 8523800679) (lf 4832362536)) (node (node (lf 100617059360931) (lf 9372026978707803340900) (lf 100617059360931) (lf 100617059360931)) (lf 1761367) (lf 3227927) (lf 1008900880973955116))) (node (node (node (lf 13221601413) (lf 1035945568885194804) (lf 13221601413) (lf 13221601413)) (lf 105015642742935) (lf 15369789603) (lf 3252619)) (node (node (lf 12013723795) (lf 1053944574500208698) (lf 12013723795) (lf 12013723795)) (lf 46734412161093) (lf 130857655943338) (lf 1053928081825628188)) (node (node (lf 6375612447) (lf 1026943867054456904) (lf 6375612447) (lf 6375612447)) (lf 5436465227) (lf 2039929) (lf 131948912115752)) (node (node (lf 8633859947400709554314) (lf 828750302298767380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798001593970114710) (lf 3424565) (lf 8855419034664868462636))) (node (node (node (lf 1663115) (lf 1117015860944044084) (lf 1663115) (lf 1663115)) (lf 104466155454634) (lf 1892455) (lf 94561490010119)) (node (node (lf 7822122132367603810436) (lf 1008922871206674496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1026932878448541828) (lf 140203773485231) (lf 1116978477548437532)) (node (node (lf 53330676293657) (lf 1144050653250650184) (lf 53330676293657) (lf 53330676293657)) (lf 101553901350691461298454544) (lf 140204310257855) (lf 1117019159478976552)) (node (node (lf 4228259887) (lf 828752502127362080) (lf 4228259887) (lf 4228259887)) (lf 1558297154224275530) (lf 3342667) (lf 102258876825652))) (node (node (node (lf 81605370723245044590002182) (lf 1144050653250650164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 69823350956091) (lf 9076870067985174806694) (lf 774702703086764056)) (node (node (lf 1253401) (lf 1117012562409111616) (lf 1253401) (lf 1253401)) (lf 5436416069) (lf 974947) (lf 4295393320)) (node (node (lf 15235063971) (lf 9150593984532266614870) (lf 15235063971) (lf 15235063971)) (lf 14430134467) (lf 3178765) (lf 1080958476085526572)) (node (node (lf 35737416622125) (lf 891813892429758502) (lf 35737416622125) (lf 35737416622125)) (lf 105785658228184424395685918) (lf 3424599) (lf 125351036977204))))) (node (node (node (node (node (lf 155653) (lf 139646432968756) (lf 155653) (lf 155653)) (node (lf 132503030849709) (lf 7674737338654227218470) (lf 132503030849709) (lf 132503030849709)) (lf 1144037465621479638) (lf 3473755)) (node (node (lf 1433739) (lf 954863182198341686) (lf 1433739) (lf 1433739)) (lf 105015911309471) (lf 8121098343) (lf 1053925882802372632)) (node (node (lf 10805780629) (lf 1080987063388209216) (lf 10805780629) (lf 10805780629)) (lf 120410282221763) (lf 2023635) (lf 123151745187880)) (node (node (lf 15235113123) (lf 8412724223781565628506) (lf 15235113123) (lf 15235113123)) (lf 1744981) (lf 3162383) (lf 7822239236948668891180))) (node (node (node (lf 873787397950750852) (lf 1080976068271767604) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3557187605) (lf 999913478834339920) (lf 3557187605) (lf 3557187605)) (lf 15101206689) (lf 3506539)) (node (node (lf 1712273) (lf 954865381221597242) (lf 1712273) (lf 1712273)) (lf 13624713411) (lf 1925227) (lf 774704902110019612)) (node (node (lf 2214830101) (lf 1035944469373550664) (lf 2214830101) (lf 2214830101)) (lf 1495237412451287052) (lf 17114800375) (lf 125351036977192)) (node (node (lf 1035927981531652258) (lf 9372063008604333998182) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12618104422856248672278) (lf 3244315) (lf 1144008871808335916))) (node (node (node (lf 581639) (lf 1008926169741606964) (lf 581639) (lf 581639)) (lf 9076626847213796245654) (lf 15772442787) (lf 3506553)) (node (node (lf 46732801187861) (lf 123151745351744) (lf 46732801187861) (lf 46732801187861)) (lf 97926090784102505085681668) (lf 62129856929839) (lf 837755296893321244)) (node (node (lf 10805829783) (lf 1080989262411497544) (lf 10805829783) (lf 10805829783)) (lf 6375989323) (lf 2089087) (lf 1117004865827602472)) (node (node (lf 3288702989) (lf 8191264177221939052564) (lf 3288702989) (lf 3288702989)) (lf 16711868569) (lf 3547567) (lf 9150638997438796218412))) (node (node (node (lf 81000834017453136398098442) (lf 1117018059967332404) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 483381) (lf 131407143526567) (lf 136348770959412)) (node (node (lf 84022336846697872777953286) (lf 1117009263874179136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 56630687899719) (lf 1144046262788341934) (lf 9150593952646429409308)) (node (node (lf 123705863954589) (lf 9372062994310682837068) (lf 123705863954589) (lf 123705863954589)) (lf 1080987069898653840) (lf 2089185) (lf 837764092583641132)) (node (node (lf 11879702699) (lf 882806692772347936) (lf 11879702699) (lf 11879702699)) (lf 14899962058) (lf 3178833) (lf 1008908577555300404)))) (node (node (node (node (lf 548883) (lf 119852807815220) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 999900284157935664) (lf 1466419) (lf 1466419)) (lf 1144036915530088606) (lf 3375457)) (node (node (lf 2214731789) (lf 1035927976698970166) (lf 2214731789) (lf 2214731789)) (lf 1144019321196298398) (lf 8121016361) (lf 1026904284635594776)) (node (node (lf 12416393365) (lf 1117018059967332416) (lf 12416393365) (lf 12416393365)) (lf 981896882577490058) (lf 1728691) (lf 131948911951912)) (node (node (lf 55528894341157) (lf 9371972933313251541088) (lf 55528894341157) (lf 55528894341157)) (lf 1531270608053633044) (lf 3326223) (lf 8855256905078282829868))) (node (node (node (lf 4630683653) (lf 1026937269984591924) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 8191291226307494019142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6913040483) (lf 3375473)) (node (node (lf 1204243) (lf 1026922976333267002) (lf 1204243) (lf 1204243)) (lf 14161600707) (lf 1630363545428901930) (lf 85766739230748)) (node (node (lf 10738704524) (lf 1008923970718318664) (lf 10738704524) (lf 10738704524)) (lf 112713566560397) (lf 17114783975) (lf 139646432968744)) (node (node (lf 102815948431523) (lf 828750301761896460) (lf 102815948431523) (lf 102815948431523)) (lf 16577716439) (lf 3211553) (lf 1116987273641525292))) (node (node (node (lf 1245316) (lf 1080983764853276724) (lf 1245316) (lf 1245316)) (lf 12416630936) (lf 6778560549) (lf 3416479)) (node (node (lf 117108257235091) (lf 131948912115776) (lf 117108257235091) (lf 117108257235091)) (lf 125908377182403) (lf 110620845065368920025317422) (lf 963856087936139292)) (node (node (lf 14966579351) (lf 1080990361923141704) (lf 14966579351) (lf 14966579351)) (lf 53331750395977) (lf 1720444884563509310) (lf 1117010363385823272)) (node (node (lf 97318390243469) (lf 891813891356016662) (lf 97318390243469) (lf 97318390243469)) (lf 123159665344664) (lf 3162439) (lf 963870381587218484))) (node (node (node (lf 95118293049477) (lf 1117019159478976564) (lf 95118293049477) (lf 95118293049477)) (lf 532525) (lf 131407143297191) (lf 1117004867103031372)) (node (node (lf 100615985504407) (lf 1035945568885194816) (lf 100615985504407) (lf 100615985504407)) (lf 14362927298) (lf 7583965233) (lf 94562832187432)) (node (node (lf 1008894837821505688) (lf 9371972926716181774420) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6107603027) (lf 139654621692128) (lf 954857684640104492)) (node (node (lf 11745452199) (lf 1071957877122252832) (lf 11745452199) (lf 11745452199)) (lf 53332690034775) (lf 3342673) (lf 1116994970222805044)))) (node (node (node (node (lf 1335429) (lf 128649974579252) (lf 1335429) (lf 1335429)) (node (lf 3691405331) (lf 999903583229689918) (lf 3691405331) (lf 3691405331)) (lf 193520556818464) (lf 3514795)) (node (node (lf 5436088337) (lf 1026920777310076982) (lf 5436088337) (lf 5436088337)) (lf 4362592305) (lf 7584129065) (lf 7896125281440327368728)) (node (node (lf 85231410240267290920763402) (lf 1144040757645852736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1053962173196812426) (lf 8121147495) (lf 100060390408232)) (node (node (lf 1026915284114751620) (lf 9150621013826612281444) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117112149942421) (lf 3277077) (lf 954857684640202796))) (node (node (node (lf 1613957) (lf 1144030862041055284) (lf 1613957) (lf 1613957)) (lf 105015642841255) (lf 15504023779) (lf 3391859)) (node (node (lf 10134659219) (lf 1116994970222854202) (lf 10134659219) (lf 10134659219)) (lf 8338874188302428700867) (lf 131407411765419) (lf 1008892084880834588)) (node (node (lf 2214846491) (lf 1008926169741606984) (lf 2214846491) (lf 2214846491)) (lf 114362968260748) (lf 16577781943) (lf 125351037042728)) (node (node (lf 129205167055019) (lf 909828289194442764) (lf 129205167055019) (lf 129205167055019)) (lf 122609976631495) (lf 3178801) (lf 9371900847131911159852))) (node (node (node (lf 614411) (lf 1035951066443415604) (lf 614411) (lf 614411)) (lf 16644513944) (lf 15369781412) (lf 3441023)) (node (node (lf 117108257235077) (lf 1026932871938015296) (lf 117108257235077) (lf 117108257235077)) (lf 125908377182341) (lf 132507192058031) (lf 1035913683047809052)) (node (node (lf 35736342732825) (lf 1144042956669141064) (lf 35736342732825) (lf 35736342732825)) (lf 101553310987325458780586000) (lf 17114718431) (lf 1117018059967332392)) (node (node (lf 96768634421388) (lf 101166210138138) (lf 96768634421388) (lf 96768634421388)) (lf 1794139) (lf 3162443) (lf 1080963973643681844))) (node (node (node (lf 6346382602072256233604) (lf 1144042956669141044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 368669) (lf 1071983720075411622) (lf 83567179005976)) (node (node (lf 963857191877664914) (lf 1026940568519524416) (lf 963857191877664914) (lf 963857191877664914)) (lf 44535120453701) (lf 132507191877809) (lf 1116987273641295912)) (node (node (lf 11208532131) (lf 8412697199984778100822) (lf 11208532131) (lf 11208532131)) (lf 14295916739) (lf 3514795) (lf 1026915279751774252)) (node (node (lf 16040452263) (lf 828759099599880230) (lf 16040452263) (lf 16040452263)) (lf 69825498701911) (lf 3473749) (lf 117653516058676)))) (node (node (node (node (lf 1597579) (lf 1008918473160097844) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 999907981276201030) (lf 12550824099) (lf 12550824099)) (lf 1843423) (lf 3359083)) (node (node (lf 11879456909) (lf 9371981917422762115126) (lf 11879456909) (lf 11879456909)) (lf 4765294659) (lf 8121098313) (lf 85766739132444)) (node (node (lf 18143888236557) (lf 1144046255204073536) (lf 18143888236557) (lf 18143888236557)) (lf 42336231399437) (lf 8523800663) (lf 116553870213160)) (node (node (lf 127005875298467) (lf 9372063007504822370404) (lf 127005875298467) (lf 127005875298467)) (lf 47834326425623) (lf 3277079) (lf 1026915279751872556))) (node (node (node (lf 11074183301) (lf 1053959967663112244) (lf 11074183301) (lf 11074183301)) (lf 135802505322647) (lf 15772475619) (lf 3375481)) (node (node (lf 14161207443) (lf 112155286896704) (lf 14161207443) (lf 14161207443)) (lf 55530505183301) (lf 129207784521898) (lf 1080949679992504348)) (node (node (lf 2080595991) (lf 1035951066443415624) (lf 2080595991) (lf 2080595991)) (lf 5436465223) (lf 25233924214) (lf 136347495497768)) (node (node (lf 8633913991695749628042) (lf 828753600833699860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15101255893) (lf 3424567) (lf 9150566939844758159404))) (node (node (node (lf 1155085) (lf 1144037459110920244) (lf 1155085) (lf 1155085)) (lf 12752216242) (lf 7449927751) (lf 94561490010123)) (node (node (lf 954846693886673028) (lf 1026937269984591936) (lf 954846693886673028) (lf 954846693886673028)) (lf 1026937276495052932) (lf 140203773452463) (lf 1144000075715313692)) (node (node (lf 87045020344130017658339344) (lf 9150539935839179931724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 123709085556881) (lf 140203773386943) (lf 1144040757645852712)) (node (node (lf 7449485359) (lf 828753601639006240) (lf 7449485359) (lf 7449485359)) (lf 1558295504352788506) (lf 3375437) (lf 102259413696564))) (node (node (node (lf 1187979) (lf 8043618185729653817398) (lf 1187979) (lf 1187979)) (lf 35738356211759) (lf 7584145509) (lf 837753097467363352)) (node (node (lf 18143619768341) (lf 1144034160575987776) (lf 18143619768341) (lf 18143619768341)) (lf 1663051) (lf 974931) (lf 4832264232)) (node (node (lf 11476983971) (lf 9371972927815693402198) (lf 11476983971) (lf 11476983971)) (lf 14430134419) (lf 3195149) (lf 1116987273641361452)) (node (node (lf 62126769446959) (lf 909828290939273254) (lf 62126769446959) (lf 62126769446959)) (lf 123710025195679) (lf 3490135) (lf 126450682822708))))) (node (node (node (node (node (lf 548871) (lf 112155286896692) (lf 548871) (lf 548871)) (node (lf 132503030833297) (lf 8781587019075087368230) (lf 132503030833297) (lf 132503030833297)) (lf 1008928926708973726) (lf 3490139)) (node (node (lf 1433759) (lf 963870381587300406) (lf 1433759) (lf 1433759)) (lf 140200551866551) (lf 7584145481) (lf 1080947480969248792)) (node (node (lf 10805780629) (lf 1117015860944044096) (lf 10805780629) (lf 10805780629)) (lf 129206375243971) (lf 2023603) (lf 125351036878888)) (node (node (lf 8338730055520019054755) (lf 9150593986731289870426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734814781461) (lf 3211535) (lf 8043600165833586163756))) (node (node (node (lf 1409392645) (lf 1117004865827602484) (lf 1409392645) (lf 1409392645)) (node (lf 3557072917) (lf 1071978769453793374) (lf 3557072917) (lf 3557072917)) (lf 1843361) (lf 3539307)) (node (node (lf 11879587985) (lf 963872580610555962) (lf 11879587985) (lf 11879587985)) (lf 14161584323) (lf 61030076604459) (lf 819740897712701468)) (node (node (lf 88521223348365) (lf 1080980466318344264) (lf 88521223348365) (lf 88521223348365)) (lf 1495239061920055308) (lf 16712130791) (lf 126450682822696)) (node (node (lf 1400875) (lf 9150666053121420951658) (lf 1400875) (lf 1400875)) (lf 14967038163) (lf 3277083) (lf 981879282807144492))) (node (node (node (lf 10201727108) (lf 1026940568519524404) (lf 10201727108) (lf 10201727108)) (lf 9076653869361651826838) (lf 8634112179769926238370) (lf 3539321)) (node (node (lf 83417800140907063963435012) (lf 125351037042752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97926681079912863791333380) (lf 69826572574823) (lf 9150422815860589019164)) (node (node (lf 12819112095) (lf 1117018059967332424) (lf 12819112095) (lf 12819112095)) (lf 7449731143) (lf 69826438225983) (lf 1026937269984591912)) (node (node (lf 97318390292645) (lf 747680004065935382) (lf 97318390292645) (lf 97318390292645)) (lf 15101239449) (lf 3195205) (lf 100059853537332))) (node (node (node (lf 95118293082253) (lf 1144039658134208564) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 127008828350631) (lf 9328721984)) (node (node (lf 84023517438318590189256710) (lf 1144030862041055296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 98530627489893313900199942) (lf 1144045712696983726) (lf 9371972895929856196636)) (node (node (lf 88521223381137) (lf 9150548947436481200212) (lf 88521223381137) (lf 88521223381137)) (lf 131956429430928) (lf 2040049) (lf 94562295382060)) (node (node (lf 11879702695) (lf 891813892027105312) (lf 11879702695) (lf 11879702695)) (lf 14698561738) (lf 3211601) (lf 1026922976333217844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745351732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 1071957878195994672) (lf 3691421747) (lf 3691421747)) (lf 1843297) (lf 3408225)) (node (node (lf 3288473613) (lf 1053942375476887606) (lf 3288473613) (lf 3288473613)) (lf 1144019321196232862) (lf 6912811049) (lf 1116976278525181976)) (node (node (lf 1319065) (lf 1144039658134208576) (lf 1319065) (lf 1319065)) (lf 1053954476615417994) (lf 135255098540210) (lf 136347495333928)) (node (node (lf 125905692565667) (lf 9150666047623862812768) (lf 125905692565667) (lf 125905692565667)) (lf 186922681532436) (lf 3178773) (lf 837764092986343468))) (node (node (node (lf 1155205) (lf 1035944469373550644) (lf 1155205) (lf 1155205)) (node (lf 105015777091763) (lf 8781587036667273412678) (lf 105015777091763) (lf 105015777091763)) (lf 7181475939) (lf 3408241)) (node (node (lf 1543675923) (lf 1035930175722225722) (lf 1543675923) (lf 1543675923)) (lf 15235342531) (lf 1630361895557480490) (lf 954848888547082268)) (node (node (lf 10537304204) (lf 1026938369496236104) (lf 10537304204) (lf 10537304204)) (lf 114912724033677) (lf 17114783959) (lf 112155286896680)) (node (node (lf 129204227498147) (lf 828753600296828940) (lf 129204227498147) (lf 129204227498147)) (lf 14967038103) (lf 3244321) (lf 8043699245025388494892))) (node (node (node (lf 1245328) (lf 1117012562409111604) (lf 1245328) (lf 1245328)) (lf 16644513974) (lf 1603336999258325028) (lf 3359103)) (node (node (lf 117108525670547) (lf 136347495497792) (lf 117108525670547) (lf 117108525670547)) (lf 125908377247941) (lf 132507192090855) (lf 981870486714056732)) (node (node (lf 14966841503) (lf 1117019159478976584) (lf 14966841503) (lf 14966841503)) (lf 62127843418185) (lf 1720444884026638398) (lf 1026943867054456872)) (node (node (lf 96768634470564) (lf 936849887629803542) (lf 96768634470564) (lf 96768634470564)) (lf 136353804877976) (lf 3211591) (lf 1008906378532012084))) (node (node (node (lf 112710479093893) (lf 1144040757645852724) (lf 112710479093893) (lf 112710479093893)) (lf 532509) (lf 135805189808295) (lf 702645107438092312)) (node (node (lf 118209782161559) (lf 1080981565829988416) (lf 118209782161559) (lf 118209782161559)) (lf 15436669122) (lf 1657386792661942320) (lf 1026915279751708712)) (node (node (lf 1008894837821505680) (lf 9150639019429028773972) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6107619411) (lf 3227907) (lf 963864884029063212)) (node (node (lf 12819226795) (lf 828753601907441700) (lf 12819226795) (lf 12819226795)) (lf 53332690034767) (lf 3375445) (lf 4832362548)))) (node (node (node (node (lf 1597573) (lf 131948912115764) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 909834889216999492) (lf 12550856883) (lf 12550856883)) (lf 1585320401457250336) (lf 3375461)) (node (node (lf 5436219409) (lf 9150548930943806783542) (lf 5436219409) (lf 5436219409)) (lf 4362592289) (lf 8121000009) (lf 9150593950447406153752)) (node (node (lf 85232590831888008332066826) (lf 1117021358502264896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1679437) (lf 8121147479) (lf 102258876825640)) (node (node (lf 125355399856260) (lf 9371981942711529554020) (lf 125355399856260) (lf 125355399856260)) (lf 14295802005) (lf 3162391) (lf 963864884029161516))) (node (node (node (lf 10000375941) (lf 981902372551442484) (lf 10000375941) (lf 10000375941)) (lf 105015642841239) (lf 15772459235) (lf 3424627)) (node (node (lf 12013707411) (lf 1144016568389730362) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 130857656139978) (lf 1026906483658752028)) (node (node (lf 2214846487) (lf 1035947767908483144) (lf 2214846487) (lf 2214846487)) (lf 112713499443340) (lf 16577650871) (lf 126450682888232)) (node (node (lf 129205167022243) (lf 936849886958714892) (lf 129205167022243) (lf 129205167022243)) (lf 118211661586583) (lf 3375413) (lf 8265123224305089069100))) (node (node (node (lf 1155211) (lf 1053965465221333044) (lf 1155211) (lf 1155211)) (lf 1531963) (lf 125909249589412) (lf 3473791)) (node (node (lf 117108525670533) (lf 1117004865827602496) (lf 117108525670533) (lf 117108525670533)) (lf 1026937276964839618) (lf 140203773485287) (lf 1053928081825726492)) (node (node (lf 53328528777241) (lf 1117024657037197384) (lf 53328528777241) (lf 53328528777241)) (lf 101553901283135817486237712) (lf 17114718399) (lf 1144039658134208552)) (node (node (lf 1433647) (lf 107764488110106) (lf 1433647) (lf 1433647)) (lf 52232909905995) (lf 3195211) (lf 1116992771199516724))) (node (node (node (lf 7526974222789667537028) (lf 1117024657037197364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1564735) (lf 1108012517094375590) (lf 1008889885857480728)) (node (node (lf 963870386017198226) (lf 1053962166686400576) (lf 963870386017198226) (lf 963870386017198226)) (lf 4899528773) (lf 16174948529) (lf 1144008871808172072)) (node (node (lf 11476967587) (lf 9150566962934502342742) (lf 11476967587) (lf 11476967587)) (lf 14295916691) (lf 3547567) (lf 1035922479140732972)) (node (node (lf 16040583343) (lf 855785095410728998) (lf 16040583343) (lf 16040583343)) (lf 69825364451415) (lf 3490133) (lf 119852807749684)))) (node (node (node (node (lf 1335443) (lf 1026932871938015284) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 1071965575314260038) (lf 12550824083) (lf 12550824083)) (lf 15101321377) (lf 3391851)) (node (node (lf 14026940557) (lf 9372062982216054931510) (lf 14026940557) (lf 14026940557)) (lf 5033730115) (lf 8121098281) (lf 1008892084880736284)) (node (node (lf 15944730714125) (lf 1144050653250650176) (lf 15944730714125) (lf 15944730714125)) (lf 44535388872717) (lf 8523800631) (lf 117653516058664)) (node (node (lf 127005875364007) (lf 9150639029324633423974) (lf 127005875364007) (lf 127005875364007)) (lf 52232641372183) (lf 3326231) (lf 1053936877918748716))) (node (node (node (lf 13221666949) (lf 1080981565829988404) (lf 13221666949) (lf 13221666949)) (lf 7010591510958326464662) (lf 15504007363) (lf 3408249)) (node (node (lf 945853788350218387) (lf 116553870278720) (lf 945853788350218387) (lf 945853788350218387)) (lf 55531042054213) (lf 1957999) (lf 1116978477548339228)) (node (node (lf 4228112411) (lf 1117015860944044104) (lf 4228112411) (lf 4228112411)) (lf 6376005711) (lf 2040055) (lf 139646433034280)) (node (node (lf 1417261) (lf 891813891221798932) (lf 1417261) (lf 1417261)) (lf 16711868629) (lf 3522871) (lf 9150593961442522431532))) (node (node (node (lf 80999653353768227677749252) (lf 1035953265466703924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12752216234) (lf 7449927719) (lf 128649974415367)) (node (node (lf 954848892909928580) (lf 1035944469373550656) (lf 954848892909928580) (lf 954848892909928580)) (lf 8412670172895966150788) (lf 1144046262788374758) (lf 1035913683047874588)) (node (node (lf 87046200935750735069642768) (lf 9150593979034708475980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 132505178579089) (lf 1148553160883421374) (lf 1117024657037197352)) (node (node (lf 4228243499) (lf 828759099197227040) (lf 4228243499) (lf 4228243499)) (lf 122610245066955) (lf 3391821) (lf 918836583665713204))) (node (node (node (lf 1302673) (lf 8264979114614571089974) (lf 1302673) (lf 1302673)) (lf 69823350956087) (lf 8121016421) (lf 83567179104280)) (node (node (lf 10805780631) (lf 1026943867054456896) (lf 10805780631) (lf 10805780631)) (lf 58829979623499) (lf 811091) (lf 112155286732840)) (node (node (lf 12013854883) (lf 8855473100950141190230) (lf 12013854883) (lf 12013854883)) (lf 14698569923) (lf 3244301) (lf 1144008871808237612)) (node (node (lf 62126769446957) (lf 936849888703545382) (lf 62126769446957) (lf 62126769446957)) (lf 140202699612375) (lf 3359067) (lf 128649974513716))))) (node (node (node (node (node (lf 155659) (lf 116553870278708) (lf 155659) (lf 155659)) (node (lf 97318457409680) (lf 999900283755282474) (lf 97318457409680) (lf 97318457409680)) (lf 1144037465621479582) (lf 3277151)) (node (node (lf 95668115996810) (lf 981884780365217846) (lf 95668115996810) (lf 95668115996810)) (lf 140200551866527) (lf 7584145449) (lf 1116976278525083672)) (node (node (lf 12416393365) (lf 1035953265466703936) (lf 12416393365) (lf 12416393365)) (lf 129207314784459) (lf 1859795) (lf 126450682724392)) (node (node (lf 1351717) (lf 9371972930014716657754) (lf 1351717) (lf 1351717)) (lf 186922681647172) (lf 3244303) (lf 8264961094718503436332))) (node (node (node (lf 2483134469) (lf 963886874261880884) (lf 2483134469) (lf 2483134469)) (node (lf 1387137825643986964) (lf 7674755369545411149892) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101206689) (lf 3285391)) (node (node (lf 14027071633) (lf 981886979388473402) (lf 14027071633) (lf 14027071633)) (lf 15235326147) (lf 1630363545429098570) (lf 837755296490618908)) (node (node (lf 87971467526284) (lf 1117009263874179144) (lf 87971467526284) (lf 87971467526284)) (lf 114912724082885) (lf 16712130775) (lf 131948912050216)) (node (node (lf 102816082665643) (lf 9372063010803357253738) (lf 102816082665643) (lf 102816082665643)) (lf 14430134471) (lf 3326235) (lf 1008900880974020652))) (node (node (node (lf 10201727108) (lf 1035947767908483124) (lf 10201727108) (lf 10201727108)) (lf 9076653868811560468630) (lf 1876069) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 126450682888256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 117111747289283) (lf 62129856897071) (lf 85766739329052)) (node (node (lf 14966595743) (lf 1144039658134208584) (lf 14966595743) (lf 14966595743)) (lf 7449862223) (lf 1720444884563640414) (lf 1035944469373550632)) (node (node (lf 97318390292621) (lf 6125039690877872898070) (lf 97318390292621) (lf 97318390292621)) (lf 16711852185) (lf 3227973) (lf 100060390408244))) (node (node (node (lf 112710479126669) (lf 1053968763756265524) (lf 112710479126669) (lf 112710479126669)) (lf 483357) (lf 135805726941383) (lf 117657073008704)) (node (node (lf 87421443301523) (lf 981902372551442496) (lf 87421443301523) (lf 87421443301523)) (lf 98531217785703672605851654) (lf 1974385) (lf 94561490010152)) (node (node (lf 123705863938201) (lf 8486529211176512684116) (lf 123705863938201) (lf 123705863938201)) (lf 1728595) (lf 2040033) (lf 94562832252972)) (node (node (lf 12819243183) (lf 936849888300892192) (lf 12819243183) (lf 12819243183)) (lf 122060489244874) (lf 3244369) (lf 1053944574500094004)))) (node (node (node (node (lf 1138821) (lf 125351037042740) (lf 1138821) (lf 1138821)) (node (lf 3557187619) (lf 8191291214212866113584) (lf 3557187619) (lf 3557187619)) (lf 53332689952801) (lf 3440993)) (node (node (lf 5435957261) (lf 1080963973643763766) (lf 5435957261) (lf 5435957261)) (lf 1144019320927797406) (lf 8121098341) (lf 1026904284635660312)) (node (node (lf 12416458905) (lf 1080990361923141696) (lf 12416458905) (lf 12416458905)) (lf 1053962173263995018) (lf 2023543) (lf 139646432870440)) (node (node (lf 125905692565637) (lf 9372063005305799114848) (lf 125905692565637) (lf 125905692565637)) (lf 14295916741) (lf 3195157) (lf 94562832351276))) (node (node (node (lf 1220741) (lf 1053958868151468084) (lf 1220741) (lf 1220741)) (node (lf 101717107957927) (lf 8191291228506517274698) (lf 101717107957927) (lf 101717107957927)) (lf 7181492323) (lf 3482023)) (node (node (lf 1812111379) (lf 1053944574500143162) (lf 1812111379) (lf 1812111379)) (lf 14161633475) (lf 13355938164155175485482) (lf 963856087936040988)) (node (node (lf 87971467526284) (lf 1080981565829988424) (lf 87971467526284) (lf 87971467526284)) (lf 114362968260804) (lf 17114783927) (lf 116553870278696)) (node (node (lf 129205167038635) (lf 882806691430170636) (lf 129205167038635) (lf 129205167038635)) (lf 16577650887) (lf 3277089) (lf 8265060173910305767468))) (node (node (node (lf 106507) (lf 1144034160575987764) (lf 106507) (lf 106507)) (lf 136351858475160) (lf 125909316706469) (lf 3383707)) (node (node (lf 86321931657349) (lf 139646433034304) (lf 86321931657349) (lf 86321931657349)) (lf 117111747289221) (lf 132507192090799) (lf 1008892084880932892)) (node (node (lf 999903581619609750) (lf 1144040757645852744) (lf 999903581619609750) (lf 999903581619609750)) (lf 62128917192781) (lf 17114783983) (lf 1035953265466703912)) (node (node (lf 96768634470540) (lf 999900282413105174) (lf 96768634470540) (lf 96768634470540)) (lf 136354475983000) (lf 3227975) (lf 1026920777309929524))) (node (node (node (lf 112711552835717) (lf 1080992560946430004) (lf 112711552835717) (lf 112711552835717)) (lf 434221) (lf 1108016365720846534) (lf 9150287705672744402968)) (node (node (lf 118209782145171) (lf 1117010363385823296) (lf 118209782145171) (lf 118209782145171)) (lf 15436792007) (lf 16175194321) (lf 1035922479140667432)) (node (node (lf 1008894837821472912) (lf 9150666041026793046100) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14430150867) (lf 3260675) (lf 981879282806980652)) (node (node (lf 16040452267) (lf 999900283352629284) (lf 16040452267) (lf 16040452267)) (lf 69825498701915) (lf 3391829) (lf 112155286831156)))) (node (node (node (node (lf 1204363) (lf 136347495497780) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 936856486981271620) (lf 12282388643) (lf 12282388643)) (lf 193520556703776) (lf 3424613)) (node (node (lf 1187981) (lf 9371909859828724056118) (lf 1187981) (lf 1187981)) (lf 35738356162593) (lf 8120999977) (lf 85765396955164)) (node (node (lf 1286173) (lf 1144042956669141056) (lf 1286173) (lf 1286173)) (lf 44535388921925) (lf 8121147447) (lf 1053944574500093992)) (node (node (lf 56628540153895) (lf 9150666049822886068324) (lf 56628540153895) (lf 56628540153895)) (lf 117112082825364) (lf 3211543) (lf 981879282807078956))) (node (node (node (lf 11074117765) (lf 1008923970718318644) (lf 11074117765) (lf 11074117765)) (lf 100617327796375) (lf 15369789635) (lf 3506547)) (node (node (lf 14161191059) (lf 1035930175722291258) (lf 14161191059) (lf 14161191059)) (lf 55531042021443) (lf 130857656139946) (lf 1035913683047710748)) (node (node (lf 4228128799) (lf 1144034160575987784) (lf 4228128799) (lf 4228128799)) (lf 114362968211596) (lf 9372063017957162926262) (lf 128649974579240)) (node (node (lf 6862972516324592599178) (lf 8191291194421656813580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122609976533143) (lf 3391797) (lf 8412697176895033917484))) (node (node (node (lf 1400971) (lf 1080987063388209204) (lf 1400971) (lf 1400971)) (lf 105015911276715) (lf 15369535652) (lf 3506559)) (node (node (lf 702645114753925252) (lf 981901273039798336) (lf 702645114753925252) (lf 702645114753925252)) (lf 954875284410613892) (lf 131407411994799) (lf 1080949679992602652)) (node (node (lf 53330676293661) (lf 1144046255204073544) (lf 53330676293661) (lf 53330676293661)) (lf 101553901350691461298487312) (lf 17114587327) (lf 1080990361923141672)) (node (node (lf 3288719403) (lf 114361557975066) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 3244363) (lf 1144014369366392884))) (node (node (node (lf 7527046280383705464964) (lf 1144046255204073524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 35738356244535) (lf 1108016365720617126) (lf 774702702281457688)) (node (node (lf 963870386419851410) (lf 1080983764853276736) (lf 963870386419851410) (lf 963870386419851410)) (lf 5436416071) (lf 132507124760752) (lf 102258474123304)) (node (node (lf 12013838499) (lf 8412724221582542372950) (lf 12013838499) (lf 12013838499)) (lf 14698602707) (lf 3383707) (lf 1053936877918650412)) (node (node (lf 1450033) (lf 882806693175001126) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3359063) (lf 123151745286196)))) (node (node (node (node (lf 1597587) (lf 1035940071326974004) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 936859785516154954) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101321377) (lf 3441003)) (node (node (lf 1319057) (lf 102259413745722) (lf 1319057) (lf 1319057)) (lf 5033746499) (lf 7583899689) (lf 1035913683047612444)) (node (node (lf 1946378261) (lf 1026932871938015304) (lf 1946378261) (lf 1946378261)) (lf 1495239061920104516) (lf 7986798679) (lf 119852807749672)) (node (node (lf 100067236438178) (lf 9150666050922397696102) (lf 100067236438178) (lf 100067236438178)) (lf 65426780905495) (lf 3162395) (lf 1080958476085624876))) (node (node (node (lf 13221798021) (lf 1117010363385823284) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925158) (lf 15504007331) (lf 3424633)) (node (node (lf 1220629) (lf 117653516124224) (lf 1220629) (lf 1220629)) (lf 55531042086981) (lf 62129856929895) (lf 1144000075715215388)) (node (node (lf 6375596059) (lf 1144037459110920264) (lf 6375596059) (lf 6375596059)) (lf 7449747535) (lf 16712130745) (lf 954875276826345512)) (node (node (lf 26941055131661) (lf 936849887495585812) (lf 26941055131661) (lf 26941055131661)) (lf 14430150809) (lf 3350935) (lf 8855464070661142249516))) (node (node (node (lf 81000833945388945089052676) (lf 1053967664244621364) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12550815914) (lf 6912794663) (lf 128649974415371)) (node (node (lf 1237015) (lf 1053958868151468096) (lf 1237015) (lf 1237015)) (lf 1026937276964839556) (lf 1080995317913796782) (lf 1116978477548503068)) (node (node (lf 87046201075363972919820304) (lf 9150611993433217990732) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 131956429430988) (lf 2089209) (lf 1144050653250650152)) (node (node (lf 4228243495) (lf 7231916398394055458848) (lf 4228243495) (lf 4228243495)) (lf 122060489244874) (lf 3457357) (lf 954865381221548084))) (node (node (node (lf 1433745) (lf 100060390490166) (lf 1433745) (lf 1433745)) (lf 69823216705591) (lf 6913040457) (lf 83567715975192)) (node (node (lf 1253527) (lf 1035951066443415616) (lf 1253527) (lf 1253527)) (lf 99739700883462732043010058) (lf 1666396739890462770) (lf 116553870114856)) (node (node (lf 15235080355) (lf 9150666042126304673878) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 3260685) (lf 819749694476828716)) (node (node (lf 62126769446953) (lf 999900283486847014) (lf 62126769446953) (lf 62126769446953)) (lf 122610245099679) (lf 3391835) (lf 131948912050228))))))
set_option maxRecDepth 524288 in
private def p19161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c386849310c52d6e24e848f0e092d6643a870b092e21825a9c36916a52d5e1f98aa716ab104c308865696a72a9c1c485f10ca52d461bb83e0969f13042a445db83da0a3a16fc5db06450b5616a801505bd2d3601c832b16970a8c16b4b4987de104a5a3c371072d2d16038812c968712f42a34b418ba6183259fc0ed167b14d41dc4b3b8a6a090259cc5f1070d2cde31084ac966b141c2298451007e0a9416b4b33835e097a598c4c109552cbe21a84b4965b09d412d4b2b860e0f7a2edc61b0bb52ca63068410964f10e40114b2583da0a32591c63d0a752c8606a8396963f10e421b8022963b0dc41ef4abf84062afa58dc16902c6021a58cc63f14652c5e0d784b6962b10d42294b13835e0962588c5df0c052c3e0ba81b8961b18fc30f4321869e0c82585c6010c7e14ea584c42d09590f6e1b583da960f14b42ae4b0580aa02640434aa1802206420adc2a105d501760ad8aa100b92c0e01c80749603051c05380868c4f0094020808b15fa189c57fc5950af12bf6090805c95f710ec25a4af9805a01d257bc37707bd2bd60198048959f110c5674af388c2119c2864445888a1432156c2ad05561432578c2a705ad2bbe309860107b12bb61b583d895d7296c0ca4ae9867a160a103c1e7040d2b9e21a845095cb0a341478ae3842a097a570c14d15a52b7e27184e1087612ea56ec29b05c92b260ae805f154315ec2d54a99854e0b6a11dc23b046a1432327c4350975192e2c8857c8c9310ec23a4647863a017a320c2a105ad18e62c18a988c6f296c0c846358ab607d414742a7854e0a94286413f827e160a2aac1f50aaa0a3a318c02f008918be1b582b9070d091613180c4847b08f428282448c53022c5504627826a2b22089c051022501860278060822b014408a42e780860b9a02ec04f00b90c06029830085cb010c17240e580820392071c04101c50bfe02982fe80bf013c02f4063809e018a30bc34f063d184e32086348bf319042fc45bb8c8216ea2eec6410c2d174e32585dc8adb18e42b645918c7216422c1c6470b05170e32385d28b83170c2e046118c261842302c6130c0917ee30985fa8beb184c2fa45e18c261782310c62f0c41177e31785de8c3318bc30c456f8c9e15ba30dc64f0c3516fe2df86288c1316fc30445eb8b7e17aa2e4c5bf0b91181e31386068b5f189c2d745c58c92171227fc63709fd15be31884fe801b15bc006456d8ada003254dc0b100822a6a568c13315a12b6e04b802d0089299e02b8a6695b3028c1b2407780aa01da186c05906190c4602c83108377015c0dd41b780ae06da0dcc057037101d602a807480e701540394ad785520baa525c03114952b560198a4c95a707d40434ad180a202bc08c8112959f11040114acd880e1024565c37707c917662df85d894af00c452b459f8c8e167a564c0ad01f6038a563c12302b9290607480bc8b1300cc52044e583de139203cc58900f1011e1e08046958b02a404345938c4e164a561c4e906a9175632485d49583015c0f18086861f01641874abf840a021a54ec079153a039255ec2970d8d162e2c5807884ef09dc0ad4a47881e291a2c1c58300f118ce325863309fd2aee2cc85a28b8f18e42e34ab9806e072455bc175032116162c28078948f01e41ac8a470b052ad61f5898a95670dac1c34ab184c21f9a557c5eb0b7e16022b8c5710bd52ab60f2819e8ae715cc2fa4aab83ca16f22ffc64b0bfd2aa62098a610a7518fe320863e8bdf192c2f74aa78a360fcc2a5464d8c9e19345464aa584d21e8a551c031009516ce08c815a8847029c211816e820700bc081457b8c9215ea100c5b304012a86099811b00f2017c2c186470af115c603c85710b15161e2c380788b9f18e42e74a9f806201222ccc6390b312a762cc86390b0d165632385948b4b189c2d24a9b8276038a2d0c6490b41172e32385ca953316a40ae4a978b56163e324858e862701641894a958ca21876325861c8b6701e42d986470b050a4603e807f052116f60b9819e8aeb0054145c02103210a261458085051105fe2ba85bc82fb05f40bf850c952717d429d85738ae6190a2bbc5770c992a460768242951f019c19b4a8d8a22152a2dbc64b0b6d15de2bb863b0a752a2e1a8841085c7147c17183a0951305342044a878a2214ea542c1790045064e01b8192950714742a54a81882217bc325860c94ff059453d4a7d82a229ee068812894f31e6c53bc2690ee529d61b5838894e713141718a2c94e3038411546358c6a13fa2f8c6410be117f62fe864f0c7529be27f86010c8218d22fbc64f0bed29b612d825d043606e22dcc6410b7129ae0338169025529a629083a381c20e8a533c1eb03712996166832e8c571934327862a94c71044530c63f0c82183a52fc369070d2976008801f05ad296e0bb817504bd296612d825f00ae05d40f681b894af02840224a5585520c2a529c05905520c4a528c2ed0a620baa081c09f0206011a527c5d10b37189c2cd417982ee05e42864a4d813e04340234171820a0f420b5c17100fa05aa525c0a1009129262e58a478c8e178a522c1e909c50c2e02c830a947f01641518a3e94870a841764a418146011a51fc327061528f605b81289477152451cc63b146f193c3264a358a2a14ea519c5170a750dd61b98375004525761f5836d07b10d361a6835112b9) (ReplayFast.packedGroup 6 0x1b3e13886ce98ef09c436c8c758d8e12543684c738d6a31c624a86aa966f00540ca464d8fe21fd43fc83db085a2cdc30141238c9a048a456c715091622b2560c2691165193602c830300e21934096812b07c20dfc56081d316ff05d401d80229583078c05281bb1582004c0b080da8c9b01c4181805903562d1409583e1016e142c12d802316fe00ec0e944e58c9a14ea257c42f099212ba170c51b097a13942a384750ca60b84636c5f9074130c60ba84548247048c36181231861252617584788dab25244a8412387c20dfc285850706ce2d440d5825b02461b542b48567060601640118c6118b709c413486d10db2123c36b46d58356069462d8c6d04d209c436a82fb0d9e09d436d86d70d962a9c54a8b3098df00fc19b4c6d860601642af828504e209a436c86d50d961b040118515041a318429d86d10c7a10b43194c5b84ea15842b2827104d21b6436786db0d962c3628885778aee2a9a091c3e10a16096c13a81ab06fe141c5a88303034a0bec62d8b0d0246159c62286bf186e2cc426086210caa1524288851b107d30de35d826d0ffd048e1818b0d04ea1b2417d8c450d7e048c1368c57186e1abc3108c6b8caa2a9a634c62118cf19542a44b0d80b20bec2af8285188a008c6308c6504da1ad435e86a5085a2c345194c658ff22004631c48f0ffd316e1f0850b04b609d40d581a706fe2d4418180590ad215842b28c5b0d92021c14186bf024609b435986bd0d5e1a945538a39947228ca091c7f70d521fcc5a9812316ad1afe35f826d100531861688c5f831e115262dc06918b6008a62ec2d1066d316e1ae8205066e00fc0e94c5984e209a43674c578d6609b43fb4c5590be204c629c49510e13146355826d0fd9313e29683c8989b078c10449c18d8630c24dcc9bf1372103c4e04c4b8ff2312613686b4988f06540e946c9988e09c413486c8988f1ab413687f0988b1ae413687fc98871a9c620c7ed0ff212544004c3f82f607ac0dd4c3d90e621bc409886710760d445394b399672187a361c26904e2098c3614c3b84d209c436a4c3983de138261bc6bb16621afa618cc310d4f09b413086a68faf28cc3eb4c3584c21bda619c4970df12c3658684ac98631aa413387d8985f1fb413087da9593022c5644ad380aa2b4a5f2c02717c913f626084fc8c8f023c3234b7f83ce2dfa55dc0b115752bf60128afc97f70ce45fd4bed804a2fb2616c27d150518d60a68634979700b45e54c1f983e308c03b4c2b861e0c341b88c2985460e5a613c30f184b0c3415783e0984700541864c2187c2142c12f4c1f80fe06e4010830c983b0ea40ad4c1b803a00440ca4c19961a14ea60bc50908e930560f784b309bd304e0a6855b080d0ff61fe8b5098230afc5bb4c0589223012607c491090a126c4c94c0d9292253c25f8952929313142608948981714cc219846e98133024241849d0e69302639d84871299071612f81c514b1301e6028945093a1cca602c49f09361d4a396c2bf057a1cb2601c47b0922123c4a64b79928a2de44a04ad3812e2b4a57cc09715f130061b883e097ff14341538bfd887e008a5fdc29d062e0bfa533c17b14cd2fe60a4828e97ef06bc0e64bf58aee151a564c025159115062a082529443064422a4a07866a0d8202ec08b00b912965128a21094a281a5f9c141073a03925f8c42106c12fbe1c182d697db0484045805e97d714d41234ac982422b22325c0250116192a5f4c4510a0e0e5a5f3c36f072d2f960e0806097c710cc22845718ae20d5a2e8c5050771001e2e885cf0b36161c00380e494bf10cc22946298866115223bc0510c5111ce23b850108e5274609a89d08c97048432545738ae6297a5f0c5110a8d2f7e18384b497bb01c419b4ad184f22a32122c24515a1192e02f864b018d2f6e219847497b302d40944bd783762f5610a825a8baf00cc02545c78b8e175a5e9c32b17a30a8c1854bcf82fa067a5e6c2b10a192f2e04b8048979309a43f444b189622f1e158830c8c37188430145b58c3616d200bc0f3002e021a5e2c36f178714d42864bc1805e012a5dec14516d113f61f78bbd09fa13ec5dfc4a7152a151a5dec3ef16be2eda1c2c4fd070a11325a5c45308a200fc5a54bbb886a06a425b4bb988420cda5dbc3ef07b12ed625f842f094d2ece03881ce939f0fac4e74bb180b20f8a4e7c0e1139d2ebe27f85f5070d10162968404975b01540078057003206540e84bab80aa015c0e74ba980aa04b25d3c2fd094d2e9617e83d8974701645cf4ba185fa12b25cfc37107c92e7602a805703a108ae0078019032905fe28b822b0a7605fc3224b9b8c8628ca5ccc36506652b2e02c8aca972f01540954b95898228925c9c6130ca52e460f5817b03412e3e0f28b84971b00e403b473f8e8a1cfc15d872e830306040c1850c9717086c5c4c50d0306097a5c3c95d07d617fc3068412970b05cc0d04b8381520d8a5c0c5190a912dfe0528b7d828a021a5bdc1e3038a06de0ba81b696f3120c244847d12851936326863a96ef10b42264b7596d2097a5b9c5f10c3d2dc61eb82fe96df00ec06d4b6d80fe05ba5b5c5a50afe017a5b4c05703da021a54ec04115392aee09d8113157603925b3c03f00452d9621e8b638a6614325b0c275034a09625afc6050cae180c31084c1094e13e42a34b5d80e204ba5accb5916b7)) (q (ReplayFast.packedGroup 6 0x1fcc3fe82bf16120da459c4b7985520c322e8c50b04b5030e0618b7914a615942b48bb906260abc2e84bb9977215840618b8704be08542aa828f040613da5dcc0c304b917461e4825d0292174412f4b87865213d40e74b79818630824dcc36517b91b5e25084890e9d037e60080df00e21abc18982b108a21b5a4cdc565079d1b5e60080df00e21abc5ee8bb90d660d94053812a8d831b046018c0f16f11b3e23d899a8d83265c4aa847f133d1aee06680228d6701c40d58b6f0d5e2f7427a8c468d5f0e5409640df81be0b343578bb90392115a357cc0101be1acc0d586c10d5e1b5c17d8c5b18921ffc42b86bb02ae2e1a359c1ab00b22dbc1ba83c70d651b0602c8b6f06ea0efc359ccab18511abe0d5805916de0dd41668397034e15842b28bf9079e032c61740df81be15a42b38c7681bf322406f81ab00b230045b78375034a0bec65a86c10d9e315c6258c65161209b4359862313721aba360c1ab00b230045b78375196a322417d855f1905037e0d5805918022dbc1ba81a714a60efc1de83bb185232d410e8b1904b609d45fc852d0772037c2fe8c3704d209c4360820d02fd30a602c802301ae30a265ac1ab034e30042b0856516de2fe41e78313054604241cb4cb384d2062438c4bf994a60efc65580d700b20e5c1518023043a02f458c8bf904b531de61b86d784d209c436386d709361b6261bcc3718b6312624d8c50988731dc62d8c51092a310a4b9c3f312e5310e6248c40985f30ec0114b6f802a0c4a598cb31185d2c861678b208d871b0c6214b3184d2048e131889e8187048c0618071166232ac096812b020a2dba658c5390ad532be13488b184c622c25b7cb6f01b6074c0098cad83c606ea655c01f062532a62ff8b289583098c5604ca7803e005406d47e38fc609843fb4ca58fd609844004ca384c622ca45ac2631169328613488f2993f09a447b490d84d2243248dc2691235242e134890a993b08341134c9b84d2240248bc269122d32661bc8022992309a448a4c6784d2236a62cc2691239311613488f89663048c59880c291eb09a447a425590de09544384c3b8562114260cc51d04fa15225dac86f09261c22598c1a700e20164189801f002a0a8c5ee812d0256036c0538b0b82c2021a55dc0bf071129be24b87009413059406d46db8d9a1b4e22882b106251576142855c8d9b0b24189464d976e0fbc30286570a8d030e06189c08abb14bc2ae44af856212aa0c1c18302ea114a08fc0210625030e09181a505f6030c504864d023e1b245b985fd095e30ec36d8b310d7f144460c46b78a22143e5858bb6895f311435f8b310c3e17c4359836b095e1adc219850e8d6f1adc13687fa8d67323c35845fd9902316a257c519099212bc2fe86a58c4209d463345fd86d610bc28c84af1922187a287c387056a11421edc27d0fa1095624d8812823f0bec2b18c89023e09c41348c590d921b64366836b0bfa09542ae8b070a1e14bc29586cb0d821b4c4ae820d085e29ba12ac36b04aa09d414286c1041a145c0bf853b0c7a17bc2ff838907b6257455d45fd982a0c4c21984ab8546114208fcc8918b61b242b181ab034e294c0d282fb186e047c35886b3095614b429786af0d4a25742fe8a328957294c0d282fb0956157414286a5146618f430e8bb5095a326435b44ab834a0bec25e8c1509560c4c219861f055e18fc2868a33042a1a9208fc26d0fea047c5da84ab095a1fec25e8c998852326208fc36b0c3e188c2f88605023d2e1e4258b871079326629584790aba0a140cf4abb81822aea326ca090186048c3264c8184e209a436c4c5b8d7a09b44004b73990230da08fc3db023e0e22326c1a518b60bec3648c45186e193435e848f0d69193613687f90fea1934216836b023e12b45b98388992f055c2094c8b8866322a64ac26911bd324e13a8c918c26082c12d4c878a3213142a34a098246030c504832906260a8c1588451062600540d581a7032a074c05482089413159c2af82fb1412320e6438c570d7e30dc64184fd191f09b43fa4a0994a6157c18982b1141132361418240941330e464585671411322e292846e991330ec6224c8798b21b6c64084fd141709c45054c8184e21b5e13486d6941709a436646db84e209a436d4a09987632024eeca0913ba103c5054c85898213244a54c838d6213f435d4c8190de21cc433884910aa204c26283ef06a228c25dbc36b176d0e861c383a105e6104263fc023043a31f61bd850c98f728dc5534c79900231c637c84a10fd92f5e24b869896330dec0778b3c81bb00fc0ca40c38246037406146cf84d21b3c0a1842d095a09c431186cd0d9626e6302895c828709c436840dd86260a8c0e384f5066d030e091831305460ac422881ab02460c4c00a819505f6048c5298313055e007c00a80dd0aca074c1948059034e01a4043856903a601a40618151177a050c12d8505077226e462c826904e21b345c386ca9373315c620826d0d622e1c35740c3834a2c640a78287050609340618c4118f626e41368c710d7926e6422886513721ad258cc1ab034e069406f814904b62f5c2b0820b049a31e4061c0c30d9126e60ab83ef13d1030e61d826918b2030c21684ad04e2187c36c8b190d81030e36880c3137131e663c8c4098f709b43594c798d7e09b435e86a504fa05fa63bc26918ed) (ReplayFast.packedGroup 6 0x3152357c6af0d6621724b9c1ab04bd217606f8aba8dff235c37f80c3059a037c6208bdd19111abe06f8c888a8b27844f5854513d1037e2b280de823f0fbc4b940df91ae0c3c08f885d0186266c06f8b8718b601c43578bdc9337047c42e886594de200242ec85d10ca1ace46b86b317ba0a8c18946b381861b4c359497981a20f3a432c11f0f41217608f8c80908f0fd41f78978904f219435b885c823f235c08f830e8ee714443fd8853108e1a041f7815915511a965308a86823f158446b811f0d491aa655688648d4b030c46b86a50d5201c436986af066e1ace3598b868d53030c46b8aeb0d52125462846a98da6312a352c0c315d6235c2b480590d52310463b88270ee6143c618837508fa144421686a50ee9209e5298a3f09de0c4c15782b1072e03444cd877308fa2ee43ba4773904e1dca352c6a506561aba352cb2114a6016417d8397019a008c1588c91097a134c25386a514d932465eb850508f223d453381f104b931de10a8bd6986301b4167833697af097c12d81ed03711aa657586a896df14ec31e826f0bfe1e643cb895d0f292bae46b830f1862111c06188d704e22f5c62c8b6f00e2037c57581d098b309a462c4c6b892a1c6262cc495188f09bc3c74bd784d22f5a618c0c311ae09a436987231823128446246d3859a1b4a4bbc3f512ed2e062848258967314c42864917842a0a0412c48e58a662ffa46bcc0101851b6e1b886cd807e00ec1cb4273965a2a32061c0c304e6325441746b789922ce454a8b8084e7159413946ad8d6e06e2139c561018609cc17d86db0ad21ab446b88e511b20fbc18786cd0d46237237fca3f0da51b3621986cd08a11ab613486ac8db7030c35686db04d2238c06184970e351b6e0618c670d5b09cc36d80c3106220ac06184970dfd1a8e59c8a951821030e2b080c283171a8c35441898316062437446a98d5a1aa2351c26904e21a8a3bac7fb04d61dd247ac19f08f1030e2b2856901851ade21c8c30818709cc06182fb122e311c47a8c9b122e311c35b8c90988f212443886b710a9245e48b8872818715942b480c28f4309a43d04c4198ae0c4a486c90d0fed304626485190a8d030e06182730db71b6c18882b116951b6e13986da964f0834591c6331645030e0618273164d1e8613787a0964f0bec3d18b2717f209a413787990d6e1e825fcc26904de1e5a593c8f11882243435b8a6f84d61dea486c26b0ee123c63fa826b0edd1e8e287861984d209bc3d1450f8efa09ac40140c384e6243453780c305f6143c30c88d184d2241230cc90b188a2edc30085dd04d223546238c108a1f143c478836b164e09a430c88d0964f09a447e48f184d223c2287c5110a1e328413484970e3d29be4868273018629ba428c851092e1c0a537c2fb14de218c4128bf9109929be537885110362fe44214a6f8a222c9c2878a6e964f14442878844921b2c9c62c890d04d2125c3954bf986d61862593c86510f22ab624b870e8c330afc1c385f30c32177c3108c1106462c240c3805b034a074246dc20b04bd209e13587f88d93004c55646bf84d61fba170c3f30a8d09ce2b0827317f20b8435f8cb50d911afe2b4856505f60b8441388df1842069446d88e311ca1afc584482785f60b84134882f106620ac4148b5118420f8441381a50a162c2412d862104ea31aa2fdc45708a60b4459342e1996e2fe413982e1196a31dc3518269196d0e8630885fb0bea146c1b483f3074132de5fc827305c232d463b86a8996b309461083e10a0e142c52c825b08aa0cac168812b14122ef2655c50914b129ae10a853304850b862b482e117f229ac2b28c7b8f4231d6137880094d70b845fc8a6b0aca1f0c137887094d70b8417d8a6b16a230842b283e1034a142c584825b0c4209d432a826910b220fc553887894d7159413488628d6b09a435a42e197f20b845358abb84d232d2535ca6b05c231dc1398c2517f20bec3cd86a318420f840d283670a162c2412d861f03da17c40dc801314122ef455d81288f3709bc3cd4a6b84d20b865fc82e10d431ddc13587fc85c32fe435085690ff2200c3fb8b5118420f843f98a6706ce140c28383f308fa0b8423887fa8d4331dc1398bf905f61a842b4826b0efa1d8463a877116a209f431d8c7b0ed91a86655826b042a1df43508b511842096c3b681a504ea0a0c5848b750c4229ac32a8aa70ee132ae10a8c250d6a308412d81ed050606e45ba80131413019c0958a090259320e1ed87fc98eb28cc3b046a384de1a8a139c27318411aa6350826b0d512f361578bcc98af008400a8c56967310bc26484a68d5b09b463a427397f22ce413986ad18e709a4611c26f0f251ab65fc8c731846307c356812b025a041406d427384e22fe459c82730ed52ce663b8bf918ca307c0d282fb19562ce46418cb584de1e72641c26f0f221e6c64186a296732d4459c4cab98ee2fe46328c1f034a09a417d8cab04d61dda655c26b0ee61da43508c83857e2c24096861f07c202fc2f88367071531de5fc826d04e231d6139876498e7007c1864c6598460c340108c5785620a8c5104c49806e01d2623c1890e5130be6238c2f18e5311e1368271186f30cc3fc4c2f84d231d22dac5b5095930a6151830c984b0dfc1f04c0f80b6074a601c34b063d2fe60618c24977314c423743db87b621ca59cc7ef0ff2))) (q (q (ReplayFast.packedGroup 6 0x15943d746bf92a21ba435f49518dd2019c48688f111361e944a8499b84d61d9a46dc2b906962a04559481b87e6321a3e8c55f05091f3653387c3807204b23dec36d07d629a2374c28504de09a42b2879f0f1e127c37447bb869e13b23dac4c118310a2e01f828b05ad18de2ed850b07ca0c3400a82a30c6d176e12f85db04b51ab603382150d591ec6009801d13351ebe51f82d10fae28823d6c4c10a3a151a3d3c28f14d91ab612f825b03da1ab2142c06700ba0a143d346b38d660f8a3d5c37713d51e9e514878996962cd41f24787818229d22fac1f3033d0c960d288da80bb0a1402e806714b21e1c1928825102e20c4426878510e10c9602e828500ce29643c3878911e21afc4a8836b05720c9455982fd0bea2e6c3e847a586d60ae41a5832515660bf42f789cf16511e2602e806711351e1e40d880d0f9a21644148a7f1085017652c8285022e28bc3c3826f00ba1eec3e187b10f561e161b587ae864b0ae41a587a680bb09a413787890f5a1e143d2851705720d2c29d863d0c86174c2f78611064a0e342088417004a030409c805c8f1309a413787910f12145c29d863d0bde2acc15c878e8f130dac3c087890f5f0ae41a582fd0f4f0e1c18f85df0be51e1e13787bd0f5e1e9c3c387b514ff0ae428b8a931565296610a8a5894df2c4418f4a67825204b404c807694cb03b45f546ad8d5a06e4530c01300420b5a52cca2914b2114a518c43316c51d1e3a3848909161cba517c06718e528ae13488c28c6f18dc22a4a219452114422982c914b62ab2432c7a110c91d1e49184a10e8d283e0368c5c936f086c12c4285850a019c51f8a2908a62964285850514420b4416489b7065a283a514c50908722f5a510c37707ca2d34507c12d02e204aa4dbc50d06260ccc02a888e9337036c644489b8ed609ac3f848418102266a3ebc05500b201ec5cc4773911e09623b4c2eb08e514fe00c8bd68a5b029c547450f8a22145c289889a850b0f24033c50f077a143c2af8067059a143c2b2835f15d60b4c1658285080632a4420880b0c1e0e3c1ca8ba9155a2d7c29f8a228a1f019c57582d30596143c4db836f0a5a0efc640463f85fa23c2307c34f06a22012287c28500ce0b4c16582cd0ed226dc1b783bf1716183c486850f12a1183e52f853102f22ab2287c6bf0696143c4388879109a21ac1f78a668a1f143c208860f0c7e1f5c24487728a1f143c1f788f0939f21cc1f78848936f019c16683cf01a229fc5c6812c8ed308543b4836f0a6a2d7c5eb476980ce0b345b783ce80cf019c2af80670ac20a144328c950936254235fc6bf0ed125e628b85150f9525463b3826b0fd9221e3b6826b0fe5208641e884b0d0a273c3e946d392f20e5a033c06706e22e8c60083971336035451041c3893612144354067910e0a141de856500ce32a440583c7170e0d7c530839701aa210441086d306a228a417a8a2b14aa2b6c02280a1145e26dc507831b03861da2410c80b1042204c43988491076254428d836d1452104417a8c6d0c1d21064058a3110821494529897c94c3202c1b98311108232ac24f86d310252106411884b10de205417e8a6e9017202c42783eb108128c641e8823109621bc43b886907d6299a41ac4c11462202e1f983ef10691b4e402880918ee202a033c5650da6299419a806706c9221e44383bf171611441b7839701aa2982655c7010dfa1c3c27e87089953210c41b881b10aa216c42b89e985fa27a2373c6f904d61b9a64dc253047a14da64ac77904d61ffa644c88504b631560a2812897d31c2c24d849d0df51c2e38584a11029221e1e780d117d10a16443828515d70dc462883e4850b2bac2af888705a60b2c575828518aa0dbc2968c8196be2e2c5564c55850a0f3a60fc25b04ba015c447488180ae0972142c26915d6221c16682d3059603441df89e10f422ea42b08881042a0a14556818304b12e2e03d808102de2e5a556cbd7111f086c10e8022910f2bac443837117463004200839707ca033406880d51716155c446ca6d04ba01fc60f816f0255221e443839701a22bac2af83cf0a5a2d7c5eb850908a1221e575855f0f422bac46b856106de31544f0826911012216094812d013205ba440c8810a2e2ab2440c88711022214447888d18ef0d3c63b4b6f81a204b45eb8a7f002601da556c26f15762dbc556879698ef0bf45a04c5598aa2baa62dc313066931561b985610626299419a809d06c92e2e18185511716008a159c2b300452a5e0638a9702b92bae575837107ca3004628839701aa2e8c4cd8a2188120eac5af8bd70a122882628c2cd18512e1e1de840296bf086c21c850c89fb0bf427e4aeb95d618625a0c3eb195225724a8c34f06962542575ca3f059a0ad44f08abb17f20fbc134826f0f221e3c17e834b063e2d042084aad85fa1e42537c34b145d298e28883ef14c614ea473c3f311cd299e17e86a294c3141c21c86bb886e1aec1cb4a3f88a232ac22b49eb85d611d24cdc085029a29b24bec433133513e635b8aa709f225f24f4c36d07ea2d7c1ec49e184de09a43cc499b991611d40f984e089f3130425384f90a91252605f81510251235e10a828504b5217610a828504b11bfe2928b5118420c0c1f08a671872141c4a446b3996a309a2fcc5f90c011abe2b2887081bf037c46b830e81bf1bfc35780df0aca) (ReplayFast.packedGroup 6 0x1bfc068821507fa10045d187790a0a082c13782690f2a1dfc33c853f01c2223413a817e87fb030c2858a590186084428583e107ca1bfc068840117461de410a821b0a12141429f888d16f2156c648847d0ee901de1df8b8b042a087410d850b18020f941fe83ff105a1e9c06a807f004605bc181807702551bfe1cb812d065630aa37ac5310a1a1b9e21e8bfc84e70fd413940c38186194a31bc2c7072d17b62988bfe8b0f161c1b6876704d21dfa2c3c2690f2909ce31d8a3704e515de3b6876b077e19da2acc26b0ac21fb424d8c94871309ac61940c381861de41c483ef09cb2cb4125c51109c903d63b6876107d60db4519863b0c8617dc3088a69082629f433b400d8eca003413e87608187030c07a853504960dbc2f6424b81ea273c373837716a2096c5eb83e507fe004c010830d14122dd207ac38901ea1de412d827504de144413485770f2903d631b83890a86096c13a80f50eda1dac5ab894914ed03d612d827504d6221c12587f081870e242a180f50186161c5fc40c381ea156407a83890a86030c5fc40f58712150c07a88f10b0f161c5a840f58c6e0e242a188f1018703d42ed884107c6030c2b545598ab22fe231bc55911e1164e622884c8b0f0ffc2ed455984b60dc46008a590ab217b22a6c7930f0628e461643898ef201741c4849704de1c3a1c4c4970de90b063d9826f10650ade106851d0c25084602e850b042a087452c83e107ca2b2c1ff87a700fe153431b830d002a299c03b81050255017637f805d14f2017437f826b0421084e13487ce842309bc3fc41fb8f3a1e5c3bf842d06d61d9a006c76f0eee196c32c87650ec20dac2168517146618f432186450bde18cc30885c1092a2acc1c4821104260afc15b82c10ada00342f38593018a056414c8413082e0fc41f6809506aa07ec2c3418984d606223bcc0f50ef209ac07a8c748ef31e843bd4201812a13a40ed82008ecf145c59346ff8dfe09a407a805d0ac22d6237fc6ff0ac2318c137848f0f3d1bfe07a8c7a8a7f0dc429f83e516422a02303c0790c0e0fda373c01d17ad1ace036812e8ca727844864637860629fc447454d82de18da07ac0f513c215322ddc26911b1153607a890c89f308342908612864b2d542a5424b96ae25245a941938c322a542a640f580ba1e6c2b280f50326159412540f581ea09a427c40f581ea0f0c19244f989261b9a192c90f01ea13e42dd87970f3a10b41de8793064a1dfc10a87b08b77124c13786e6864b0dac1c183ef0a3a1eb4328863304161ec2125c269192907f613587b8832728ec3ff418984de1fd207aca2101ea13e40c9855f09f2100c07a890f031215940fe827504b6082c134876704de1dfc3ca879f0f2e1e7428e832483fb157c27c840301ea243c0c4856504d228ec55d8767085a13042a686510ca6187430c81a504be082c137877f0f2a1e5c28e836d0c2506260c48193842a14a41e386b28313202c2b2819304ea096c12e820b043606e40f181ef04960f6c0c4827d03f9092e12587f50ffa1f143ff87f3064b10b43d6836d1725064e40585650d42064c13581888497146c28e87ca831310b43b787610ef21db428e81891859064e21687f50f8a1ffc3f9851d15060626260836d0ca2187431983250c3103d602e879b09f21bfc10a8b8b0436157c201856500ba243c07a85bb04ea097453681e300fe02140b783650256064c12589dd031209bc14b827d0f02279c1a8878a8b7703d448784f90dfe0854105856504d228ec3b38abb0982153432985bb04de1dfc3ca86790a3a29c20c4c767031227ba3b3c3ef11cd03d648786ff171608542af84f90806159440580f504ea097453681e303de01fc1b28c8312ce09f43b081fd83fa1f4a07ac55f09f21bfc350890f043a085407a8b8b0aca20843508403010a01f41b284e112ce09ac3b388350ef107f626081fd1421259e3ff87ed106b0d4441a48219016100c3d388210496284a410c1f504962e54410490f8abe1e8a416c129110a02140a28a6c904f31a430c46ff8dfe14f42f646ff89f232245eb8021003a0e441c04619885a12a22f9c269121d13e62af84f90be6149c1bb83e50bda0c3410e801514ce0ef41e180da8be728fc54944f98abe13e42938acb16a20ddc1ff83e5060617b410a888f00da1e9c53f8b6d025517b65c48bd689f3157c51f855f14b2142c5eb801306e20dfc504825b04ea097c0d2836700ba0f8c17d80c30dfe30541b28bbd025202fc55684f907c602fc17d8b090c3e17c41c48c73105913e64138967071217cc2f68621146e13e430c496792d61adc4b34aad95ae2aec61e4a93984e0f8a540c303111d29fe067806d025929de3be8b530ed920b6419882f0d6e20b252cc3e1147f21042044a3b84de1e7a517c09f025d14fe29f8bd704be096c009801d03da0604143808706e228223d8c7b117ad28a65e683128c37186c2534a2180ba1e6a4cdc80f04d223123e8c99b14411e6e3e8879b0ff1288662387ec933709a44cd49cf97f223c24a8cabb0d411f461358a768f5f1e4413787ee8d672f5c12f801d00420e040c046ad8f6e09ac4794637825204ac01a80da850b07cc5e7406788a200fc0c8405d850a15943d7828500ba157c51480670d66210435686368d7f28ec29d405d8fa201722fcc5f912b9017635f805c8dd30de428646bf8d7e)) (q (ReplayFast.packedGroup 6 0x114c2288b4b00ce0b44193830703222adc27b8173097a13343fa827504b2196c13a82b5150e14443b6863b146e191c3c585468c8f2a1c31e85ef0c8e2acc3a347f58d7e1e8a083c10704a51e7e13487628ab3098c45244f38fea0034279826904c209ac3b144f38ab22f2c3cf8be314be10cc16482d1032205cc3b484f30666297c5f182d1032205cc21984f10f491eae28187aa900317b41e447a588e60e8c56b479f8fea0034395c79f1159161e27a83328ab31fd40068bcb18ca156459a812b02a2161c1ef83e90f462a1c32186110826194a2c3c26904c21e9432945598fea0a2c632800d1796161c54386430c222cd409581510ab20f7c1f4876d08261caa2acc5590b0d1fee1bb8bc28ed30e8c3b447f7959a0f8a0f4c1e303d212da3fac7f5086a13c427a8453096e283c55b47f5886a13c45a58b2e85172f8c1458a5e8eff10d4229877f0f9f00fc22842078de6081a3d3cab70f9d191e46084a10f4d05de014864680cf14240bb80668fd7007455047df8546008a3c2c9710f0a263a3eec0ad01c91f3e21a84bb18ae0c2a3c2c9a712b2258c3c289888f4b1f7c3f087db0f4a1f721f8c43507e11aee22885070d751f2e4668269102d1a2634482690cfd1f2603e840a820308fc08082468f8b03b43788b3b03e206823e0c30d07c91ee61ff83e08f67098c3fb45598ab2098c451889f1152229c4578785114103f606680bd025203f464446eb8dde1baa0b0c48b0f51053e141816101d6053a3d3c72107de1c7a13fc511150e18ec51b854904ea091c3d3827e8efb17b43be8b1c8f6314cc3d6c77b0a1909fe288853b0eda18f431d83e90bde28dc57b854904fe2acc46084a10e3d1e9e288853b0eda18ec1f48a3715ee151a3d0c71904d21bea3cfc26318e11e763f8826311451e4e12180bb0a191bce03f807d05191bbe37984a10ddd1e061d287808f170f2453283d08f0714d463e46ef89121bba379c7c1091a1bca3c0c3ab02f11dfe21a84bb156e114a3bdc2170ef50fc61f884b68efb100c1b887768ef70864011477983e6068235fc5110d7d1dde1f284028eeb09a440c476d8a222fd220ac41511091dae2b483d08ec30fcc4ba472b9202132447f471586c213da37ec4f103991bde29a837b043214322a3c5490dfa151a27fc4ff04c209a437b44ff89fe1be22bbc57712091c3e24486fa8cb7196c3af8959091a268a32dc65b04d22064250870e8e231c3437fc2690e511bf660c827910fa0fbc43d46f18a6a2a42350c071066519e61e88b3f079115de30585768cb724744898489119d036e01e80da8cb3196413482610fd51966651880084ff228c13f88828c8b03c459e460b91f20fbc4824587916a200a2a6c0b5016e143207ac51101e914fe05b812c899f051c204416582ca2c2a20ac1470251041609581050259070e0e18c0887e310d425d805908a2114c151803f031a0fc426684cf0342159420a830b09e2073c0328023010e0dfc1f083ff15c2052c0a38bd9025214340648c9a882b13c45d943f1886a114c0c68451007e12ec15182b50a7e016417d84bd07fa0fc4183854d0ad6161c2718415010a008c1f083e90812149c28682190c16191465782690cb214742a386510ba6098c30b88a08cb3222c24387108c8b246c134872b090e244a305c26911fe240c24387208b0f10d429284d70a1a008c05a8bd9025a0f840a38b04882b14fc21a84bb08a2114c01f818d07e215ac151854d060e016417d84bd07fa138c5228085039e008c02d83e107d21024293850d04322f640a887e30b0e191432c860b082a0d3c37e8487103d182e306860b0ba628dc1908c190f91196613087e88c8b1ffc37c84870ff5161e436870f090e21da1f8c2a306162f4c5d981e907e115de46a88f911c6236c46645598fee1fb43fa87ef0fe20fbc46d453f87fa15a42b38559195e2b0424e853e8ab31564652849d186a1be22acc7e904c21ffa2a6c05906fe008a29fc26909ff098c38a43fd886a06bc25b83fd184209740fa855b0957053457243fd87fa10d40d784bb09560c2a253c823069620521fec435035e12dc0388bb303d213c41f8c209014a04aa1f6c8fb04d2213a1eac48f092e1bc21d1c53108e10e261348c4686b701fc03e828e850f10b42534211892a125c247873882ff0fd40bf420183ce0a3a0fdc53308e1062624b872682ff0db41d140c3857e030a07ac51b0a3a2252070c28704b5030e15e892080ef0dac1b6896480bb0d6c043400d9442194c0068abb0d4200360708779018601dc0068c59042a017447883890eca1df43b0827d07de092a02ec383073210b410a820b0ab21d943b7865b0cb21d842bb8a330a2e056431e86430c8a187431986110b82104c20b83e907e20fb41ea84a7097a2c1c13a8561053232540ff8200801b030c07080770ef2085402e800d01ea2fe455283ef04d207ec2a640f584de003602e80c301c201dc3bc8215022e03d43be800d0ed503d606180e100ee01743bc820b031210b43d1851104d61fc41b58baf057a1fb203bc077042103861fe80c3042a1de4070817f01ea25e4216820b0312221c1b68b2281eb03d43b7417f82fe0ff60708779085a030c10a8bf904de161a0bfc05d01c21de421680c3042a082c08b889b0f4600344bc818904d60dac3f984ff07421fb2070c0c30422142c52c83e107ca) (q (ReplayFast.packedGroup 6 0x1f9c13c8aa68e832b3c25d444b85f2112a159c0d5072a0aca39fc13502b91cb6396873f0e81247e01e8ca705b5201e15682ea88970c74225891e900b203c40282bf100d1cfe39f872d05721cca396c72d0e7d1866260861886870d0c5b8416d825600d4094408180f602040b64aab816e326204cc099154b00d403a473d8e7a125c4a34aa189762f4c0e8498f8ec2263a54ec0290116046c5b58114953715842014a97835e0742075c0eb042a323254ac4cd0fdd2a4e1678396952310f4174846e94df0bf453788a6951b158400c4a83842a29fa414c309096916ee2dd882894ff29fc1f04a81885a1d9a53fc28b081129f60d784ba94f30c1c25d4a7783ea2df2538c09315d10cae1958b8c94db01fc0cf49ef82e627ba1fcc40f07f129a60bd8aab03a1299e0be81a094b310d422a4a478ab61f22508c25b037511a6231846885cb04e45084007800e0b92522c2f315b929060c081ba947f0aac1cb4a3b88b22e4207bc14901ed0e062b48938817708dc28682a701760dd41c04a3986720a741804a21821a0132508c33d148d282609b81d90b0527be1538b6681e7052c07949e1812a13ac1ac46c98d9201224eec327185122660888aa28fb3019409742658f1a099413587d8875f0ebc1d3850c909f28cc44c483386da0f623c6c26904de098c3c6470584d21c12390c317109d1a76134880e81cf039c05e4675955e0d52339c4cd1065002e54e800700160b92336c66d0ce605640aa86988ce71c840a9869c8cdb19d433981570cd9273e20387f7010d09de46382691021044e058857d0af215fc2cc859f0b5e2a6c13b8112932f2d2c16a499186de2ce24c2c08300f6015402b8209039d186e02c805506650f6617e861b07b11fde04080590fed25e6282850908dd25d656f84b892d7141460b40d9821203624b3c07b001e01224b2c05715c5256602c80570975254608d815c92930e5416d491b8042007c10f48d988662362489c1af121f087412f490d80ae0164327490385a6317a480c1af17ee23fe0e8809b00e9108e0a3842291f707d425b48f191e220c2072c0ad02820392478c2bf1049239e134868c91cb0cb458148db814a074a46cc17b08f123361d48ad687bb0abc1ee83128f071e0c01148b5860e0f8a295c52b09aa11c2457c77b11c9057e207815e915b0fbc5f048a9815a04d454b45c7853a0c042e382c4914f0db45d2463f887618fa452c0b707c1228e2668afa914304dc049858a913707bc0dd464989c2192427146c18d821d3e44d88a10ea2120c3a748a188fa123c3ab489b8916125c24e8990911b12644cb488b83ea1382443c0b101c9220e008801f05b117262e4858090fb028c02641eb806211440ca417b82f607ac0cf487b813e05ba178c2a905e10d1e1a3833f082121b618383e4909f0ce41aa4847887a0ba423a48418a0e2f1c1f248359726152a419c43b08e120b618483de904700fc2f6482187ae274a0d9c1b3034e003240fc0951585205e1a0829f05c9200e057813302292006051841906c11fee2598c388feb10d425b47ef88762c5a3eec7dd048d1f7e259830c8fbb09d412547b3873a27fa3d7c5090a02090a3d6c215162515ce2b98a868f3303ec3cc47a780e20cd23d1c14d15a51a9e13486a6811b02345f2479f81162bf2003c041000d1e6609a87dc8f2f10f41754791807a0b5a3c7c1a704b91e2e04284e08f071dec3c1476b80ae02040418ae5183d1ba621b82cb08a111a6234850c8d770dac1c5428d829a0a32323c53308e903f644780fc838b14cc1ba87ac803315a400c8bcb038a191c374818d0ed61df40c786ba8c8f15a43b586470efb2ea40688b8a8c8f00645e582cb0de20b4c01180cd025907162b4876b0032071410a86470de21df422b8451031e10dc07e477d80321bc40e282150c8e15a43b582cb05a603f61ba80fd00451bc621c818d08a5071600c83fd17961df422b81c508a2063c0e784370de11df600c876b17960b2c169877d039e1bc60d386f08efb080c378c6f1183d1dc661f8471099a134c0dd476b820a1daa3b0c8470ec226120e2c18f08a2142421b864703891dbe13488308ec70514093472b819204b238acb7b037601fc0f78714820b2f2c08246f1851e051409541c5911e0712375c2150de11ba60e881d308aa080c21c84350375174e29a86e8859b0324520427f83a2074c10181ba82c309843b140198ad21e8c13f816117c6297c21982b5059a0b4c3f58067156e064400c863f18a2174c1b8877c8ba7219400685d304d62a1c31d8a370f3e09e41318a8d0ee20fbc3b745d3950e18f400685d30dd518fe26684b682c3219439581608ba7174c4a887af04de18fa395c865086a09fc3958747859a1142395c72b15cd174e2e987470f66174c13187ef18061fb23a3c8a11152300c44f472b84fe0b4c21a8453156e1e9c25b8371097a1db4377c3e907c11bae32186110f221e3c3cc834b08220fa41f78c010f2d196e2988c7c8c8f015c12f427f84fe21922f6c0590fbd13ce203828b829a096a13fc7a309e600343238be314be10cc14582c905a21fac0338191003205cc32d8769097a0f2415a85310bda11d41da827e8cb7297c1458be305a206440b9801900ce1fac164843318821eac400464789e605860b0800d04d61caa0b0c6ef02c21baa2a3c77b0ff513ce27984350efe) (ReplayFast.packedGroup 6 0x5140b681b50ed503ee07d88a88f530f6c1f783f512551e96038812a8f0705ec3d2475d91061e0a3acc26f0f511d4e2458940817b02f454980228ea31d443a98319062e26ba3a9ca15063a26ca3a8c9b5143e0c6c50b473b83ae27c239ac149077108260e681d101360822387c5610abe02ea363cacf162d1aae35586c38d8e09c43f646ab84d209b4355468f82b21a3a352c07103a1189e24b847d0e6917461a78a1e8aab06bc5c08a7c8a7f2e7c1848c1e893317441f244818a160f92061c9270186251223fc813105a008a1acc4d50fdd0cd60d5807106b20a94157833486b314fc01140a5814a31320fdc19b03f502c6058835888db0f4c185435987a60452197c07103a50a161ca80da836b142c40981b504bd07ae01e87c2832306bc599825d0a1208540a68555162d05ce0b98191132612644a64191891a12044a241738e761d4c23f875882231424282850b08ea0a144bc40eb96be31fa018c43902e6114a007c11103220bac00780a30d0604340c882eb0222003c5e5800909ea07aa007c46d08d613dc35280a103ca0124007808701d600bc5e58009078600c4314810d025e1b0a16dc32f15f108a64058837108506460c882ea83d704bc0e9818a832300240188629078602ee05d8211180e250c2508750817702ec4aa888d0eb902ee6028c0709261cea018c2a105da175c0198009054200c41df82ea8063297c16d4009806205cc024884900f601fc5c2800908ca07ac150877b0ba60baa004c03102e62124024807b00fe2e140048463032a07ac11485330176064457882151661048e09187ec832300c40b98849009201ec03f8b850012118c52580a3032a07ac299819117960b243bd8867066628a425981ce8177226405d42298596071205dc173179600c402480a300fe2e14004819103d62124551807b0a66118c05d870f06b221bc0de822913ce273431389b490df1c3c43782f713c921be0188191037a08a45e582f71396189c4d84359954621bc084835890df00c402480a3154604244df435985ee26f205dc23701da219c05d400b919609a440a40098062012403f8b8502e60d6442440078016002400347938a2a1e4a030c33906320d4c55780608f070dd41cb45d38ba61e0a433c50d10270dfc1be802283d700c40ca843303d513a6283881286b305cc6058194831324240c48918867f0cfc274835889af10d426b81ee806f00dc0ca413b90ce04cc09d89c690cf27444e2485b888606b425b413f80a204fa41bc85b07ea20da430c9771315217e1f783eb1261215606f8b1c909329b4024484783da23ea367c9a30d9e26a2262c289111e176a25ac4c5096920ee282850908e120be28c83ef0a951c3e04f8a9e8e0f1c3c40884a10e0d207e36e848b0d351c3e245870e903703bc05e46e58dca125c60846e598d61c8a26bc4d715f51b8637084950dc9204e05e86e6901309d412041df93521d7c0ff891c83bb077c0ee89f0900709e412547fd921209a443047e7875a2d4207bc5050a16290205cc0b901ed1eae28485050a16060461f889b08e11e4e28b8511112d148607a852111391dae13482548e2b22fc13488088e130fac1a58a6e81a71d844c440cb8196034c01140e981d222ba1d9c13307650b8628d82e08daf0cfc40f44e18a0e1382364c31714711ae619d8a448d5f14c454846a581421b22341c1090c6109960de82648cc3156c445452b887614aa32fc531108d197608c88028997006c2654099824a026204ec09d11c918ae0ba87148b7f08643c944e186fa1eaa0bfc51b02fd132e007876a8827125436b4411854228fa1edc929126e0fcc49943cb80762a121d9c08b12a10e8656d83bf16990d4609d8886868f035406686e684ab0d1c4378561074221c4315885510e609541a88873076618ac42a841307421a9443843b390260ecc42f83a118a50ece31588550ffa055c35c834710de2a341d0c565068e21ba1a8c3f307de20ec5a88848868f1c2424f881284b314946458bdb14be07cc2de425587d221cc288862b04aa0e64201881304b221bc357862b10aa0e644398a35161a18ec3218a37074220bc1b8834684b3204c12a825906a2126c43843518c560e6420183cb06e21024409862b10aa0d442738399080621cc03e878b06ca0f944668a7310ce322c248885e84b3204c12c886f0c56095442a8873093621c41d9865707420f1c41743b38ffa21bc1cc88730c56215440d8aa7155a219c1ed8525049203ac204425984aa159443882590d72204c4388019092a217a1a3c7fd155a2a0c1ed42598c56215451a86430c22325c3fe425584aa159443883b30d060954273883b0ffa18ac42a88730cba197c543876d0496190c0f0827507b609e430887e7082610441a38215114229942df82591476132a1d9c2550aca1ff4315885502b22aa4438425590762ed442f825510de21cc1d98867190e195c308862b10aa2a2c40943b38a4e1984219897d05d20ecc52f8be30a1a1ff401f888f156106760ce84e0830b066c0c2499d82ce04a2315c56910de1c242b3849d10e113b62a4862b09d9132634d84870db91316262899f09922692262c4c1098a267225ac9a3135212fc4d341ef897612d40f784e2929300f44a44abb88662ce2533c0a502dd1726120824303e2299a0d1c1f103450b0e01482c30b92017a556c83b0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x12544168c3711920da45404407892a1aaa1dbc7050dc903ce29c80bb0ac2091c1db80f30dc90ede0078495092e1bec389872f0e6e2a1c216863b0ece28dc1b5873116a20fa461686e481e71a7438240b3816603ca117c44f045d0ed6164845083cb2e440f2438d807604ba007c00f03372fa4134819a870f10cc5ed82a113d5066e0cd849b071d003e2b0800e838b0b2c0e2419b871e1284393414f878a1b4a007c14f07460e341c383bb001e10cc29989670dd2066a1c6c14f076e0ed40a783b70942127440a800f0866053c1db840709421274492869112ae0304288838c880f0edc007843308a20ad424e814f080e1284492892f0ae6255a203c3c1070d0e3629d863d0bde114415a838c87a309a45f443b7829e0edc5f440b7816e036a1dbc269071e126c3934273842a09ca0f2c1e503410ed624e848b0be621a21d7c07f06c50e8e1d1853918121ce4245894a8747128424d84890ead066e4f5819b038a11421c7c719093a232a0e2c43305a607121c3ccb1029f15a40a7423f80220b4c11f86e912ce1144283850110850d9e0a68406852b2ae409641e583ca0732149c1a10ef22eea140cb8f039d09e62ac87f2845f0e3c286414f845e14e40a7800e848709c434f42419892073a04ec09d09ed08fe4b3845708a60b4c58f40678a12019a11ccaa30bae115a11bc457059217ea033c06708a5053e00c86ab094212240a7869e84670d74043422f846614e40078be314be00fc219853312ce08bc1e442338a72003c5f18a5f007e10cc4b3823307a21ba41b787b084670efc007823317c6297c01f82d70012197a119c96717c6297c01f82c90ef610cc29989670dee0ebc4f78bda845f1ba44f5819b038908a6130820784d21f92007c00f01d9053e1368724821f043c0a7418990c2260a0a7c75509162652087c47d092e1d6a080c3770f7103b6209862708261d4c39940e980fa1022067c2810506021a007c00f042a062406784d1048e12f40a7400f8312033c2688247097a1f74076800f0a6608a43b686bf040e09d41b884690201033e3ee80ed001e1b940c480cf0a16085441d8979046608bc56b856111461eac3bb8247163a081c50984a504f222e42508716819f1f74076800f031214e406783cf0a66043c0cd8967100e11bc21d843d0196158428384030812052c05e8840819f0624372800f0fba15841238229019e066c11b80ed0a66259c403846f0a0e10ec21e80cb072e08e416780e909d108e6123830d163a081c4018292819f14cc0808275019e092a114c7dd001e08a211bc1890ac2091c3ee80ed001e14cc403846f0876215410384e4845314e41e74207848e1ea42508495023e1d32087c4730f2e11c2076c539001e1f741e440cf8ac211cc2388ad70a0e0f7c1348228806f073401b81ce801f003c1b785330312033c25e84d1048e1db41f480ed08d60ee411b846881db062400780cf097a13441238539077e094c35f82750a6608fc437823c819f003c0c483bf01da003c3578967019e1dec1b786e502161842067c53904a614cc06783e904960eb440440cf8312003c35785690486066c1b7853312ce033c58c83b9004608e4085816b040e1512085c0d50f860e5a067c465075d003e06783e90312003c25e84d10eda091a007c189001e03b62b08246801f1b943088367052a1abc076800f12f103b606783e9049609d437288030a660d9c07686af0fba09041d4810f02162ee421d8387183e0a4a1c3c3e90dca200c149864300190d9e3ee853907a10a56067853308e620ec1db870f048d081e372866d092e12843478938819f06242b08247040e033c25e8215029d091e14a873c829f1b9435f82790525033e0c48207099a134c25e85610fba1b9429c8967048e066c23584630cf20d9c2e983d10d5230bc0b280cf029d0a5625086b2829f1b9454386bf0c7a09e42f7814f052709a441b414f8312259c0a7800d16ba2afc16a838704d20a4c14a880513bd0e1e25084950e5a0e1c3a242478312081c25e85610fba1b9429985390746091c13a86bf0d510e8e1da8848840f1f7429985390d5e0f440768207101e003c23742078fba14e41e880ed03121584372853312ce19cc1d1883b0486091c087810b082e13dc103861184da09a435584a10d2d081e308820709d2190e035812e8c230a0c55f800c882f1b943ee86a70a720f44121810b021e03b4299883b048e0e8c0c486730ac21bcc3708243150e190c30881890fba158429c83d101da14cc3398473074620ec123810f02161b9435386f306920e9c1f0826910a2105c53181570d611bce4b386f309d2021c1b0806d0ec51bce37987d900191a9e29c83d101da14cc41d824704860e8c0c4807f03ce0a0427b86a706c11ace24a87548d4f14e41e8810b021e259c27486b30d4d1b8613686e090df0ec44b546a984d21aa2407c50708ca0ee2121c53308e620ec1d882428d3b125c250869c8fbb15a40c446478df6125c40743b787d20edc3ee43b58a0e0ed4323484995e619e2421c3cb072d20de3ed84950fc920b64748495117d1ff60a680868e470fd456841898e46123c29c818904d22d62391c7230ff9136e26d80868e47127429c8b5904d21c8a405c26d04e21fe23e3c2690f8d1bd61bc86f4836b18ec51b863d0c3a132c61683e907c230841f1850b034a0bec12d85db1612) (ReplayFast.packedGroup 6 0x14cc0e2821515e1093e515880c81031df4040422d845a093a0dbc4af061606dc204856509ee12c42288a8d095e1f7c229803f05c22702277c18f031a008a204c4ef08a61024277c4351081102627884af08a200fc60f8b7b0fea11a45a541b788122b9c5e881b7086a30044cb4409861a277461d41b795ce2c5401f8059054610d40db85610ad210242b2801907561e0463f89c0836f051c277808515ce2c5401f82a3086a12dc60f81b7039204ac4e0462784c622da268c03f0072104a1e5c9650d6908ae11583ca868f0d1c1cb411f89a2047c4bd44dd9666142453e40eb86de0b2c16980ea856710d40d78c610566223c59944d1823e189a225c9d91356278c22589e687b7100c26e84d107b628920c2c1ab030908de3788023031e08da34cc5350ef61a6401146e1831e0b4c22b44178872105a36cc50712060dd236ac3070efd0dee10c837a8a2b10d428a422f8ef608ba368c43517bd1b3e11983368d970b24168877a860b0c143d346c591a2216235fc91104d221aa272c76f11c50d3648c826910e9072e0e5898d09ca25520c0c18106991ad610a849486f70dec40d46b3835626da357c50b0ba50846108809d0a72111c07684cd88761332036c06d18dd0f565ac826f07a91aa60d686a48a7f0c1401142bd857a14fa353cc2508fd17ee0648128879711041e5453f860e22d40b08acc8883008459b443f8a7e03540f58b46880f06bc12e4393860e29f4283886c8287101c32f83930cbe101c0a141bb8376104a1fac3f510650e2e15f838a829f0efc0a74185887e06121c8c39907210ace22085fa817b0acc05e413d819a04f2172c09305c9053e1e3814e866b015c19a447f976211fa34fc13315390f6621683d887ab0f54376849d0f7d1a7648d8bcc8d3303bc2e4419983320792030c08f00c106ee01a81ba8d2f03e42eb4695886a2f4425d44a585a60b2c252469181aa04b2347cc2907c9061610b81848d1b1564011850b05d20ee205dc88f072a02ea33cc0df15ed19de05081d28ce706bc550466f920200e454b466d8a6231fa104c30703dd06665c88199041106ee1a68aa500fe06ea32fcb150139196e46a891505fa23e2222c179088914462a985108c8f1d0c24989608a031d244b4849312dd0af6183886d07c6141c2a98bde84cf191c36c8267116501ce0098072851b140428188470519030e15e80c28ae715cc4b0464784da098436244b9896e12e4220830a8c8710041f0428d851a0f82288c51100ae2b3c414802282a7054c32181590dc5190e34681530db118de25e8bbe82af055c337462b86fa0c241f244ed80fe138a241c96f098225c21a6c8ff03990af61a6896905720af44af434d85760af44ad41cb869a13b20aac1cb0d9d054e0aa81531209055e34a81570d19072e0e58483091e2652313cab5130d1846282850b029a1cd22fdc305097517ce20483e08ae70afc4b740d38ec2263c06983eb1301044617481108ab3196c37a80228a8b10ec4c844ed92aa24841a7893c899b133445187830c7d13a626084ec89a313a426845218a42117422f8a1c8a4327e422d8a008a2b138c25b4511896e12e402c8ace87b71ea41ed885f127d13a66068c8512ad13961a5896089a7287422f8a0089a31b544a944a5963e1dec5e2446986e211a415183e4892b2d9437387b083c70cbc35281e3148111f653a80bf168911ce03f8a1086470bf4191446b86da2302234c3710f811196135867688c71fcc1378794882f063422a40a5865e0294352441383a232b40e943f9809a2b6c5e08a2e87a309b434b43b797ba17b435043b580fe081407b81cc872709a4625414382861fe219fc7f304e21b2a0b9c28317a903b60768172812b025419f43918a2a14821c0c33d0701057e049815e816f0e4c05b41fb887e07ea11ac437076902e611a80b885670dcc31b413d87220aca089c13d022502460488a08871f04e4538438182720fe20afc13902bd0b86440877285bb0054037803d18b5099601e82dc848f0ba423c424398ce20aa120c24111621ffa120c261179108a611488ab04c61fe211fc4c105c1072e4cc847d134106d640586b50da106262858505179e20ea08fc11f031105861f283e30a160a2a079c0df07c5039e3c6826502c21d9205dcc1f025a097c09480651779027604e83a301ce02ea065c241039902ee065809d0175032e04e83a30196039e29c8a8d013a03b2065c09d0e0e02742508489048502ee3838271103d027604e80bb0ad20f441c740bb8176032c07380f3036a259c378823f0dd203f20dac09d0dca09a432340f3813a2cc2073c09d0d55032e3e8809d833615a40da80bb0a72259c12384330de21ba4481809d111e03cc1e7800f0ac2259c01183750196039c2ed409d836a091c05d84330e8e297c315809d09e22f2c0e7409d801e02ec2b08539003210cc374874714be18ac5f18381039602721c0c1cf14d21da2123c495048d06d61c085610a7206d21c0c4950f3502ee0cd80bb0a72158400c838109421aaa1c0c6110df20da6138869881e7297c5f1803f086614c407941b58032062a079c2a718fd02ee29c80bb0ac214e405d800f01e606d41b48947125a224c462827d161a0e021b4c1b5048f12841db41b5892e1254397824701e6003c24a84970e262cc43c9853b0c7628dc2038369185a06d42b487a886d3)) (q (ReplayFast.packedGroup 6 0x276c09c80a313fa103c19e82910112013c00183530bca178c2f4857b0b5e001c0af815d00be03e40008027071e27b452b89f303f2018a003c09f000d000e05189fd063a27dc00180a313fa0c5418c8bd113f5000e00280030a160f82003c30513b5001604f89db012e26b4182802f13ee028c4fe8097135a0c7405089f30006001404f89db000e0a440bb85790b02167c2f586d7140200a405c8a47139202c44e940298142018404f82910051018601789f7013e276c14880a313fa045c050809713e626b418e8177151e16042f586d7140219bc4fa8297117500be04f8097005e049c0848bc0805f027c4ed8097135a0c1460e80030a12141414884750d36132436e848b0016159436f402993e6276c55e89f4800f04dc09a89f501722722002c005075227e2002c00713ee025c4d68029014627f418e83990d7217342bd8004800f028c4fe8007067630744fc4007873200bc1d483ad13921a5c4fc80030522022403e80a1013e27cc4ed8135000e076c0eb8a0113e2156c12b8b24805f04fc4fa83990522022409b80a113e607641d483ad13f2272434b8006800b025c4d6809f0136276a001c00500c227e404b89ad000627dc05189fd063a027c4ed80a113e60a440178a010dae17942bd83f0805f010c05189fd06760c7403d89f5052202240178c13148e10341cc835314921ae203dc09f13b602844f9804f012215e41f8402f814627f414d833b00860f4c4e98029014627f418e809f13b602844f982910112046c23b869f0586076405580af070627d44dd866f005e0362001c09f13b602844f98097135a013c05189fd00c227e419d8043011200cc0018315063227ec1518bd105ae0f4c4e98395026626ec32e83450b4a280403c80950e75000e05089f3012e26b405189fd00c227e419d82910112000c4f6808d0b0217ac2758354800702844f98097135a01844fc80050522028c4fe807b017a000c27581408007027c4ed80a313fa0cec148808901d21f2420683d306a617942d0857b01362fb400189bb060a042405989d30276045205ec03307560eb41d28781054e14342278a9905b2252405e41418ac2002a04dc089060a017a030c2ed000a028c4fe83a9052207dc27582ef100e002c23384f6800b028c4fe89ff000a103c09f400593fe00144fc8097135a04fc0278043014627f4148806105ca028427589f280c3018405189fd067a02844f981d713e205042f285d50af6026c4fd829f06320d0c4e9409b814627f4044807f0966025404689ed161e06f41828062812b0c5418e87df054627da030ca0105da010c05189fd067a0a4404481db00c20252002c1c113fe028c4fe833d000a16042f5814105d900164ff8005013627ec154807b0142027c4f989db03b6075c50089f10fbe12cc18a8a53011a2fb44f689bb114a2dfa04dc0a313fa0cf404d85e50baa15ec16482ed814227ca164c0a313fa076c0eb8a0113e2025c4d68319011a27b40ba82f713ee00fc04f82ed0592276a17bc82117f50bb603d82a100460bb452884610a99026e14880a313fa02241a98319135a026c4f089f2800b00140e0c0971359050614880a313c227f2002c0a313fa27fc19e82910112013c00289c9008205042c1858b0bc618241a98315063a0c644fb89fb14aa0f4c1fb81bf8732056a002c005027f027c4ed40618bc604fc4e94005809e028c4fe89ff067a0a4403f82f707320be42e1838f0002001405089f315ae27ec18c8061060206f40e081bf094627b458789f085f30a4405189fd0112178c1a9831d02b627da17bc9ff0272013c05189fd067a0a4404482f70b06181c2f183d306a60c5418c847085ef0a441d886688523028c4fe807b05ee0be44fb80a1012e027c01982a102b630744f989ad13b60bb41cc83b1074e27fc275840f02722724020847303b2076c0eb89f5140227c42308af304ae1ec41484473814627f419e804f011215c4303831506320f4c238ca5513f50a460ec81d713ea27c414884d50f550bde05189fd05ee27e2211c0ff13910fc60468bed13da26ec0848aa2860b046c4e942d18266274a164cbed13750af601885f483d306bc3714171857a0032064c1eb08a902d661c8470814f14a45f1843305a21b2c286886700621382052c7a5168a029421a80b50a9a029c066853d02e102d605a843518c2243427786a9004502d61648304814f0294486856307e206a458d40a580e204b405280a717ba0b2430d80c9046d029e11a80a502ce02d40538236816b2eac27a87d6814f0294038872a814b109437280710fae029c0f484cf0626029450786f1046e204c6128643025a155c533816f016a11cc5d940a58fae108c61280a4899f008400f801505920edc296836483d31b942b586e5014e08d426740a78d42029c0f444cf8dca1f5c05284cf0625029627780a4899f01c41bf8c25025a133c2118147016a149c5ee8a670a1a113c19746e58aca2a320f4c3650d41032e0f480ca8dc70644610406d983613c427a806d0d8d1ad603288db0fb119ce0d381ce868b047401280af00a2010c1a281db00f216142d2857b022a017c1e98315061509be2bf826f0f3d19be3d1812a8b7b2e5c57044b181aa0dd2088c01b02221562257c14d16d11026220830a85c310d41fe81af14b219cc53c866e83e710cc29289eb0b7a07cc1758c8a838b) (q (ReplayFast.packedGroup 6 0x1b3c2b08569098a2a242a3853501de0dec2278445020e00245354049872603ca023c1610666161c33982328087130430c8287034a0bec240825e808310d453e818d031e244c1848022807300e44258371001e1f4c3ff8a330c7628dc2b188770dde30b201cc56310ee2a1c3ff83c50d0a00e41dd883c807318ec2fb8a370e4605fc3f482730fa500ce55b87f4805b065c000402b813a19f4130867b152a1192014c507089e0e5a012c3d510c9001e00386be802f281422f8a2c800f117426940058e3e09a43804001800200e44ed40018002001a001c421004a0d92000c00313f600144fb829d000200bc4dd89d307ae19742d385d906860c5418d89ad15b62be44ce8028800b274c000800313f600bc4dd8005015e0f5c32e85a30b12166407f89c917e61e640df89f880030004003c0070055000600b89ff005a27e400082f513ed00064ff841900020d8400189fb065a26b42eb80ff0119005e4ff804d002d001e01789bb0242001a00bc017011600ae5e589ac802f000c4fd802d13f20d0414f803313ee012402085ab0b2e00bc4dd804300a6001400082d10b0a075400b89c9015a038c01580550ffa27d44e9827b0b6500ae000802b000601245034017829603fc00b402b800627ec01689f906820a7c01989f7009201042f2804705ce010c02989fd01260c5c390802b05a21612015c4e708b200bc4dd802b000627ec0ea84c71402137c27184a30e1e111c2e3404993ee000c4fd802d13f20d0401789bb000a103420c89fd01260c5c1a985e50bd215ec2d78bed135a0b6c56d811701fe1cfc4e440478066000c4fd802d13f20a7c1a085cd0b9e179c020840d083227f4049831706a501062e285d5005e26ec015800313f6000402389fd06c20c5402082fe808f17142ea831717f6010616283d3088e1c3c2014033805a27e400189fb005e26ec1cc83ad102e017c4e4402d800200bc01683a900c20ea417582ab000600cc2af877680670ea417582ab005e30741cb83c8805b0ea420c836505d61044012c5650791000e00189ad0072276c01789bb0242001c03d80888007013c19489fd0072276c01289ff081e0cf400189f901260c5400080330732010404d85e30b3a0d5c30484e7070200b456d8543008e0f0c2b54033800600ca012c003119a27e2001c03913b6013c19489fd012600bc4dd802513ee00ac00280430676274c02880af02660464001858300f216342d2824480070124001805900020754043814d13ea07840ee81d9140227cc25981c700e606e2001c04f065227f401c800313b5017e5278798809f2be4024c039005e04a2001c093005e26ec00289ff0272103c56385a9008200cc01289f70b5a173c4ff86b900c6000a020c399004a27dc2e585950d7227e41d4809b13fd00e60008a2080672b5c4fc4025805e26ec01289ad012a001c08e89d2804b00e40124007805e26ec0488006804b00040244007813e0ad44fe808f005e26ec002803315aa175c4ed80ff139202844fc833b009e27ec1518007026a009456480fb062a2fba003c059000e27f4047840f13fe274c020834b069e002a020c041005e26ec01280050002017c23b811303aa1ff44fa404f867601040478025009e0c6414f805f0c9615f42bc85910b3215b42e180c50f32083c180839b073e10c45d740a1813e2b544ed85d701fe272409a89fd005e26ec0028c1d014227fc56b840f13f60c64564409f93fa00bc4dd8025000a00044fb81770afa164404f8a9f018a08944f6409f805e26ec048c0af13a5001e27389fd011e00bc4dd8025013e0e6405089f9000e27dc56a85d70122276c07f89fb13920c643cc8aff00bd001e19d80068143023c01789bb004a00141d483b113fe272404d80ad0b2e15ec2c7817700be031c4fb8315070600cc320409f89ce27f4047802f1376009402d809f13f22b5c4fd83190672017c2bc85810b8617ac1ab80a115aa30744ed840f13fd02862068ad713f627f400289f706622fec1e98a9b13fe103c1f589db021a1a4a04fc4e713fa00bc4dd8025067601344fb8007863a0bcc003409b805e26ec0028399076203944e44095864e0222048c2a3073200bc4dd803307422b542eb83bf05ae26b44ed80ff062a2fb44e4857d0b321e62046c02f137604840128005139202b409a808d073202442c880c70706025418a8ac9081a0f242b28ad8812b27240468135005e26ec002809513ee0c6c564840d005102561cc89c902b627e440087b2812300bc4dd812101160014000857d0b5a2fb439f8315081a0d82046c02f137602b40908025000a1e642cb859b0b1e09bc062407b862a0bec193832900f627dc4d6857d0afe16642d789d3005e26ec1a48005015e0ecc34f8b4106a2272407f887c811300045f8407b805e26ec18a832917da26b2031c39d084501860ad8061026227dc20689fd005e26ec002800115ae0bac4fd801500a60ce418b8a4d008a276c07f8093159227244d6804105b6045c39f86390ac616ac2d885d50bd61b241ab84a30986139c3c58a0080c3000451089db15ae01844e480ff000501864fb89fd13f60c5c19c80530126103401789bb000a00040208135159226b402a82db022e18e40ea8086809b000457a402f80021a0a014c00106c1009e2b2800a800f023c33a805e800b03e4001c04d0003070400289ff013e) (ReplayFast.packedGroup 6 0x92050c4930f41027e24387a0804b1f2c00786ab013e1f4459883fd004a1f2a031c06500c5026e04d805e813f02743e5409595b618c4097406d835e01b203fc6f1017a01ce170807315cd019e23486d2804b08444cd401b813a006c29c8c4300362704012801b04362ccc0c54025803610d458a845100e6062a00dc561003600ec29c8025013a10d458a800700ce2adc12f403b813a0ff41ac874e8037003c10882290036003c06580e7013a243421a809f0cbe063435388670aa6087c3fa854d0529006e03f800f013a039c052801b0076067c2958561074501fe0078211045100ee007809d019601fc26c803b01ae028421a87f5165e06c404a8a0f015a1534096832b156e2962050c09d09b200ec06b85610141035e42d81a9177612e45ee80dd0d4900ee04e84d90ac2158c1d780e7014a216c0d486a5032a00ec5a240d591a609a440e40cb8ac6148c62740178d7e072c1af8016810710cc041864108a1031e1e38b4a818b0a340db4017802e117422d8a02817b1b9404e85650bf902e6000804901be2f34145840509e502ce21a81af1696193a058c8eb04d220e2057c8bd015e238424f871a815f159447180af11ba122c38d40af8fe202bc46f879d152a308a057c4a30aca027447140ab8db206340c240a39546175c22a40a18a72009204fc18f0cbd026e30784a6813332844224097993e212a04ac69d0615023615482b108f1020e2988bda8103117c50d406d814a2ecc03686a480af06bc1598090808b18ac1b88045087e042c08084c480a305344e7404b82b22d22022c3710c5629fc085888e807b02345a3403580ae016404189748053310c011c029077e0dbc0858023072d00a61df836f0216040c02280970255008e56a8045012e04ba00dc021088606b405740138046223c4b940118a6a00441b781790052028a008c3bf0022175c5f340118022004c0258029006a104c0e981d1034e035401e83bb173a0ef40b98ac5066e026a008cb9d0102006c29a836f02fa0044011401b80362f1402883bd04a61eba040c01b178a014404085410f5d020600d8bc5087a00840f2405180a203bc025853506de025404087e705ba035a040c0810375025602880ef01ae00d40e983bb01e22e741de88d7157e15aa028c0ef173a00a41de801b06de035424a80ec80530efc04f853500360dbc55d85c901de2f14028839700522e7425240518a6a006c1b78abb0b9203bc5e284390f8a10dc1de80510dc2261434c4051951a035c01d80508103004c0c0401b8a120204228801a80df245448e865b0d45006e1de800f016201bc050836f01020e5c06a82190a6a08ac1df801b042e0854284804b04a6026413f83b501561afc0f280950a4102c603780a100362e5c10b821906de02041cb80d500460ba407640a186de028410b80a38d9a0652050c2150096020410b836f03760e5a037c3bf0102006c10c8217042a012c0378be70f4a035a04ac05506de01d41cb80a3047a0eb404a4081877a020410b82190142015401184a508820a8410a8509009614d404c80ed01571dc437e846e81331c3c04c86c08143006c1ca812f077a085400782668103085c10a804b09a1006e0258215042e006c268808080df0dbc0378a930076104a04cc96b033a25e2040c01b042a0ef41b780a1072d006e1dd801b01021dea04acb51061e04f200dc21700360efc0588219042a1424025816b013202ac0928095010a03c40a3814501ee08f403d828081570efc0b5836f015502560b78a6700fe025204cc217077e05ac10a804b0a6a0dbc20981e3013202ae20880aa81630efc04fc3bd04a5012e04f81030095028e29a823b0b7a0ee2025c04b0146086404f83bf01ae2b6c09540ad80b214fa051c09f0096085406a89c0814300ec06a80a28137050c0b5809b04a6112a04fc0a106de027c05640af861612ea056c0a1009608540568143077a099a056c06b0d2102ae20a86451109028605083bf15b619dc02240a38286099a050c04b0a122564025821704322f9c2528194813f00fc1cb404b978a15141de843501d9004600883bf0095026e0a98156812b03dc0e7400d8d660032049c0f507222602048c435096e145427680ca811f242c431408d86e22e7c1f0808d05460c340c887cc811b2d140b84041921a0102024c0490619022e10c82cc8007144c00140898e1621d203dc5310d1901e621986f1000e19b42ac8215022101ce21a8a7d1226208a034c42f174d018e06787ac80bf017c38140618bde11f202fc05f10ae127c406405f8ca6017c4298061152a1f8a030c565013a216202fc05f10b21c0c243856510ad017e245870280a7080c3394051807a115a020c04105c1013e11a8236808f213441f8047104901362fc87bc8057239c015404980020c4a015c04900561a12024c67f093e19c2015c67f0aca1a1c244802b0d01011e4538254806f0dc459a40078f9e114a001c5190a3e2602000c569000205c40c54001800215842b487f7008e01bc1f2850b12e6204a000c049060e01642b2800309e2080c55f814d05160ffc5ea825d031209340bd809d05e2001c0004003809a0c0c0248059009e296c2778023104601bc36d8037066e069c1ae823307fe000a027c1d3039a01bc0d58022809b0c1c02483dd060601642b28011043a307c145825f16d22afc0d3806903a6)))) (q (q (ReplayFast.packedGroup 6 0x2433140e3801225fa06ec0091129035e004883e81ab002448240d180122462065c00912b5031e0048824818b002446a40bb80122582058c0090fa902b600488308157002448a40a980122242053c0090ebd028e004891c814300244d4409f8012258a04ec00913010266004889c812f00244b84091801221e2042c0090e95020e00486bc80c30024386405780121ca2027c00912dd01363c780868097309400240438576002a020c3470a1900fe1b88a7e807b0cbc0198bdd084202a427a89b880670b1c019403b9802001201bc2b9001500464b6895b00220f6200ec01d0eb900ce16780ba804f259410a80ab1461006e50c8a1507ae275200cc00f0aca006447488ed09261c7200cc279003223b4231800f0cce002c00d84850161006e2198a5f17c61bc400381c50086190412c401988c6006447480a5067d006600c871c801f23bc004c00f0011006624b88ef0926159447640178a0e1aba004c19b013a00dc29c800900fe133400b4009899a00dc00c8009006612f400d850f15ce0ad42b480270a76001431e863b0bde28dc01d4033886a001c0198b148077006c55985bb115a0b0200cc0370a72002400d865f007600fc16b8575003202cc4e0403b95ce00da004c009099a0272004c0370a7200ec32f809d086a2b9c3a38007156e1a541268008807700dc29c8039951a01fc4e04037842200dc01c8c2f0076008c474403b8072222428b800b007623f429d863b0bee18f42ff8c2f006e0274020868b01a2012c002803d0451012e1f5836d12ba0b8c24d82fb120e228c4844041873214e407c83ce807700e400585690936242201cc26104d600e40058c2f0ac2081c01d849b0f7d00e63cd81b5042600dc04e800b093608a40f48039021e2a544cc403984fa008c125811f04d215a401c4037801614e400d809d0486310c3cd822903d200dc002863d00c217bc31780d4806f2a1c42740178016005c244848d0e21005e00586bf094213fa004c04103061fd458a86f10efe009c01b81790012005c52d80c509da2a7a020c027006e002421a800715ce17b41f24017886a001c00b851108fd005e58a818302f2153c3fa4009804e00dc1f08b150fd600745738a43004e002414980410ac2158c2a983a3002d01060138ae714ba0074149803707ca0104521800908360e8c00b87fb09c6024404280230be501060208435036e0a342df8288804f10d40038b15121a29e40ba881310d900262b3855f086a009c0258009018e08e2004c4350abe012c01b8007162a0f7c3bb83bd0011012e292856515ce243418386d50da2029c26b804f057a19241bf8c1d1655009e2af8565086a08e41e38209086a2d2c0f740098012020a002c027001600142b288f7093e1c7a022c4910015009e0028565001609a4425849f0e0100960318a96800b00941f68561000900960138025000a150c02281bd00321ab2022c02700960114650404b809a012c0138593013a009442283fd0fc1013613080270a860014012801911e5012e0138543000a009400c87b6808b150c0028019004900d61fe80bc800b001404e8592800b001401a849d0b2500d601a88f703fa00941fe8240806b00d404b40278b26009c10840358b26123c04c4031893e002a013c00f0b2500960128271191d009650586b08023120c4b6400b804a159c0088715049e002c01387ed004a157c40c851b07e600c4344815904c21f6c5ea8275064900c601283c700610046013803100221f42005c057006a00942b28269001600c401280270a52297c5f18665007e1ba41174031804a1594018800b93360284005403584d2231a018c03100ae0094022893b1022248c49a80350d121e1c2f7860d0abe253c02588c6806b015c02288110eb2009401382490062015c02288110aca01340568263116e00d40cc86eb07b50136012855f031a0094013824900ae0114408804d0f8a0854313404d808a015c0128565006220441ed8263006a22da022c025004e14a45f18a5f008a0f0c0048386808b10cc0514031804a157c0128031004e03745f18a5f007e1fdc0538a61038a2cc2018c99b0f42035c249800a804f009c01886c2808710cc29282cb01d607ca018c0270cca037401285250fda010c057804513362f8c21980070596098c44f80eb01fa00c41c340459662009c02180af10fe1fb410680ad119e147446180250aca002c02288c9085a1304011871507e608fc5df865105f618cc5cf846a808b03740138043015e1fb443f8665118602b4012843b008a23041c4802314fa1c5417d83c7009a1a22021c0270fda21fc46180ad119e0374065809f13360e24106851d008616e4072404381c6180430f804311820dac04d8bb70ade09d417d861504ba155465981a5119211345d082b50f4e22ea021c0250aca07a400580431191039628e838901c6177415b8cb3070a3272071c429085a23240f487ef14fa230425e82fb0c99027e065802707061fb405688cf01ba10cc1c480250aca002c05283fd0f12027a065c0270245026e1f780ca804f009c0568774804f1e8413487c70a3a09f401287d116621aac04d899b0926009a04dc0250aca02941fe800b013609540ff84e881bb015c13b40d98c3e0dac15b409f9192230446184fd1175015e06b809f001500d601a83fd00ad035e2b2802481970dac41a40ad8abe) (ReplayFast.packedGroup 6 0x69c48b890f04be0974009850b0a0a19840f381f100be0bec046811501ee093435180f91419008e2b18007006a02941fe80470046261401680370a5e085442e855d01c2069402481150c52136c01382a70f221ad2024c4bd002210bc254811104d2042431180c50092178417e81f7181e0c8201bc24d005a014c01b81d280a7011c01183fd014a01b401a856300ca0d8c07f8079143d00de01a804707fa02940368563000e00445c1806704d20bf406885d101a900b60238563014a00d41fe8011000e00b40d9891700da00da016c18f031a00d402389850ac6001c1fe8011014a01b40168433006e085401385d3079100de1268269018a035417e80d1069e0d7c50f402d831a001c08a81a111ae093408b802d04d202a2011c56307fa004401a80a507d2008c15a80370efa014c0734037806a008c15a83e90ac6001c1fe8011014a00dc030805385fa04440878aed0c0604242ef8616806f158c1fe82d30596155c00680fc80470ff4008806905fa105c052806d0ac600d4029805500d601941b180ff144e00dc087802306ea1b4a029c06907fa02940368563006a01640294069814a001c030c2690189016646b824c80a70d7c3a84047800e0ff400880a511ae005402385570aa61544440825d04b606940d3850b04161424043805f00ca0bec5bc8c29025a236422a80bf022a061c113842f0b690056030804b000a016428382af0029012602480690c3a18b408887bb0211012625f8110802b004c27780c8801f15940058407001a1584265800f00e2014c04080b901be012410e8015076e2c043d240818ac2132c0388053014a1e9c09687a502ca247a007c5650016101c2b0800e80ff01c409687a502ce107c2138005016e2f7203dc0bb0982027a03cca2307ae275a03ac4930232029c4f4808480e70f4c205406d87a60c3a031c3d3062100161f0800480c30f8c002405f87ca0012028c3fb0009011e200800480730df4002402f86ee0012014c05500c50096373807a800f001c2b0808900620182003c0070112044c01780290225001e0038045011d001e0488025022600e404481c3005200442198089018e03943788079000e114406b804713d20012023c0e510261a3a01fc42f0a3201a417e836b0c3e324c35b4033890e01e408a40018ac215a40004025814a0092017c0e900160974005802f093200142b08c790ad2003c056800d00be004405e808f085a02440d980330162147413e809b04162842019c00b17a900be0058569001a004405e808f085a158404882fb0092037c15882a907d21a8c12d825d17aa045428281b3016223d428e8636805306bc014808900160972014c0e907fa2d6a012c08304da31e2005c561004a002c2b4800e8017009400580290de201ca005c00b15c615a400580250ac200cc544803f03d21374185863f05e22a2429b835b022a008400a837305460c245e681a300ea053c1cb80d3045a0204017403f804a002c0198a9704be142425d8c0100fe1022019c4dd00b201b407440258ac2011c07481e90016011c31f811500660b84047842b039a07445ce80ab0ad209d4487802500d61d0412f820114aa184401f4047801600cc0e681d1040608145ce80ab0ad202f42b0804700a20c3c074806b01660a0c57240b3800a097c100824d06ce184444782a100df030c00d4051819e08040a68678808f15840058569008e097c544850b01be0f9a023c5690ac2002c13a80bd0022023c216825f007f082c10a803f008d00ce2b080ab001615a413a80330166011c31f8115011e10ac0c3851900a209a406280af057e113430a81e9146e03c42a540518856041c02f844d0c2a07a451b882f000900ce074800b0066097c028806b0719014605e821b032900fe00280d300ee024c41a400b8016071c019810c801703a4005800500660144095400b835e02ac05e856901e6150c00581ab00660f4c074800101de023c00881a500de074c02d8103007d02ae01980aa81e700cc05580f5006604340748051835e07b42b4856100ca0144079410d825603a207ac0f501d1040e21682fd17420aec16f40f5835e15a42b0800101e902ae3d280e880df07241c6819480cf00fc06240478122010613480a2806705142b4810d10f5003e0748001817a008c5d6800f0226000420180df00661e9a007c1130082003c01fc269018d003e0208023001e024c00880bd011e10b401f804704d2035a023c011000a034c1b682fd15de09a410580468083008c05e808f018a035400c801100160aec3848005007f0dc4033400f822602f4008808f085a003c5d68023042a00fc002830f01a6100c1b6804704d2028c062810300de146c1fa88a715de045425e86010442088c29981fb0bba11344e182b509620102023c0050022011c04880c70c06181428d82fd0c42195c2a58b610959003e01180d704d2003a008c76b01550026004801082330024323408f8012023a08bc0090dfd00ae004802a81270024049406f801201ba023c009008d045600486be8227002432c411180120d32087c00909c9042600486c4820f002447841038012196a080c0090a0103fe00481ca81f700242b940c38012030a069c00901a503e600481de81ef002425a40f580121e1203bc00900ed03c6004860a81df00242bb40eb80122192074c0090bf9039e004866a81cb)) (q (ReplayFast.packedGroup 5 0x2e00780010016054400a8275000a15a40478023042a097c59981a5002210b4010861f0c4a188c2ee85f10b8217845bb80350d76032c057804f05fa0c7c275829880470004005816702d2003400284cb002a176c128850904ae29dc25b806d05aa006a005c00d04ea0004265816d025604a405f800f0046176c262821d194e0f04005402380b6000400a80050ad2023c10a802904be00440d2842d0042187c31185f10bc21aec19180ca804312a45d0807a801f0054061400d84ea001400084cb002a01f40b18283029231543d2816d001a11b400985fb019a0944132806e801b00040b684cb0ad20054010801f001a0094360400d803e02fc0b6800b14f60252005c093002a0014265808f00ee002c59986c70416001c25e80410a9219442db85ef0c66089c22486bb021d002e0028077012600042b48015011e0044216800b041618cc0038651022209a45a780a2801700540478011085a001403b8093000215a412f81a5000e002c25488270c3e027427c8098801700dc008400384ea00042b484cb002a140c283850b04be2ccc0d281a70356002c3c58163050631540b68a3d1556004c00182ad11e9002e2858b3304be0694283850304ea00140008569099600542ed800b001a003c1bc82a506e6000c0478011004601d407d4023803608c405a40038022023c08a80f70006209c0aa400f800a142c59980010996002c006801504be06ac007806b0026109451e400f825604b40b384b1016e030c129801a801b0abc031400b8a16097c0d38071066a01740f58336800b0004006812b02ce002c01d8005005e0f32005c00109960034095800f02d2002a007c25d034e2c6a006c001099601ac032800d001e0144026400f899601ac00680650015003602580050072004a005c0070016064425780270081002e03f8001801e0054047803f00220004019856b0016003412e8bd504b606940d3850b0a0a142402f800505f62de41f486a31612008c08a8621015223d432a851d1685009e13a801104be142c2828509042a017c00282fb16f2009c31a86b703e211e408a403f835e0974005856a800300fc00081af04ba002c0884001801e00cc00a808f0022011c00580070002012417e80608093001c12e81a517aa10b40118b09015203640574047822200fe273856a806b0894003400f801e15aa019c0a3004709a40034015802a008c01a84cb07fa00440528032806f044413484c1014500ce0038061022209a4051805713d200cc00c402d822a03dc030842f04d2028c1fa803f00320eec05740278956097200ac023006a132c1fe8011002a0fa42b58051083e05b40958065010e) (q (ReplayFast.packedGroup 4 0x1594074811301d6005404780010ac201140884001800215a400a808f000a000c12e8bd504b606940d781ab000e082c10e8011085a0024010861f0c4217c432a800d077610940058128801b024c309836d013a038c00c87b501b9002e05f810f04d20dac1c580c4801301c43d28427025a059c19b83b71862036a001c0010006002420f87a480130004001800d029a001426580090a16097c2ed81ab002e01ca004c0010006003400a808f032200442168569029a0fa413a80050996002c00f890f003a131400381a501160084015861f0c4217c432a800909f60dac2a5809680130024060838b00c1003620e816c801700042b48015000606440a6866107d209d400284cb011e004c00585db051e1414284807303e2001c123802d0021002e00882150796097c08a80f7034a064c23d80a0800700042658569002a023c001800d0016042c007801d0046004400d80430231008e26581af0d8e07d4572401b8002000c00583c50996042c00a800f003a003400284a300460094116806d050a006a012c5db079603b2011c001084a04a200ec0cd0039003e03887a5007a109c0968a5b019a0eda005c0050002132c2b48015011e002c03887a5084e04b40b38ca7066e0ccc05f82b503d6036c17d888f121e2ccc0d280111612187c2f886bb0201) (ReplayFast.packedGroup 0 0xc082800080070fe4000c00116e600c400183d10df1000e13483688003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19161 : (runProg 6 (evenMask 217) (s19161,get4 s19161 0) p19161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h68 h77 h84 h90 h96 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s19161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5350 u90 90) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1205,(R Z7596 u28 28),Z1205,Z1205⟩,Z2443,Z3737⟩,⟨⟨(R u71 Z324 71),(R Z5432 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1590,(R u52 Z2670 52),(R Z4794 u90 90)⟩,⟨⟨(R u108 Z582 108),(R Z5634 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,Z1894,(R u121 Z2955 121),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5816,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2131,Z3380,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5369 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1293 30),(R Z7756 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u128 (R u108 Z2497 108) 128),Z3806⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5510 u96 96),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u65 Z1689 65),(R u52 Z2686 52),(R Z4921 u90 90)⟩,⟨⟨Z663,(R Z5661 u100 100),Z663,Z663⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3034 57),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5867,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2210 u44 44),Z3443,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5389 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1390,(R u121 Z2550 121),Z3861⟩,⟨⟨Z456,(R (R Z5590 u96 96) u100 100),Z456,Z456⟩,Z1732,Z2827,(R Z4953 u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z5693 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1990 7),(R u128 (R u108 Z3116 108) 128),(R Z5142 u84 84)⟩,⟨⟨Z1088,(R Z7134 u28 28),Z1088,Z1088⟩,(R u108 Z2275 108),Z3619,Z5305⟩⟩,⟨⟨⟨Z270,(R Z5405 u90 90),Z270,Z270⟩,(R u62 (R u30 Z1504 30) 62),Z2651,(R Z4300 u90 90)⟩,⟨⟨Z503,(R Z5614 u96 96),Z503,Z503⟩,Z1765,(R Z2875 u103 103),(R Z5001 u100 100)⟩,⟨⟨Z785,Z5750,Z785,Z785⟩,(R (R Z2078 u100 100) u103 103),(R u128 (R u126 Z3292 126) 128),(R Z5193 u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z7444 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2344 u77 77) u110 110) u125 125),Z3677,(R Z5332 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5354 u90 90) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z7692 u28 28),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R Z2452 u103 103),Z3757⟩,⟨⟨Z334,(R Z5437 u96 96),Z334,Z334⟩,(R Z1601 u96 96),(R u52 Z2674 52),(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R Z5640 u96 96),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,Z1914,(R u121 Z2962 121),(R (R Z5084 u84 84) u90 90)⟩,⟨⟨Z879,Z5837,Z879,Z879⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3386,Z5218⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5375 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,Z7809,Z1341,Z1341⟩,Z2507,Z3825⟩,⟨⟨(R u71 Z370 71),(R Z5514 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1698 65),(R (R Z2741 u54 54) u61 61),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5672 u100 100),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,Z1954,(R u121 Z3048 121),(R (R Z5125 u84 84) u96 96)⟩,⟨⟨Z1053,Z5872,Z1053,Z1053⟩,(R u108 Z2220 108),Z3469,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z5393 u90 90),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,Z1430,Z2570,Z3868⟩,⟨⟨Z467,(R (R Z5594 u96 96) u100 100),Z467,Z467⟩,Z1744,Z2836,(R Z4981 u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5698 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2030,(R (R Z3233 u61 61) u64 64),(R Z5155 u84 84)⟩,⟨⟨Z1108,(R Z7217 u28 28),Z1108,Z1108⟩,(R u108 (R Z2289 u100 100) 108),Z3641,(R Z5316 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z5409 u90 90),Z289,Z289⟩,(R u62 (R u30 Z1513 30) 62),Z2657,(R Z4477 u100 100)⟩,⟨⟨Z522,(R Z5619 u96 96),Z522,Z522⟩,Z1805,Z2888,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z799,Z5777,Z799,Z799⟩,(R u57 Z2086 57),(R u128 (R u126 Z3304 126) 128),(R Z5197 u90 90)⟩,⟨⟨(R u71 Z1165 71),(R Z7450 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3692,(R Z5337 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5358 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1250 57),Z7731,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3762⟩,⟨⟨(R u7 Z342 7),(R Z5441 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1605,(R u52 Z2678 52),(R Z4846 u100 100)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R Z5645 u96 96),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,Z1922,(R u57 Z3019 57),(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5854,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u108 Z2166 108),Z3415,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5380 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1372,Z7847,Z1372,Z1372⟩,(R u57 Z2525 57),Z3833⟩,⟨⟨(R u1 Z398 1),(R Z5518 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1704 65),Z2757,(R Z4944 u90 90)⟩,⟨⟨Z705,(R Z5679 u100 100),Z705,Z705⟩,(R Z1973 u118 118),(R u121 Z3058 121),(R (R Z5130 u84 84) u100 100)⟩,⟨⟨Z1062,(R Z6994 u28 28),Z1062,Z1062⟩,(R u108 Z2224 108),Z3475,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5397 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1445 u84 84) u96 96),(R (R (R Z2607 u116 116) u118 118) u122 122),Z3882⟩,⟨⟨Z479,(R Z5601 u96 96),Z479,Z479⟩,Z1757,Z2856,(R Z4985 u96 96)⟩,⟨⟨Z758,(R Z5702 u100 100),Z758,Z758⟩,Z2047,(R u128 Z3243 128),(R Z5180 u84 84)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7294 u77 77),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u108 (R Z2294 u100 100) 108),Z3647,(R Z5323 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5413 u90 90),Z293,Z293⟩,(R u62 (R u30 Z1519 30) 62),(R Z2661 u116 116),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z538,(R Z5625 u96 96),Z538,Z538⟩,(R (R Z1817 u67 67) u103 103),(R u128 Z2913 128),(R Z5070 u84 84)⟩,⟨⟨(R Z810 u96 96),Z5788,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u121 Z2115 121),Z3328,(R Z5201 u90 90)⟩,⟨⟨(R u71 Z1172 71),(R Z7568 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2405,Z3710,(R (R Z5342 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5362 u90 90) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),(R Z7745 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2485 108),Z3780⟩,⟨⟨(R u71 Z362 71),Z5498,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1631 u28 28) u64 64),(R u52 Z2682 52),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z653,(R Z5650 u96 96),Z653,Z653⟩,Z1928,(R u57 Z3029 57),(R (R (R Z5115 u84 84) u96 96) u100 100)⟩,⟨⟨Z954,Z5861,Z954,Z954⟩,Z2189,Z3425,(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5385 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1384,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u65 Z427 65),(R Z5528 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1723,(R (R Z2769 u118 118) u125 125),(R Z4948 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5687 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1981 7),Z3071,(R (R Z5135 u84 84) u100 100)⟩,⟨⟨Z1072,(R Z7072 u28 28),Z1072,Z1072⟩,Z2241,Z3566,Z5289⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5401 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1495 u94 94) u125 125),Z2613,(R Z4189 u90 90)⟩,⟨⟨Z488,(R Z5610 u96 96),Z488,Z488⟩,(R Z1761 u100 100),Z2866,(R Z4989 u96 96)⟩,⟨⟨Z777,(R Z5707 u100 100),Z777,Z777⟩,Z2055,Z3256,(R Z5185 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z7401 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2316 u46 46) u61 61),Z3670,(R (R Z5327 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5417 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1557,Z2665,(R Z4771 u96 96)⟩,⟨⟨Z546,(R Z5630 u96 96),Z546,Z546⟩,(R u52 Z1830 52),(R u57 Z2939 57),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R u65 Z847 65),Z5800,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2123 121),Z3372,(R Z5205 u90 90)⟩,⟨⟨Z1184,(R Z7590 u28 28),Z1184,Z1184⟩,Z2426,Z3719,(R (R Z5346 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5351 u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1212,Z7613,Z1212,Z1212⟩,(R Z2448 u103 103),Z3738⟩,⟨⟨(R u71 Z325 71),(R Z5433 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1591,(R u52 Z2671 52),(R Z4795 u90 90)⟩,⟨⟨(R u68 Z583 68),(R Z5635 u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1902,(R u121 Z2956 121),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5817,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2136,Z3382,Z5212⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5370 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u30 Z1294 30),(R Z7760 u28 28),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u108 Z2498 108),Z3808⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5511 u96 96),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u65 Z1692 65),Z2719,(R Z4924 u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z5667 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z3045 121),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R Z969 u67 67),Z5868,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2212 u44 44),Z3445,(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5390 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1391,(R u121 Z2551 121),Z3863⟩,⟨⟨Z459,(R (R Z5591 u96 96) u100 100),Z459,Z459⟩,Z1734,Z2829,(R Z4966 u96 96)⟩,⟨⟨(R u71 Z736 71),(R Z5695 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1992 7),Z3211,(R Z5146 u84 84)⟩,⟨⟨(R u30 Z1090 30),Z7160,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u108 Z2278 108),Z3620,Z5308⟩⟩,⟨⟨⟨Z271,(R Z5406 u90 90),Z271,Z271⟩,(R u62 (R u30 Z1507 30) 62),Z2652,(R Z4308 u90 90)⟩,⟨⟨Z514,(R Z5615 u96 96),Z514,Z514⟩,Z1773,(R Z2876 u103 103),Z5040⟩,⟨⟨Z788,Z5752,Z788,Z788⟩,(R Z2080 u103 103),(R u128 (R u126 Z3293 126) 128),(R Z5194 u90 90)⟩,⟨⟨(R u71 Z1158 71),(R Z7445 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2345 u77 77) u110 110) u125 125),Z3689,(R Z5333 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5355 u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R Z7694 u28 28),Z1235,Z1235⟩,(R Z2453 u103 103),Z3758⟩,⟨⟨(R u7 Z336 7),(R Z5438 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1602 u96 96),(R u52 Z2675 52),(R Z4832 u96 96)⟩,⟨⟨(R u108 Z588 108),(R Z5641 u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,(R Z1919 u103 103),(R u121 Z2963 121),(R (R Z5085 u84 84) u90 90)⟩,⟨⟨Z882,Z5842,Z882,Z882⟩,(R (R Z2161 u46 46) u58 58),Z3390,Z5219⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5376 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),Z7824,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2509 57),Z3826⟩,⟨⟨Z387,(R Z5515 u96 96),Z387,Z387⟩,(R u65 Z1700 65),(R (R Z2743 u54 54) u61 61),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z5673 u100 100),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,Z1957,(R u121 Z3055 121),(R (R Z5126 u84 84) u96 96)⟩,⟨⟨Z1054,(R Z6936 u28 28),Z1054,Z1054⟩,(R u108 Z2221 108),Z3470,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z5394 u90 90),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,(R (R (R Z1441 u84 84) u90 90) u96 96),(R u52 Z2576 52),Z3875⟩,⟨⟨Z470,(R (R Z5595 u96 96) u100 100),Z470,Z470⟩,Z1746,Z2848,(R Z4982 u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5699 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2041,(R (R Z3234 u61 61) u64 64),(R Z5163 u84 84)⟩,⟨⟨Z1114,(R Z7250 u28 28),Z1114,Z1114⟩,(R u108 (R Z2290 u100 100) 108),Z3642,(R Z5318 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z5410 u90 90),Z290,Z290⟩,(R u62 (R u30 Z1515 30) 62),Z2658,Z4548⟩,⟨⟨Z525,(R Z5620 u96 96),Z525,Z525⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u52 Z2897 52),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R Z807 u96 96),Z5778,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u57 Z2089 57),(R u128 (R Z3315 u96 96) 128),(R Z5198 u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z7452 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2402,Z3696,(R Z5338 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5359 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1251 57),(R Z7738 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3763⟩,⟨⟨(R u7 Z343 7),(R Z5448 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1608 30),(R u52 Z2679 52),Z4850⟩,⟨⟨Z620,(R Z5646 u96 96),Z620,Z620⟩,(R Z1923 u103 103),(R u57 Z3020 57),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R Z913 u84 84),Z5855,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2171,Z3417,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5381 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1378,(R u121 Z2535 121),Z3835⟩,⟨⟨(R u65 Z415 65),(R Z5519 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1706,Z2761,(R Z4945 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5680 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z3059 121),(R (R Z5132 u84 84) u100 100)⟩,⟨⟨Z1064,(R Z6995 u28 28),Z1064,Z1064⟩,Z2226,Z3545,Z5276⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5398 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z2608 u116 116) u118 118) u122 122),Z3883⟩,⟨⟨Z481,(R Z5602 u96 96),Z481,Z481⟩,Z1758,Z2858,(R Z4986 u96 96)⟩,⟨⟨Z770,(R Z5704 u100 100),Z770,Z770⟩,Z2052,(R u128 Z3245 128),(R Z5181 u84 84)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z7322 u28 28) u77 77),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2295,Z3661,(R Z5324 u90 90)⟩⟩,⟨⟨⟨Z294,(R Z5414 u90 90),Z294,Z294⟩,(R u62 (R u30 Z1520 30) 62),(R Z2662 u116 116),(R (R Z4755 u84 84) u96 96)⟩,⟨⟨(R Z541 u67 67),(R Z5626 u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1819,Z2914,(R Z5071 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5790,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2117 121),Z3337,(R Z5202 u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z7578 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2407,Z3712,(R (R Z5343 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5366 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R Z7751 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u128 (R u108 Z2486 108) 128),Z3801⟩,⟨⟨(R u71 Z363 71),Z5502,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1663 1),(R u52 Z2683 52),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z654,(R Z5651 u96 96),Z654,Z654⟩,Z1931,(R u57 Z3030 57),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z958,Z5862,Z958,Z958⟩,Z2204,Z3427,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5386 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1386,(R u121 Z2544 121),Z3858⟩,⟨⟨(R u65 Z428 65),(R (R Z5587 u96 96) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1724,(R (R Z2770 u118 118) u125 125),(R Z4949 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5688 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1984 7),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5136 u84 84) u100 100)⟩,⟨⟨Z1075,(R Z7097 u28 28),Z1075,Z1075⟩,(R u108 Z2269 108),Z3575,Z5290⟩⟩,⟨⟨⟨Z247,(R Z5402 u90 90),Z247,Z247⟩,(R (R (R Z1496 u77 77) u94 94) u125 125),(R u52 Z2619 52),(R Z4191 u90 90)⟩,⟨⟨(R Z490 u90 90),(R Z5611 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1762 u100 100),Z2869,(R Z4990 u96 96)⟩,⟨⟨Z779,Z5715,Z779,Z779⟩,Z2071,Z3257,(R Z5186 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z7413 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2320 u46 46) u61 61),Z3671,(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5423,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1558,(R u52 Z2667 52),(R Z4785 u90 90)⟩,⟨⟨Z547,(R Z5631 u96 96),Z547,Z547⟩,Z1871,(R u57 Z2940 57),(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u65 Z849 65),Z5806,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2125 121),Z3373,(R Z5206 u90 90)⟩,⟨⟨Z1191,(R Z7591 u28 28),Z1191,Z1191⟩,Z2431,Z3722,(R (R Z5347 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5352 u90 90) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1224,Z7626,Z1224,Z1224⟩,(R Z2449 u103 103),Z3739⟩,⟨⟨(R u71 Z330 71),(R Z5434 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1592,(R u52 Z2672 52),(R Z4796 u90 90)⟩,⟨⟨(R u108 Z585 108),(R Z5636 u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,Z1903,(R u121 Z2957 121),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z859,Z5821,Z859,Z859⟩,Z2145,Z3384,Z5214⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5371 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1305 30),(R Z7767 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u128 (R u108 Z2499 108) 128),Z3809⟩,⟨⟨(R u71 Z368 71),(R Z5512 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1694 65),Z2735,(R Z4937 u90 90)⟩,⟨⟨Z689,(R Z5669 u100 100),Z689,Z689⟩,(R (R Z1950 u46 46) u54 54),(R u121 Z3046 121),(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z1023,Z5869,Z1023,Z1023⟩,(R u108 Z2216 108),Z3446,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z5391 u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,Z1392,Z2556,Z3864⟩,⟨⟨Z461,(R (R Z5592 u96 96) u100 100),Z461,Z461⟩,Z1735,Z2830,Z4977⟩,⟨⟨(R u71 Z739 71),(R Z5696 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1996 7),Z3231,(R Z5151 u84 84)⟩,⟨⟨Z1103,(R Z7175 u77 77),Z1103,Z1103⟩,(R u108 Z2281 108),Z3633,(R (R Z5314 u90 90) u96 96)⟩⟩,⟨⟨⟨Z287,(R Z5407 u90 90),Z287,Z287⟩,(R u62 (R u30 Z1509 30) 62),Z2655,(R (R Z4424 u96 96) u100 100)⟩,⟨⟨Z515,(R Z5616 u96 96),Z515,Z515⟩,Z1787,(R Z2877 u103 103),Z5046⟩,⟨⟨Z795,Z5759,Z795,Z795⟩,(R (R Z2081 u100 100) u103 103),(R u128 (R u126 Z3301 126) 128),(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R u71 Z1161 71),(R Z7446 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2346 u77 77) u110 110) u125 125),Z3690,(R Z5334 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5356 u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1239 57),(R Z7696 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2454,Z3759⟩,⟨⟨(R u7 Z337 7),(R Z5439 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1603 u96 96),(R u52 Z2676 52),(R Z4836 u96 96)⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R Z5642 u96 96),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,(R Z1920 u103 103),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z897,Z5850,Z897,Z897⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3412,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5377 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1368,Z7826,Z1368,Z1368⟩,(R u57 Z2512 57),Z3827⟩,⟨⟨(R u1 Z389 1),(R Z5516 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1701 65),(R (R Z2744 u54 54) u61 61),(R Z4942 u90 90)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5674 u100 100),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,Z1963,(R u121 Z3056 121),(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z1056,(R Z6961 u28 28),Z1056,Z1056⟩,(R u108 Z2222 108),Z3471,Z5260⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z5395 u90 90),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z2585 u54 54) u58 58),Z3880⟩,⟨⟨Z473,(R (R Z5596 u96 96) u100 100),Z473,Z473⟩,Z1755,Z2852,(R Z4983 u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5700 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2042,(R (R Z3235 u61 61) u64 64),(R Z5172 u84 84)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7252 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u108 (R Z2292 u100 100) 108),Z3644,(R Z5320 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z5411 u90 90),Z291,Z291⟩,(R u62 (R u30 Z1516 30) 62),Z2659,(R Z4733 u84 84)⟩,⟨⟨Z529,(R Z5622 u96 96),Z529,Z529⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z2902 u54 54) u64 64),(R Z5067 u84 84)⟩,⟨⟨(R Z808 u96 96),Z5784,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u57 Z2095 57),Z3321,(R Z5199 u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z7491 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2403,Z3707,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5360 u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R Z7742 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2478 u46 46) u64 64),Z3775⟩,⟨⟨(R u7 Z344 7),Z5479,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1609 30),(R u52 Z2680 52),Z4887⟩,⟨⟨Z621,(R Z5648 u96 96),Z621,Z621⟩,Z1924,(R u57 Z3021 57),(R (R Z5102 u84 84) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5856,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u108 Z2177 108),Z3422,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5382 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1379,(R u121 Z2538 121),Z3837⟩,⟨⟨(R u65 Z421 65),(R Z5520 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1712,(R (R Z2766 u118 118) u125 125),(R Z4946 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5682 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z3060 121),(R (R Z5133 u84 84) u100 100)⟩,⟨⟨Z1067,(R Z6996 u28 28),Z1067,Z1067⟩,Z2230,Z3563,Z5285⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5399 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1447,(R (R Z2611 u118 118) u122 122),Z3884⟩,⟨⟨Z484,(R Z5606 u96 96),Z484,Z484⟩,(R Z1759 u100 100),Z2862,(R Z4987 u96 96)⟩,⟨⟨Z771,(R Z5705 u100 100),Z771,Z771⟩,Z2053,(R u128 Z3246 128),(R Z5182 u84 84)⟩,⟨⟨Z1129,(R (R Z7354 u28 28) u77 77),Z1129,Z1129⟩,Z2306,Z3663,(R Z5325 u90 90)⟩⟩,⟨⟨⟨Z295,(R Z5415 u90 90),Z295,Z295⟩,Z1553,(R Z2663 u116 116),(R Z4761 u84 84)⟩,⟨⟨(R Z543 u67 67),(R Z5628 u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u52 Z1821 52),(R u128 Z2924 128),(R Z5072 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5794,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2119 121),Z3339,(R Z5203 u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z7588 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2413,Z3713,(R (R Z5344 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5367 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R Z7753 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2487 108),Z3803⟩,⟨⟨(R u71 Z364 71),Z5508,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u1 Z1666 1),(R u52 Z2684 52),(R Z4914 u84 84)⟩,⟨⟨Z657,(R Z5652 u96 96),Z657,Z657⟩,Z1937,(R u57 Z3031 57),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z961,Z5864,Z961,Z961⟩,Z2207,Z3430,(R Z5243 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5387 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1388,(R u121 Z2547 121),Z3859⟩,⟨⟨(R Z436 u77 77),(R (R Z5588 u96 96) u100 100),(R Z436 u77 77),(R Z436 u77 77)⟩,Z1726,Z2825,(R Z4950 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5691 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1986 7),(R u128 (R u108 Z3103 108) 128),(R (R Z5137 u84 84) u100 100)⟩,⟨⟨Z1076,(R Z7130 u28 28),Z1076,Z1076⟩,(R u108 Z2271 108),Z3579,Z5296⟩⟩,⟨⟨⟨Z268,(R Z5403 u90 90),Z268,Z268⟩,(R (R (R Z1497 u77 77) u94 94) u125 125),(R u52 Z2620 52),(R Z4297 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5612 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1763,(R Z2872 u103 103),(R Z4997 u100 100)⟩,⟨⟨Z780,Z5736,Z780,Z780⟩,Z2072,(R Z3263 u125 125),(R Z5190 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z7434 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2332,Z3672,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5424,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1560,(R u52 Z2668 52),(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R u108 Z579 108),(R Z5632 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1879,(R u57 Z2945 57),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),Z5808,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2126 121),Z3375,(R Z5207 u90 90)⟩,⟨⟨Z1197,(R Z7592 u28 28),Z1197,Z1197⟩,Z2439,Z3733,(R (R Z5348 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5353 u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z7649 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2451 u103 103),Z3754⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R Z5435 u96 96),(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,Z1595,(R u52 Z2673 52),(R Z4797 u90 90)⟩,⟨⟨(R u68 Z586 68),(R Z5638 u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1905,(R u121 Z2961 121),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z864,Z5827,Z864,Z864⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3385,Z5215⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5373 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7803,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u128 Z2500 128),Z3823⟩,⟨⟨(R u71 Z369 71),(R Z5513 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1695 65),(R (R Z2740 u54 54) u61 61),(R Z4938 u90 90)⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5670 u100 100),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,Z1951,(R u121 Z3047 121),(R (R Z5124 u84 84) u96 96)⟩,⟨⟨Z1051,Z5871,Z1051,Z1051⟩,(R u108 Z2217 108),Z3449,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R Z5392 u90 90),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,Z1393,Z2560,Z3866⟩,⟨⟨Z462,(R (R Z5593 u96 96) u100 100),Z462,Z462⟩,Z1743,Z2832,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5697 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1997 7),(R (R Z3232 u61 61) u64 64),(R Z5152 u84 84)⟩,⟨⟨Z1105,Z7189,Z1105,Z1105⟩,(R u108 Z2284 108),Z3635,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5408 u90 90),Z288,Z288⟩,(R u62 (R u30 Z1510 30) 62),Z2656,(R Z4436 u96 96)⟩,⟨⟨Z520,(R Z5617 u96 96),Z520,Z520⟩,Z1788,Z2878,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z797,Z5774,Z797,Z797⟩,Z2083,(R u128 (R u126 Z3302 126) 128),(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u71 Z1163 71),(R Z7448 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2347 u77 77) u125 125),Z3691,(R Z5336 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5357 u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1244 57),Z7724,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2463,Z3760⟩,⟨⟨(R u7 Z338 7),(R Z5440 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1604 u96 96),(R u52 Z2677 52),(R Z4843 u100 100)⟩,⟨⟨(R u108 Z591 108),(R Z5644 u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,(R Z1921 u103 103),Z3018,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z909,Z5852,Z909,Z909⟩,(R u108 Z2164 108),Z3413,(R (R Z5235 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5378 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1369,Z7834,Z1369,Z1369⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨(R u1 Z392 1),(R Z5517 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1703 65),(R Z2745 u61 61),(R Z4943 u90 90)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5677 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1971 u110 110) u118 118),(R u121 Z3057 121),(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z1058,(R Z6993 u28 28),Z1058,Z1058⟩,(R u108 Z2223 108),Z3472,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5396 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1443 u90 90) u96 96),Z2596,Z3881⟩,⟨⟨Z477,(R (R Z5597 u96 96) u100 100),Z477,Z477⟩,Z1756,Z2855,(R Z4984 u96 96)⟩,⟨⟨(R Z754 u77 77),(R Z5701 u100 100),(R Z754 u77 77),(R Z754 u77 77)⟩,Z2044,(R u128 Z3242 128),(R Z5178 u84 84)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7254 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u108 (R Z2293 u100 100) 108),Z3645,(R Z5321 u90 90)⟩⟩,⟨⟨⟨Z292,(R Z5412 u90 90),Z292,Z292⟩,(R u62 (R u30 Z1518 30) 62),(R Z2660 u116 116),Z4749⟩,⟨⟨Z535,(R Z5623 u96 96),Z535,Z535⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u128 Z2912 128),(R Z5068 u84 84)⟩,⟨⟨(R Z809 u96 96),Z5786,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u121 Z2112 121),Z3323,(R Z5200 u90 90)⟩,⟨⟨(R u71 Z1171 71),(R Z7528 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2404,Z3708,(R (R Z5341 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5361 u90 90) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),(R Z7743 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3778⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z5480,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,Z1614,(R u52 Z2681 52),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z652,(R Z5649 u96 96),Z652,Z652⟩,Z1925,(R u57 Z3022 57),(R Z5111 u84 84)⟩,⟨⟨Z926,Z5860,Z926,Z926⟩,(R (R Z2187 u110 110) u122 122),Z3424,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5383 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1381,(R u121 Z2541 121),Z3840⟩,⟨⟨(R u65 Z422 65),(R Z5527 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1720,(R (R Z2767 u118 118) u125 125),(R Z4947 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5686 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1976 u110 110) u118 118),Z3069,(R (R Z5134 u84 84) u100 100)⟩,⟨⟨Z1070,Z7028,Z1070,Z1070⟩,Z2233,Z3564,Z5286⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5400 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1484,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3885⟩,⟨⟨(R Z487 u90 90),(R Z5609 u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1760 u100 100),Z2864,(R Z4988 u96 96)⟩,⟨⟨Z774,(R Z5706 u100 100),Z774,Z774⟩,Z2054,(R u128 Z3247 128),(R Z5184 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7357 u28 28) u77 77),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z3665,(R Z5326 u90 90)⟩⟩,⟨⟨⟨Z296,(R Z5416 u90 90),Z296,Z296⟩,Z1554,(R Z2664 u116 116),(R Z4768 u90 90)⟩,⟨⟨(R Z545 u67 67),(R Z5629 u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u52 Z1824 52),(R (R Z2927 u116 116) u118 118),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5796,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2121 121),Z3341,(R Z5204 u90 90)⟩,⟨⟨Z1182,(R Z7589 u28 28),Z1182,Z1182⟩,Z2423,Z3716,(R (R Z5345 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5368 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),(R Z7754 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u128 Z2490 128),Z3805⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5509 u96 96) u100 100),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R u1 Z1672 1),(R u52 Z2685 52),(R Z4916 u84 84)⟩,⟨⟨(R u30 Z658 30),(R Z5657 u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3032 57),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5866,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2209,Z3441,(R Z5244 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5388 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1389,(R u121 Z2548 121),Z3860⟩,⟨⟨Z440,(R (R Z5589 u96 96) u100 100),Z440,Z440⟩,Z1729,Z2826,(R Z4951 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5692 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1987 7),(R u108 Z3107 108),(R Z5138 u84 84)⟩,⟨⟨Z1079,(R Z7132 u28 28),Z1079,Z1079⟩,(R u108 Z2272 108),Z3613,Z5300⟩⟩,⟨⟨⟨Z269,(R Z5404 u90 90),Z269,Z269⟩,(R (R (R Z1498 u77 77) u94 94) u125 125),(R u52 Z2623 52),(R Z4299 u90 90)⟩,⟨⟨Z493,(R Z5613 u96 96),Z493,Z493⟩,(R Z1764 u100 100),(R Z2874 u103 103),(R Z5000 u100 100)⟩,⟨⟨Z782,Z5741,Z782,Z782⟩,(R (R Z2077 u100 100) u103 103),(R u128 (R u126 Z3291 126) 128),(R Z5192 u84 84)⟩,⟨⟨(R u7 Z1146 7),Z7436,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2342 u110 110) u125 125),Z3675,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5431 u96 96) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1566,(R u52 Z2669 52),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z5633 u96 96),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,Z1893,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5814,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2128 121),Z3376,(R Z5209 u96 96)⟩,⟨⟨Z1200,(R Z7594 u28 28),Z1200,Z1200⟩,Z2440,Z3735,(R (R Z5349 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19161 ok19161)
