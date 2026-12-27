import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 125354795368476) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140365) (lf 1116992771199778870) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742797) (lf 8191102041038283653128) (lf 7315742797) (lf 7315742797))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 8486457142587358347328) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 6272586621870053474326) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 136353133035596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 8412670172889455689804) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 828759098794573850) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 1116978477548142616) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9150485875051465343020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 9150593986731289870426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8191291208715307974694) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 116557561364504) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8264979100320919928860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 9150449853951027707962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 7453376393276635529224) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1080958477897957420) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607889) (lf 12214517814) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 8855491103254022799424) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7453223278585886048278) (lf 2023655) (lf 2023655))) (node (node (lf 116558702723204) (lf 1117004867103031372) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576148511) (lf 123159932829786) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304989) (lf 8412724216084984234060) (lf 15101304989) (lf 15101304989)) (node (lf 3326235) (lf 7305658338692754096160) (lf 3326235) (lf 3326235))) (node (node (lf 999887088878043286) (lf 954857684640038936) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 927851487757353094) (lf 8412697176895033917484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449927751) (lf 9150639028225121796196) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 936856486981271620) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122437) (lf 981870490002604060) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 8633977032190565351452) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8855392020763685584954) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 5903651734897633214476) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 1053942377691824182) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 8634031099575349706824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1941725) (lf 909828289865531414) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 131956831289446) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070879) (lf 1117009263874195540) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 999900283084193824) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 981894675969933336) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 7379535399074901999670) (lf 13490512069) (lf 13490512069)) (node (lf 8121016421) (lf 909809596355919894) (lf 8121016421) (lf 8121016421)) (lf 3514795))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9150539909450900865052) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 9150666026733141884986) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919390896) (lf 7453232280287582666764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473609) (lf 900825487650652224) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 13422477384) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 8634085142770878251080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 720660606935629850) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1026943869671735392) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 8855274919476792344620) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 9150639019429028773972) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 7453367401470543560740) (lf 3359035) (lf 3359035))) (node (node (lf 15235063971) (lf 1117015860944044056) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 918834385313693750) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609002) (lf 7231799291609604079624) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 136349911810076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 8634085132875273601078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194605) (lf 7305703361494888349704) (lf 7584194605) (lf 7584194605))) (node (node (lf 1400971) (lf 837764098019508268) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906966728) (lf 1080969471202082880) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958565) (lf 7453178242589612261398) (lf 958565) (lf 958565))) (node (node (lf 1466515) (lf 1117002667811340360) (lf 1466515) (lf 1466515)) (node (lf 12550815898) (lf 125358553464916) (lf 12550815898) (lf 12550815898)) (node (lf 6510321749) (lf 9150539935839179931724) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 12885426200) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 8633995055385167888428) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778560549) (lf 8634112174264247173210) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 909820588183765034) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 10470088732) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 7379562406379015110684) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 8265042167208377647162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 7674755336560062316552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 900819990092513334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320592) (lf 128655075131446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879364) (lf 918844280918343752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 7453232285785140805654) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517438318590189256710) (lf 981901276328181844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732412989545260630046) (lf 131956025983066) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265136760400524181660) (lf 8486529206778466173004) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490077) (lf 8781397864592202580000) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732825) (lf 1116987273641295896) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177349128326) (lf 9150593961442522431532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 9150666050922397696102) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 909835981346619454) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1080949681804935196) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 918820091662532636) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198023) (lf 8265123232001670463546) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 828747003226963980) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433735) (lf 864793392365174842) (lf 1433735) (lf 1433735)) (node (lf 12416606373) (lf 112163071557696) (lf 12416606373) (lf 12416606373)) (node (lf 16711852233) (lf 1008916274136924232) (lf 16711852233) (lf 16711852233)) (node (lf 2015470) (lf 7305793441184017317910) (lf 2015470) (lf 2015470))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277955) (lf 136355548954736) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348688) (lf 9150566961834990714964) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 8191237162221244547104) (lf 3244331) (lf 3244331))) (node (node (lf 1008894837821505680) (lf 1080973869248479256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512009) (lf 8043645207327418089526) (lf 13490512009) (lf 13490512009)) (node (lf 8121016393) (lf 101165808132128) (lf 8121016393) (lf 8121016393)) (lf 3506533))) (node (node (node (lf 79791760533807327459983364) (lf 14630871130) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 8412697168098940895260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 8486403099391829803072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007735) (lf 7453250294686092181516) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 105562176667712) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 126457259802696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 8634103157169387765832) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 828752501724708890) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 1080987065200279648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342723) (lf 8486367059599694495788) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 1080983764853276758) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453250308979743342630) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 1117021358502264856) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 8486421108292781178934) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245291) (lf 6125039683181291503624) (lf 131407546245291) (lf 131407546245291)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9150620988537844842550) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177963) (lf 891813890416492552) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957888517) (lf 954857688331354156) (lf 24740957888517) (lf 24740957888517)) (node (lf 11215908654132681342992) (lf 128654404042796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906933904) (lf 9150566950839874437184) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147479) (lf 828750302432985110) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 136353669906516) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 1080976068271849548) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 7674755346455666966554) (lf 3424537) (lf 3424537))) (node (node (lf 6375596055) (lf 704536) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 8412670155297269645356) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 9150666044325327929434) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 8191264189316566958122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9150449837458353291292) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 8855337977568157040698) (lf 5436465223) (lf 5436465223)) (node (lf 16175194347) (lf 6051207673089068548108) (lf 16175194347) (lf 16175194347))) (node (node (lf 385041) (lf 954863185889493046) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 109963645616186) (lf 3959873587) (lf 3959873587)) (node (lf 14832804051) (lf 8633995070778330677320) (lf 14832804051) (lf 14832804051)) (node (lf 1007707) (lf 7305676347593705472022) (lf 1007707) (lf 1007707))) (node (node (lf 100066162565254) (lf 1026937272601968724) (lf 100066162565254) (lf 100066162565254)) (node (lf 1441187619047702576) (lf 128657893703776) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690001999) (lf 8634112166567665778764) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 8191120068630932701216) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293657) (lf 1053944574500093976) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 9150611975841031946284) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 909801899371872264) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 7674737355146901635140) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 8486421093999130017820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 8634085135074296856634) (lf 16040714439) (lf 16040714439)) (node (lf 7583965233) (lf 828750301761896460) (lf 7583965233) (lf 7583965233))) (node (node (lf 1695919) (lf 954865384912748602) (lf 1695919) (lf 1695919)) (node (lf 12349489316) (lf 123158187999296) (lf 12349489316) (lf 12349489316)) (node (lf 16644833492) (lf 8265123239698251857992) (lf 16644833492) (lf 16644833492)) (node (lf 3187075) (lf 7453376400973216923670) (lf 3187075) (lf 3187075))) (node (node (lf 120407194820755) (lf 1008926172627337306) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 8412535047308448284716) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 9150593983432754987092) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 8191264183819008819232) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1117004865827602456) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 8043681236124437119030) (lf 14027399305) (lf 14027399305)) (node (lf 8121098313) (lf 101166881873968) (lf 8121098313) (lf 8121098313)) (lf 3441003))) (node (node (node (lf 79174032212100) (lf 15301959780) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 8855446047466539712540) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 7822338327135587500096) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007699) (lf 909828289194442764) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 1080969473014235200) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 116561923440716) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 8855473093253559795784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7305658335394219212826) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1080989264223535204) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 7822320301741961707564) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 1080989262411497558) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 909818389160509478) (lf 3277119) (lf 3277119))) (node (node (lf 1315075282931302404) (lf 102265050841116) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8634058124478159274122) (lf 8412670160794827784246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7453205256490795139080) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 102263909990424) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 9150404801462079504412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301325) (lf 7379562422871689527354) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 909801896486092808) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 105565330604086) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 8855464081656258527296) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575))) (node (node (lf 1745043) (lf 1035940073541779532) (lf 1745043) (lf 1745043)) (node (lf 4362575901) (lf 15435874390) (lf 4362575901) (lf 4362575901)) (node (lf 14832853197) (lf 8486484170782192386124) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 7453223284083444187168) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 15435874328) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 1026915279752052780) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909249589412) (lf 8634112179761805312100) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375445) (lf 107764488110142) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 900805696709787676) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 8043681221830785957916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 8855355991966666555450) (lf 6375989323) (lf 6375989323)) (node (lf 16175194287) (lf 7231799293808627335180) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 119859250413626) (lf 1532083) (lf 1532083)) (node (lf 1810645) (lf 8043735289215570313288) (lf 1810645) (lf 1810645)) (node (lf 1007677) (lf 7453277321781414592534) (lf 1007677) (lf 1007677))) (node (node (lf 153933305790472) (lf 1053958870366240852) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115288670369) (lf 128658162139236) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195679) (lf 9150666036628746534988) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 101165807681568) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 1053947873035026456) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 8855491092258906521644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 720658411603361814) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 9150611983537613340730) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 8191075021639542636556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 131954281152576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8855419050058031251528) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 8191264178321450680342) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 1053962168901124186) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 7084387488397454164012) (lf 15235375299) (lf 15235375299)) (node (lf 15101321377) (lf 9150611997831264501844) (lf 15101321377) (lf 15101321377)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 1117009263874179096) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 8633977046484216512566) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173291) (lf 5903633718300100444168) (lf 59930565173291) (lf 59930565173291)) (lf 3457393))) (node (node (node (lf 109960827576454) (lf 16107044871) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 9150638988642703196188) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579145) (lf 9150503900445091135552) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 109960223178824) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 9150666034429723279432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 828755800259641370) (lf 3293453) (lf 3293453))) (node (node (lf 14832378013) (lf 1117021359777448042) (lf 14832378013) (lf 14832378013)) (node (lf 125908377215173) (lf 8412616112101741101100) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 1080992560946430038) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8191246172719034187814) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710789) (lf 9150539923744552026166) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071985919098699946) (lf 7231871349203642138632) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 126454307012636) (lf 15369281669) (lf 15369281669)) (node (lf 59928551661581) (lf 8634058111277509328950) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 8781397851398063046664) (lf 7315742765) (lf 7315742765))) (node (node (lf 614411) (lf 16644137080) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 112161729380396) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 9150539929242110165056) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1026930675532202056) (lf 5570256915) (lf 5570256915)) (node (lf 94905178115550791936065562) (lf 14227783764) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 8486457149184428113996) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7453277323980437848090) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 11543085080) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 7822338316140471222316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8634103167064992415834) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 792726997066711082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 119856096296984) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 8412553052910864777244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 7822320309438543102010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 7674737322161552801800) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 123157516910646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 9150639008433912496192) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 116557292945492) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 125358956118106) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 8486511192379956658252) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 7453232291282698944544) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1026915279751708696) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8634058105779951190060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9150666049822886068324) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 999907981276201030) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 8855337961075482624028) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 9150539925943575281722) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 6051225687487578062860) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 1080963975187660854) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 8855392028460266979400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1933532) (lf 936849887629803542) (lf 1933532) (lf 1933532))) (node (node (lf 85232590831888008332066826) (lf 119855827861590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 8265123246295321624660) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 909815090625626144) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 1008916274136809496) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514274869385) (lf 8412553067204515938358) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913040457) (lf 765696606900404250) (lf 6913040457) (lf 6913040457)) (lf 3539297))) (node (node (node (lf 1630343) (lf 14228217940) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1080949679992782876) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 7822320312737077985344) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124760752) (lf 8191102043237306908684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957257) (lf 918839886428602432) (lf 5435957257) (lf 5435957257)) (node (lf 828762948696850582) (lf 119860189937736) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 8855446071655795523656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7453205266386399789082) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 9150422824656682041388) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101206689) (lf 9150666041026793046100) (lf 15101206689) (lf 15101206689)) (node (lf 3391803) (lf 7674728330355460833316) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 1080989262411497496) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 8043699250522946633782) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261412394) (lf 7305586267904576503816) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 100064886702087) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 6862963500321660567580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 8855446061760190873654) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 7453277314084833198088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 864785695783780396) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 1116998268757917760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 6125039690877872898070) (lf 958549) (lf 958549))) (node (node (lf 1728659) (lf 954875280248963148) (lf 1728659) (lf 1728659)) (node (lf 12550750362) (lf 126458065109076) (lf 12550750362) (lf 12550750362)) (node (lf 6510321741) (lf 981896874993303628) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 909811792090742810) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 13422362648) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 9150621008329054142554) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 7453367404769078444074) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 10470121500) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 8412580074508629049372) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898083468) (lf 8412616119798322495546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929839) (lf 8191264170624869285896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980976582794) (lf 918834388602028086) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564880016) (lf 131953610063926) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1531287651155091538) (lf 8043699260418551283784) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130745) (lf 7674593214670058078230) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 1008922873824018516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 8634103159368411021388) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 765699901744300064) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777241) (lf 900819985864507416) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 8486529189186280128556) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 9150666053121420951658) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 936859778536783934) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 8043699236229295472668) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 8412697184591615311930) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 7453178237092054122508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 900822189115768890) (lf 1695879) (lf 1695879)) (node (lf 1515699) (lf 116561118134336) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 1026930672914841672) (lf 16711950537) (lf 16711950537)) (node (lf 2015454) (lf 7453367393773962166294) (lf 2015454) (lf 2015454))) (node (node (lf 102814874558611) (lf 131950455947350) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 7379517379178834346028) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348640) (lf 8412724220483030745172) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260715) (lf 7453376406470775062560) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079196) (lf 1117002666804314136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027399365) (lf 8412580088802280210486) (lf 14027399365) (lf 14027399365)) (node (lf 8121098341) (lf 101165808181280) (lf 8121098341) (lf 8121098341)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 9150566931048665137180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 8633977051981774651456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 792710504392294412) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 981890280943468608) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685179542) (lf 128656283091016) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610379350171) (lf 8855464086054305038408) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 7453223280784909303834) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020038606860) (lf 1117015862219309152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853827) (lf 8855301941074556616748) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 1117012562409111638) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 7453277330577507614758) (lf 3162431) (lf 3162431))) (node (node (lf 15235113123) (lf 1117024657037197336) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 8855355989767643299894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 720650711330979848) (lf 131407411962059) (lf 131407411962059)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 1138712) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 9150359765465805717532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 8855491097756464660534) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726117) (lf 909828288926007304) (lf 15906726117) (lf 15906726117))) (node (node (lf 42334217805837) (lf 94567328825388) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 131952938975276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609772716176) (lf 9150593972437638709312) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147447) (lf 720658407912374294) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1008918476045942860) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 14630469718) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 1117004865827684428) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 8191264180520473935898) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 14630469656) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 8486457131592242069548) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497435301) (lf 9150612004428334268512) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 8781559999676346351658) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 7527172387765978988572) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 9150485882748046737466) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 6272568601973985820684) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647185) (lf 100064618528822) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 112162668904506) (lf 3959840803) (lf 3959840803)) (node (lf 1745107) (lf 8855355999663247949896) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 7453250300183650320406) (lf 1007675) (lf 1007675))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 131956428636256) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690001951) (lf 8855473095452583051340) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 7231916398394055458848) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293649) (lf 1116994970222805016) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 8634112148975479734316) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 909801899774525448) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 8191246189211708604484) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 12483387450) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 8855355975473992138780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 9150593969139103825978) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510795824) (lf 7231844329804901122060) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574581133446) (lf 102263641784378) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 16644735176) (lf 8412697192288196706376) (lf 16644735176) (lf 16644735176)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 1026940571136852058) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 8633895976193365557292) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 8486529211176512684116) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 7453232293481722200100) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 1026937269984591896) (lf 2885984291) (lf 2885984291)) (node (lf 936859236700815496) (lf 8265042165009354391606) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621361844068057160) (lf 6124949611188743929864) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3457387))) (node (node (node (lf 900799099506311300) (lf 15436144742) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 9150593952646429409308) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 8043699256020504772672) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 1116998270033264704) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184567) (lf 13690912844) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 9150620998433449492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 1117018061242564708) (lf 10537361549) (lf 10537361549)) (node (lf 117111747322053) (lf 900814489246040108) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 1117018059967332438) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7453367402570055188518) (lf 3309887) (lf 3309887))) (node (node (lf 10773348923200854310916) (lf 105563585773596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 8486457137089800208438) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 7674566185375712411656) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 109960223064088) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 7084387479601361141788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 8412580091001303466042) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7305793433487435923464) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293082253) (lf 1035922481624170540) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 109963377180726) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 1286277) (lf 1053954472319729740) (lf 1286277) (lf 1286277)) (node (lf 4094009373) (lf 15704342614) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 8634058123372137234508) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 6272640670563140157472) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 15704342552) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1053936877918928940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 8855473108646722584676) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391829) (lf 111063023042622) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 918820095219302428) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 8265042150715703230492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 9150503897146556252218) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 7305586270103599759372) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 1745093) (lf 8265096218100487585864) (lf 1745093) (lf 1745093)) (node (lf 893021) (lf 101165136592918) (lf 893021) (lf 893021))) (node (node (lf 153933775577096) (lf 1080980467862077524) (lf 153933775577096) (lf 153933775577096)) (node (lf 12953518256) (lf 131956697071716) (lf 12953518256) (lf 12953518256)) (node (lf 15101321423) (lf 1026937269984608340) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 882806692772347936) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 1116998268757737496) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899512329) (lf 9150638997438796218412) (lf 4899512329) (lf 4899512329)) (node (lf 1108012517094375590) (lf 720658412006014998) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408225))) (node (node (node (lf 581639) (lf 13422911560) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 8412670146501176623132) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 8634112156672061128762) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057660081) (lf 738667308863750156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1026922978950807610) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 9150566955237920948296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8781559988681230073878) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1080983766665396314) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8338874188302428700867) (lf 7379535393577343860780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 8634112170965712289876) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 792723698531827748) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 136347495612440) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8855337975369133785142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 6124994647185017716744) (lf 59930564976683) (lf 59930564976683)) (lf 3482023))) (node (node (node (lf 1138699) (lf 16107233392) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 954868679890862144) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 7674755338759085572108) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 981894678989979720) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 954875276960628812) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 765696603209416730) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 10469212184) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571875973) (lf 8486403088396713525292) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 1117021358502264918) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7674755353052736733222) (lf 3440961) (lf 3440961))) (node (node (lf 15369281699) (lf 10469687324) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1026920777310191670) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 128653330300956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 8855419040162426601526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 7305676339897124077576) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155211) (lf 819749699241558060) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 116559775957036) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 981890277923536960) (lf 132505178546321) (lf 132505178546321)) (node (lf 135255098540210) (lf 693636810148102166) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237139) (lf 1080973870792310856) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 119860995244116) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 8634031101774372962380) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 882806692369694746) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 12214255640) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 8412634126500250615852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806341) (lf 8855464095949909688410) (lf 6778806341) (lf 6778806341)) (node (lf 3227975) (lf 7453277332776530870314) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 125353654517784) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 900822185827434554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 8191246156226359771144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6346382602072256233604) (lf 837769595577647158) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880044) (lf 125356540198966) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569875) (lf 9150666030031676768320) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7231871356900223533078) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 116557561380948) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732417495893935505438) (lf 126458467762266) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 8855446073854818779212) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 7674593220167616217120) (lf 3391773) (lf 3391773))) (node (node (lf 35736342749209) (lf 1053936877918584856) (lf 35736342749209) (lf 35736342749209)) (node (lf 1035937878814244998) (lf 8855419034664868462636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 8855491124144743727206) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 936859785516154954) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 9150485866255372320796) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966989007) (lf 1080966172667199546) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 6272586616372495335436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695883) (lf 1080963975456096310) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 15101239497) (lf 9150539933640156676168) (lf 15101239497) (lf 15101239497)) (node (lf 16577847519) (lf 999900282413105174) (lf 16577847519) (lf 16577847519))) (node (node (lf 85232590957989897477251082) (lf 119856096297046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8412697198885266473044) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7305793446681575456800) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454609) (lf 1026930672914726936) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399367) (lf 8633913996089433210934) (lf 14027399367) (lf 14027399367)) (node (lf 8121098343) (lf 792721503199559712) (lf 8121098343) (lf 8121098343)) (lf 3424613))) (node (node (node (lf 1122313) (lf 1106006) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1116978477548617756) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 8043681241621995257920) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506990543024) (lf 828755799320117260) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288604689) (lf 954868683179196480) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685277862) (lf 123158724870216) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584816600607743361050) (lf 9150593976835685220424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 6272631660065350516762) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477275) (lf 1035951068926492768) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 1035947767908483158) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473723) (lf 7453376408669798318116) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 1117018059967332376) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 8265060179407863906358) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 7453160220494521352200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 116557292929035) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 8486529194683838267446) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 101164197068808) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 900814492534374444) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 125355869110316) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855378520966094717072) (lf 8412697187890150195264) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 6272613643467817746454) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 954875280517398604) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 128657088397396) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321693) (lf 1008918473160179788) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 7453367395972985421850) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 13690830872) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 9150503889449974857772) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307497681093) (lf 8855491117547673960538) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457357) (lf 7453376411968333201450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 8633941003393546321948) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 8486403096093294919738) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8781559980984648679432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 918834388870463542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564863632) (lf 136351656640566) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531287650685304900) (lf 8265060189303468556360) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712122552) (lf 8191102048734865047574) (lf 16712122552) (lf 16712122552))) (node (node (lf 86871553228934) (lf 1008922874092453972) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356260897) (lf 125359358771296) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332690034775) (lf 8855464088253328293964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 7305676353091263610912) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 1116992771199516696) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 8634103141776224976940) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 675614718748180488) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 999910174259494974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1351813) (lf 11543863340) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 8265060165114212745244) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 8634058113476532584506) (lf 16040714443) (lf 16040714443)) (node (lf 7584194641) (lf 6125039685380314759180) (lf 7584194641) (lf 7584194641))) (node (node (lf 1433759) (lf 900822189384204346) (lf 1433759) (lf 1433759)) (node (lf 1466533) (lf 12885606464) (lf 1466533) (lf 1466533)) (node (lf 136354475966664) (lf 1053952271081717832) (lf 136354475966664) (lf 136354475966664)) (node (lf 1949918) (lf 7674728322658879438870) (lf 1949918) (lf 1949918))) (node (node (lf 120407060603027) (lf 131950724382806) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 7822239236948668891180) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 8486511196778003169364) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 7674737335355692335136) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453079184) (lf 1026932871938015256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455598217) (lf 9150449851752004452406) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584129097) (lf 891800695001890848) (lf 7584129097) (lf 7584129097)) (lf 3359083))) (node (node (node (lf 9740205143286557491204) (lf 15033524320) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 8412724189696705167388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 8855337980866691924032) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 7453277316283856453644) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 10805715085) (lf 10805715085)) (node (lf 1107986125593821334) (lf 131954818023496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 9150611991234194735176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 6272640667264605274138) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020239958028) (lf 1035953267949748324) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907571876035) (lf 9150449846254446313516) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 1117015860944044118) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 882806693175001126) (lf 3211583) (lf 3211583))) (node (node (lf 8338730055520019054755) (lf 94568469331996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 9150503894947532996662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 7231844327605877866504) (lf 131407411962027) (lf 131407411962027)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 94567328481304) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 7379517370382741323804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 9150639002936354357302) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 936849886690279432) (lf 15906726093) (lf 15906726093))) (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 136350985551916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7305631311597431685142) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1026932874287022156) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 15033172054) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 8265123241897275113548) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 8781559990880253329434) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 15033171992) (lf 10805829787) (lf 10805829787)) (node (lf 47834057990211) (lf 8634031084182186917932) (lf 47834057990211) (lf 47834057990211)) (node (lf 129757741859012) (lf 9150639026026098540640) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244369) (lf 909823886718648368) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 864776899690758172) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 7822320292945868685340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 8412634134196832010298) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 6493929530858903093260) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370723245044590002182) (lf 981884783385329718) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (node (lf 121510330785989) (lf 9150503904843137646664) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007725) (lf 828759098526138390) (lf 1007725) (lf 1007725))) (node (node (lf 18143619768329) (lf 1035944471856726100) (lf 18143619768329) (lf 18143619768329)) (node (lf 11806208975238779502624) (lf 136354475212896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 52232909938767) (lf 8855491109851092566092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 7305703374689027883040) (lf 3195173) (lf 3195173))) (node (node (lf 87045020344130017658339344) (lf 954868679756480536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528713) (lf 8855473077860397006892) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846534) (lf 720652914045222924) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 8191291225207982391364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (node (lf 90673421238059478307602444) (lf 9150503880653881835548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 8634103149472806371386) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 7305631306099873546252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 102263910219834) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 126456722931776) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644833480) (lf 8486484168583169130568) (lf 16644833480) (lf 16644833480)) (node (lf 3227907) (lf 8781541974282720559126) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 8855256905078282829868) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 8634103163766457532500) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 765702100767555620) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 1053958868151468056) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8412616117599299239990) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 15436177510) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 9150611967044938924060) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595529) (lf 8412634137495366893632) (lf 132505178595529) (lf 132505178595529)) (node (lf 811059) (lf 909804095509348364) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 918844284206678088) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 119860458373196) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 8855491107652069310536) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 8191102050933888303130) (lf 3244301) (lf 3244301))) (node (node (lf 14832345243) (lf 1080990363735162982) (lf 14832345243) (lf 14832345243)) (node (lf 125907840344261) (lf 8043681230626878980140) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 1080990361923141718) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069256880132) (lf 109961632350236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921925) (lf 8634031089679745056822) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 7453223270889304653832) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 112159514787864) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7379535384781250838556) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 8486367067296275890234) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 7674728314962298044424) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479126669) (lf 1053936879865249836) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 112162400469046) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 8855473088855513284672) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1745053) (lf 1080976069815566412) (lf 1745053) (lf 1745053)) (node (lf 35738356244535) (lf 16107044950) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 8855419052257054507084) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 6494001599448057430048) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 16107044888) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1080958476085805100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741613220) (lf 9150621013826612281444) (lf 129757741613220) (lf 129757741613220)) (node (lf 3424597) (lf 891820490707484740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 8412616103305648078876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 8412670162993851039802) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 7453160222693544607756) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 125356808634426) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8412670170690432434248) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 882806692101259286) (lf 761917) (lf 761917))) (node (node (lf 1269787) (lf 1080980468130512980) (lf 1269787) (lf 1269787)) (node (lf 12953518240) (lf 136354743648356) (lf 12953518240) (lf 12953518240)) (node (lf 15101321375) (lf 1053958868151484500) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 891813892027105312) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 918844280247222296) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416009) (lf 9150666019036560490540) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720617126) (lf 101165137092630) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440993))) (node (node (node (lf 1122439) (lf 13691314252) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 8486457122796149047324) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 8855491099955487916090) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990160) (lf 7453223273088327909388) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5435957261) (lf 1053944576715079738) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 112163608428616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8412724213885960978504) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 1117012563415990362) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8412553061706957799468) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9150621005030519259220) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 909817289648881700) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 1053962166686400536) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 9150485880549023481910) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 106507) (lf 16107044875) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 102266124582956) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 8043735284817523802176) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 8781559983183671934988) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 981894679258415176) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 128656551526476) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8043735291414593568844) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 14832345229) (lf 900805692213133336) (lf 14832345229) (lf 14832345229)) (node (lf 125908377247941) (lf 8633977040986658373676) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 1117024657037197398) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 8191264187117543702566) (lf 3506497) (lf 3506497))) (node (node (lf 11611185285) (lf 119857237147676) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162629) (lf 1035927976699150390) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194667) (lf 7453232278088559411208) (lf 7584194667) (lf 7584194667)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 131951865233436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939107644646129676) (lf 9150566945342316298294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 7453250292487068925960) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269899) (lf 819749699509993516) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 1026926274868330560) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 7305604289999667413014) (lf 991349) (lf 991349))) (node (node (lf 1269907) (lf 1080973871060746312) (lf 1269907) (lf 1269907)) (node (lf 12550815914) (lf 123159530176596) (lf 12550815914) (lf 12550815914)) (node (lf 6241869853) (lf 8855392030659290234956) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 909828290133966874) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 12482723864) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 8486421102795223040044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 9150612001129799385178) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 909828291207708714) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 128652189450264) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 8043681238323460374586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 864791193073483830) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 126456051843126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 981901281160872082) (lf 7822338331533634011208) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 7305658333195195957270) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 981901276059746388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 128657491050586) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832738461) (lf 9150593979034708475980) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 8191102054232423186464) (lf 3440925) (lf 3440925))) (node (node (lf 53328528793625) (lf 1080958476085461016) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035941177416278150) (lf 9150566939844758159404) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029808136231) (lf 9150639029324633423974) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 909834881834975294) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155205) (lf 1053928084040663068) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1116994970223034426) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 1116992772206690358) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 109964048269376) (lf 12550824083) (lf 12550824083)) (node (lf 16711950549) (lf 981894675970048072) (lf 16711950549) (lf 16711950549)) (node (lf 16510730462) (lf 909809593067487254) (lf 16510730462) (lf 16510730462))) (node (node (lf 85232590957989897410068490) (lf 123154362794070) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 136355146301546) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 8634058127770183745620) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7674728328156437577760) (lf 3195179) (lf 3195179))) (node (node (lf 864779649745649808) (lf 1053952271081603096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584145481) (lf 792721503602212896) (lf 7584145481) (lf 7584145481)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 14630838362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 8265123215508996046876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 8412616123096857378880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 765688906628022284) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 954868683447631936) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675685277846) (lf 125357748158536) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610379350227) (lf 8486529204579442917448) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 6493992588950267789338) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239958042) (lf 1053965467436007520) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 55531042086981) (lf 8412580083304722071596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1053962166686400598) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 8191246171619522560036) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 1117019159478976536) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 8412634131997808754742) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245323) (lf 7453178234893030866952) (lf 131407546245323) (lf 131407546245323)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 85771235328024) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 7379472334386467536924) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 9150611981338590085174) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 882806691161735176) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957921293) (lf 918828891312324652) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 126455380754476) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 8634058116775067467840) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 981896878013235276) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 131955623329876) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 1026932871938097228) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 7453376403172240179226) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 14227767320) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 954857684774584364) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497681061) (lf 9150639022727563657306) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490125) (lf 7674755355251759988778) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 8855301932278463594524) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 8633977048683239768122) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 5903633720499123699724) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 253969) (lf 954863185621057590) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 1531287651155091524) (lf 8412634141893413404744) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007723) (lf 6494019608349008805910) (lf 1007723) (lf 1007723))) (node (node (lf 100065692762246) (lf 1026937272333533268) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 126458870415456) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 9150611993433217990732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7453250305681208459296) (lf 3244321) (lf 3244321))) (node (node (lf 35736342700049) (lf 900822184887795736) (lf 35736342700049) (lf 35736342700049)) (node (lf 4899528773) (lf 8855464070661142249516) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941351) (lf 675614719150833672) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 1071967769371164734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 8412634117704157593628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 9150566947541339553850) (lf 14966972615) (lf 14966972615)) (node (lf 7584194609) (lf 6272613637970259607564) (lf 7584194609) (lf 7584194609))) (node (node (lf 1695903) (lf 918836587893719098) (lf 1695903) (lf 1695903)) (node (lf 1515685) (lf 119859653066816) (lf 1515685) (lf 1515685)) (node (lf 15034122440) (lf 1080973869248593992) (lf 15034122440) (lf 15034122440)) (node (lf 3162371) (lf 8191237156723686408214) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 136348502523990) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 8043600165833586163756) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323032608) (lf 8855446078252865290324) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326251) (lf 7674755349754201849888) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453062800) (lf 1080976068271767576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495625) (lf 7527172402059630149686) (lf 13490495625) (lf 13490495625)) (node (lf 8121000009) (lf 891800695404544032) (lf 8121000009) (lf 8121000009)) (lf 3391851))) (node (node (node (lf 9740205143287027277830) (lf 15301927012) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693858444) (lf 8486511165991677591580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 9150485886046581620800) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1026926277485690944) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 136352864600136) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 8634112164368642523208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 10805813403) (lf 1053967666459263076) (lf 10805813403) (lf 10805813403)) (node (lf 125907840311491) (lf 7527172396562072010796) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1035953265466703958) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 909828290939273254) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 8265096208204882935862) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 7305631303900850290696) (lf 131407411765419) (lf 131407411765419)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 100064886702104) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 8855256896282189807644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 9150666024534118629430) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 999900281473581064) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 1008900883859898412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 102266795671606) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 8634103152771341254720) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7453205264187376533526) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286291) (lf 1026932874555457612) (lf 1286291) (lf 1286291)) (node (lf 4362575917) (lf 15301640278) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 8412697194487219961932) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 6125057710773940551712) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 56630151012419) (lf 9150539918246993887276) (lf 56630151012419) (lf 56630151012419)) (node (lf 129757741858980) (lf 9150666047623862812768) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342673) (lf 7453376415266868084784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 900805696441352220) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 900805693153017884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 8486421110491804434490) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 828744804203675660) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187979) (lf 981884783653765174) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 12482953274) (lf 1499315) (lf 1499315)) (node (lf 14295916741) (lf 954873077937373256) (lf 14295916741) (lf 14295916741)) (node (lf 1007709) (lf 7305703369191469744150) (lf 1007709) (lf 1007709))) (node (node (lf 153933775577110) (lf 1053958870097805396) (lf 153933775577110) (lf 153933775577110)) (node (lf 1441187618913386528) (lf 126459138850916) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321435) (lf 9150639015030982262860) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 8191147090228696973344) (lf 3227941) (lf 3227941))) (node (node (lf 87046200935750735069642768) (lf 1026926274868150296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416069) (lf 9150620983040286703660) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 720652914447876108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 12886040640) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8043735265026314502172) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 8855464078357723643962) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107185) (lf 7453205258689818394636) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 128655746220096) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966664) (lf 8634058121173113978952) (lf 136354475966664) (lf 136354475966664)) (node (lf 3252619) (lf 7674755344256643710998) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 1053962168632688730) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 9150404810258172526636) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 8855464092651374805076) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 7231889378995314442276) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 1080980466318344216) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 8486403093894271664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173323) (lf 7453115184498247565320) (lf 59930565173323) (lf 59930565173323)) (lf 3342703))) (node (node (node (lf 109960357789828) (lf 15704612970) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 8855491083462813499420) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 8486421113790339317824) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 7453367388276404027404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940553) (lf 954873081225707592) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 123158993305676) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 9150639012831959007304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 6494019610548032061466) (lf 3260685) (lf 3260685))) (node (node (lf 10805813389) (lf 1080992562758418538) (lf 10805813389) (lf 10805813389)) (node (lf 112713432342661) (lf 8265042159511796252716) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772475619) (lf 1117019159478976598) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 7674737338654227218470) (lf 3375425) (lf 3375425))) (node (node (lf 11611185315) (lf 112160655638556) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 8855392018564662329398) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 828753600028393480) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 116557292929048) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8043618171436002656284) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 8855301948771138011194) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8191237149027105013768) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 1053936880133685292) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 9150620994035402981440) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7305649325995941199894) (lf 16712130743) (lf 16712130743))) (node (node (lf 1745029) (lf 1117004866834595916) (lf 1745029) (lf 1745029)) (node (lf 34638576148527) (lf 16643981398) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 9150566957436944203852) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 828753601639006240) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 16643981336) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520195) (lf 1116987273641639980) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 8855491123045232099428) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 909834889216999492) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 85770967367708) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8486403079600620503068) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8486457139288823463994) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 7674521151578461880332) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 8486457146985404858440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020074998952721350716) (lf 891813891356016662) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953452704) (lf 128658296356966) (lf 12953452704) (lf 12953452704)) (node (lf 14967070927) (lf 1080980466318360660) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 909828290536620064) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 109956934729752) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 7084387493895012302902) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584145509) (lf 909809595953266710) (lf 7584145509) (lf 7584145509)) (lf 3490145))) (node (node (node (lf 1237127) (lf 13691347020) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 8855392004271011168284) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 9150639005135377612858) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 7305658327697637818380) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731785) (lf 1116994971498381370) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 116561655005256) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 8486511190180933402696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181763) (lf 8486340038001930223660) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101304993) (lf 8855491114249139077204) (lf 15101304993) (lf 15101304993)) (node (lf 3522871) (lf 7305793448880598712356) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 1117012562409111576) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 7822338321638029361206) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609034) (lf 675614715057192968) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391859))) (node (node (node (lf 221195) (lf 16107266160) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 8412670166292385923136) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1008916276754251848) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 131955086458956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 8265096220299510841420) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7674611231267590848538) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489084556) (lf 1053928081825431576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 8855337969871575646252) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 8486511200076538052698) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 8781559997477323096102) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 123155772080156) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 1080963973643943990) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 7674593206973476683784) (lf 7315742821) (lf 7315742821)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p27817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438488c9056a19f415c0a390cf0e81446639e87e70edd445e27e91158cf61b2a889cf6f05ae3b023c5c7750f15403e021900ea22311e4210510f8fee1c5a880c087033a4402886c19701a5442e0ed8204a0cf419c1124239811208e2884c0e9086602d27f6c03f1fd91c0638080b4a20f010c7f650d780b2435a882c0fd0886034a881c4971fa5440607e844501a541ce8398098a1ff0f5c57150fd8f061b9287dc00500cd41d683a80b4a1f309dc82b47898ff21e2287bc08904fe034a1f7c08b07dd43d602a80b50df61fdc372806b000a4162879c29f01a50fc604583f0a0ef063403f9076a1e30b5c831507782020b5c83b50ef844a00340a050ed817e0aaa875d09f0e911e4607086d78876169436b46ff8dfe02d2234c79108d1417e82f80b48dff1bfc84f806a8e0b1c1405a50e986560a8a86fc0bb0182437a873c31d03691b5e1da80550dad439637d80b4a0b3416410450dba1b602d23efc7ff0fbe19da871c055006e019a870c2fb0645437e20b80a6a1bb04d406f827320c7015484087b70e82081c006800520c5420602a86ed0e1a420283ad0750415436e38087718faa1dc286cc23f0545435e080818b01020bec16b8141024e41e438d50d58f6e1d32869c05f033e04b2868c773219f1edc38f5073a0e602d2866c6fd016941a617d80b520d20502865c2830cb9432685c8336a18f03bc15150c58e5e06d2093c101024d430e280849b0a5a13823b1c7ff0ec543063ea874aa17f0bbc17350bd8e9a1edc37c50bb810a03bc12f9094a1731fb43bd50b78502084a85ac6bf0fd61ffc3fe50b38176031c83d46a98d0e126428186a88dbf1b7c3d044938926152a3d7c7ff0f5d1dde83c87488ec31d8440487768fdb1fbc3f650b18e0602d2857c2ef06791e6e3ff879aa15b0754849d09320ad31562e08c54a1570cc4371c6e30ec142a60e1833ea14f0d04852c0ed20e11b6e07586daa0a702ec0609052a0cf02d483387468e8b1fdc3a250a383aa169c10650a18fce1cf2397c72f213f1f9c374507780ae02d483b812aa13b20243b0509b81f642662b181cca0fb1d1c83e8292a12f010403946f38ff21bca82ad05505253f4e33b86bf1fa61f7284ac04901494216040805903aa4214849c22121231cec847c7f90e8d41d683a873ca11b0164842508b8306058c05a809720e71bec3fb86f08db7021401f80a48da31ce43a086d10db61b943c390728f0b1bfc05a46d7816a1bec37f86d10dae1b943c29073a0e601aa844c7e70f09421e3a087b70f0d42160ea8208a1072d1410f8ac2a103019c0018126a0ff025414886f320fb1fe43ab507b808201c283cc7e70e1141de38490758fce1bfa839c007073941c6042817720a541be3fb8706a0db1f5438e5061a0c21ce2835c7f70e711e0e3fb8782a0d31c64833c7f90df9417e82f870282b7021c0ad506581760a8a385c70b0faa1cfa831c12700ce1c1c830c7f70dc93fee0458ffaa0bf081c82ec6db0e81416e01f80708f9f1ffc3e750598e8202d436d8702a0af07541035055816a1d543fb86faa0a7011c052505180ba01da3ecc2f10d591b7636e87d88ebf01141e6415f810e057a370c6350d91079e370875e83cb07940f38684837f149c0df46a989561e8435486df8dbe1fca827c50d0356152a3bbc7770665413609f8166a05b40b43b0504b8d7a0cca824cfff00611b8e3718776a08f152c34584970f7a1e74255504586660b6c821c7770eb320243ac50418f361ffc3dd503f8d0e1aa281ec5190d8540ee24b901aa073049416d47e18fc219da81bc7270f3b1fbc3ce50358d361b22819c53b204540c607d83408e271b7c38947678f6a1f043b3502f8f321eb640487aca05b20243f4502b81f20a8a814c4e10cee1ec43f787e0a04f1e643d2c8090f494096184830b058a08da810d0210d09408e150829b01a54086015802d0b01407e293809d038205fa80ec1eb050e08da0dfc1bf013a05fa80dc6992033049425f5017850a08da80ac54909271fb43f787bc8913122405f8492a0271a2c24b84a8a023005c016838283bf077c0ee830ca01f017407a80709fcb0d447f2500d889e067c2a1500b8fee1daa804c0bf019e0722039c05d01e601ca803c7d50e15401615c82d0a00703140658030a0031afc3e287ef10013ffe0ef81e10d093ff6031844907413fee22583f09ff303cc7fbc197038d3fd608584a69fe7147c2134ff1888a3fbe0cc85429fdb03cc7f5c05d00e13fa60828120839f147c21541cb839e02ec0e54fe78c461b0a7f2c08b08920faa2b0c5610d8515560cc81c90aaa1b0a205c08b0696102a1dfc44300c60efc1a483a29fc3110c7f043cd80ba03dc1e680728817102c22083ea9fc7110c1e383a09fc30f1c2484fdf8d7e0cc43fe87ff0ef13f7610181fb00613f6e3118fd98a4e1b0a7ebc5050d620f5c3008fd589be1afc3d68fd390121fea11cc28704713f460f182349f9f1ac430083d70bc5093e35885050c1e093c3a8c6bf0ea21f6c4014fcd8c463f2e28f86c29f931ac428283d709c93f1e28084e088e711cc24180d29f8b1a1c34886a89f8704540ac4fc18cfe19ec2dd85b50512084a7dfc687144b1a4c35444a189420c4418c8a24894328bc18a8c1e893f127c25080309f7b180c5a242ff8d660ac418e831105fd3eee303850b08093ee61468609049d) (ReplayFast.packedGroup 6 0x3b1c02c827300fe062c0ea81f31e8603940758e750486058c11087470e9a1fe43db86fd0df202d404a8033007a3e9c02e8077079a0f0c7d584311f5107ce7f68e7503e6441c7ae41f384e601fc0ea824304421d1c3fc87570e921f9c39b80db0076421414985bf03e501c60388f031ed63e1475c83c980fe063417d827b03aa0b5c37d407184ea03ac22e80590daa3bf47598e6900fe063408082d701b602647ac8043220e3cbc03f805d00e201dc07b83cf07923e3c7c58f8d07fe00f4218908a8133036c02c805d03a2093401d82070e821ce43db87f70e061b6437c870d0eaa02d4008809902560a4c1a1839508b63e347f18f8e8dab09d404081d50daa3a2471e818d05f6036c12182250e921d343f387b70e6e1be438f86e91d2e058c04a800302811ba612181d5220e3a8401d81f08dab0b5c0ea808100b209d436a8e4b0486424a36ac2d7031e0754040827505f61bea22ec27500ba3da47798ea91cc202040c682fb0202090c111874d0f6e1c7c0a081631e4603cc83d4127831a016416b8126852b156c7f840eb807e03ac7f5420d841a0a547b88f951e163e2470c8ec71f36062c07081d500fe09cc02c86d51e8604d43b590850442167c3a487470fce1fe437486fd0eae019c03780b5052600e41c8845c8ed7090439946d5831603840ea807f04e60164076817720e20d7c11f8fad04421d1c3fc86fd0eae442414886d51f551cce1678f5c8e3708fc852470980fe1daa14ac20d052a3dac7b48dfd1de63aa413a808105f6063408083bf22261c6c0a087331e460cbc384873d8e8e1fe43b683248e13020413a87088e670584040827501da1c74399835f1ef91cce3a387f90eda1bf45a7471d81020214112822303a608fc84a8f528e370bec04082750e3a1f543a58709844a074c383c2cf1ea50efe080818d01c2015417d808104ea0efc0a3814102c214d47be8707026a3c8c076835e8e0f0634070805505f609d409387070fee1b9402a808121021edc3a690fb044914d629a812b0e1a446c19445358a6a436c19443bf80aa020438d871d0fce1f54384874b024e088c09a823f214a3c8a14ac20d00b209ec14a82d71d123ae46f28eb300fe063417d81d5044a1d243a387e70ff21ba439e86fd0eda08242cf83bf1db21ccc74b832f06491cce0c680ed03321ccc1958177038d1cce13d8324877f038405a910908763b5c76883bf1d9600e41dd806a852b09ec02c82951bce3c0c77e8e89010207540c790dd20ae3b8c39e87e70e92429411f8220852b09ec03f818d0e6606340428f851d66381c86e80e11e5e03b40bb8047214a029c311835f052a1dbc5dfc1cb071b157c361435f833215640e44295a22e1b2c60186790bed08361af820d052a3dac7b48dfd1de6398413a808105f603840c680350486088c3a3874d0ff21edc37e876d0df202540b081631e462d3c7be8bbf06560e325dfc27506492d3e02a827522123dec19286d586560e5e2b181ca852b0b5c88e8e88841b0d7c5a7835f052a01fc0c6820d1ed63da4730827505f6090c2d38222871b15640e5420d831a01fc02c827b071a382c7c28eb91cda0bec0ea810101ae00d411287490e8e1f9c3fc86d50e7a1bf4008820d016a0d0c1cb859f085a3e5c1d4c06307510e3613d818d00fe0e34399c2fb03aa1bee11285a78e8e1fe43b68328871b09ec0c6807f09b23acc7038e6921ba0384797876f0b4e063413d80e11f0e4374797803500b201fc7c8838d0ac63e3c88486fb059e1fdc7ac87330ee7074412681f0871b3e441c6827b00b2063403f81cb02c21dcc83b842d0a5e10ec2198c091f1a3e3c89180fb078a12423b9c5350a5a02d460486fb22461fdc60586f1051a02523b7c27b031a01fc26c832b071a3e442d3c1990ab2169c2a1438d820209ec02c818d00fe0c9c3b787730fce1edc3848703025614d405a435f9ee23e547858f891c323b1c73a805904e601fc0ea80e10316040401a8243044242143a487470e9a167c3f387f90f6e1b5437486fd0eae1be4008806b016a0a4c04c835f071a117622e8fa71f520efc7d54295a2420a545a7cef31e06392c77e805904f601f412190ac852b448403f818d223e063403f827b052a3e1475c82fb03aa04043b5c1470e2f4304112429584f601640c6871706562d3c07091191cd200d4193876f0ed61f9c3fb86e90e7a1d54035820b0b8e0a522d3c059085a113c22990751f1a169c7c94b4f831a01fc7038de505f6438408090d1028d1c5e13d818d00fe2d3c38b8bbf22322f2408090dd1e5e15640e5816102861c643fc876d064d2efe70382fb06162efa38bc27b00b2063403f832f179204048488e071cd23cbc0708035033215640e581cd02c203ec0a18f8f0e361c6438b87e70ff21fdc37486fd0de201ac05a8457012d424613d8059031a01fc17d90ce979309ec02c807f1d6638f417d9057048642441114b4fa22e300c5e49123180a0a345a7861704d5448e31886cca243448477982d71d11448603f818d223a447e7b58f691d52398413a82fb0202090c0a382232183430438e511d831a01fc02c827b05ae3ae46f28eb31c7a038417d81d5006a090c11287490e8e1d343f387f90f6e1ba437e87570df2019c03580b505260a4404a809903520eac216864708ba0fcc74b8ed701f6123288dc7b70ee5446613d8059031a)) (q (ReplayFast.packedGroup 6 0x11c052823f069e09e47b8471d8c361b0a036c17700d9050617d818d028101b60198ef31ed23fe47b88dfd21763d4c01b80ef04f20bec38e8749213e019c03680e31ef63dbc077833907763dcc3a681c69ff33bcc0198fe103e63c8c73080d902c63da47b88279065e403c7a94ff185460aac7f1c61d04d93f863fb80329fa3186c7ec4fc78242042416841b5830606d21cdc34507351fde02e87f69f8702641c24fbb806a058c3744fb9889e0e9a7cbc5710bed1cbe39781b6865f091c1974327806a035c19343cf879e41427cac7810dca0ef40354f9388860e827c2c2c90d09099613286c29ed703c40be8419014d3d2e84e87e29e070d241c14eb99ffe0812736c2cf1d4111a63c084689c171da433b4c09828243041124bc9a13e01aa1d1c34907452d3e7098809859e37d2403c4311e9520061a2839c8ee7106c054476d890219923aac4790cc909c6138907d04411cfe30287c08e07185436145a78c3e3f621c7c7ad0a5e137a1a7c1d3006e08848758066865f00ec0e98327812a42f4110432381f60722148c6bf0efe0cca04cc34f069a1a12019c03305a60c8c04c832683e703cc06dc0411fd502660f9832301321db47c480db1f0d04ae3fd87bf0a91036e7348f2f065e3bf40b1845b04e6036c01d824d1001026601983230eda3bf40f98e6901320b4c0958e071f0e0a4422d80350e761cd43b9429184e60b4c381412b8256441c7ac412b81b609cc01d81d1049a081c39d906b0de61d5404a829102c20cac7fc40999f120b8c75982d301b609cc0c6807f020202647038035079a004602c82070e7e417480386ed216204ac216806b00220eac1c783430b4d0266139910701323d623b6c32303aa09cc0f9803305a61db47258243100b0884401c74921421d5a3b6c1d504e61db43a490a1040d1db6112822105f6090c73a41f3864600cc0f982d3064f3e54781818d1f0a0bae17d827903aa14d20f9c32300660bac77e8f89031a07cc79782d31f1209cc7c383270e07081c1e6c1d108b50c9e197873f0ee20c9a0f9c3cd032e07ca2d3c3a11f1907ce023817703e50f36171804702ee0f340f942eb864609cc01982d303aa0bac2d387570e76423c38182208e370894847876c8b4f075413982d30eae1cec39f908f0ee2089417d8ee3065e061c19342eb85a60baa29ac5a704490bae0ea82730eae1cec847871b04410b8e171867d05d50efe843839c864700cc1698ef31ee23da47b582fb04f206341918e610486169c11143239de63dc40c68f6904f20bec7b5803305a603ac6fe83bf1e460cbc191876d211e08940e98f53059e3dba1dfcef3077e3aa40cb818d05f605dc0768279038e1c74195874b0ee20c8a0c9c1930a6902d613c80b4900301f483f47ff80fa41ca3fec05920b11e4613987908da3016c368407784f201da3fcc05b21451fde07a905a8fdf018c88247e784ee4212035c05500d5019e02a806680db0154036406980aa01a2037c05500dd178e35785e28bcb1abc2f245e18d5e17822efc6af0bbd138e35884e289bf1ac426f458b8d12162a0a0c07f0281081e02c820684430204110414380fe050a0a3c07f028d0e7602d839c812b01f404a439b80b60e6a0a2c07f0289082602c820884170164105412b80ae04aa094c05702510f6e04183da812f01f404b47e588c63eea256c68b095912be34584ae89571a2c255422581020892272c6b109c9138635884e08fc31ac47e343038d660c0a180c6b3060112a634584a88447020411147db862e3ee23ebc05f20f51f563f787e08f531fbc3d4475d8fde1d72388c7ef0e211f163f787c48f831ffc3f247258ffe1c9239bc7e70e6d1e063fb90e48d9f1fdc367477f8f021dfa3b4c7810ed11d4e3c087528e571e0439547158f021c523dfc7c10f7d1ed63e087b48f571f043d547a18f821e823c7c7c10f1d1ca63e087288fa71f6c3e9478d8fb61e323e3c7db0f8d1b6640486d88f9b20243e647758eea1f5a3cbc7750f2d1cc63ea87308da71fe436947358ff21cd235fc8070d7d1fee40286be8fcb1ff435f47e38ff61afa3eec8030d7d1ede40086be8cef1f9433b476f8fc619da36cc7dd0ced004636c80108da71b4c00846cf8d9e0042374c0df00aa1ba23b5c2fb031a09e4191475780b243e23a6c04b21bd1d1e03090b68e831ac4861473981124072396c089202d1c7e07b8fe087d7022c1f540ad810a02b2054c0850151084e030821287db022c1f6421b80c2086a10bc061042d085603082148433018410c423d811208f211ac089046908de04482368e3302247e8423b811208ea1d1c063074504ce02f813280f3017403c40a7810a029a052c085014902ae04280aa825b017c096407580ba01d238bc0871f850566043815882af021c0ab415d810e05721d2c06307490e9e03183a68743018c1d0470d86a23ff2381c2411eba0b3c7cd46fd8c3e1b0a37dc2cf1f0d1ba686280668dab01648718067006a0b3c72e445d8afa00c2097c05f025d116e1678f5880670a4c01943cd8176011c0429053014e0b3c072429380be041409741b580e206d2106c1970263017c09841f381da021405380a51f9a0722072c62304d102d604082fb044a1d343db86f900ee000c04a40778102063417d8717028101c604087310e5a1f543fc874b0e3243ba019c20d00e23dc47ca8f0b1f12) (ReplayFast.packedGroup 6 0xd3e785834f030e3b8c19086e521c63bac0bb90ba864309dc0ea906b0e8a1d5c1908224869f3c2c1c88ee31e0e09dc0ea834f07861b94375906b0e8a1cc43ab90e704490f0e87182cf1dd50d3e077827703aa058485d8eeb069e438c11f86e7014a1cd40258f0d006e16240fa43919e0e03bc785827721e23a240bb81b6825300fc0348033025203bc07c86cf1cea3d0c7cd827702c60cbc399422387220b3c1118e70872339740b18f18836f065c19c81c6825300fc0348033025206dc0c68c51072239d401a80670dca41ac1d1c43d0ead0e460c68c5104ee106485241b7806601a401f812904ee07540408059078601bc11282fb1cea00d403386e50dce1bac83587810de61cc43ab908d085a0b4c1068f4302c6025c0db83f30a8a11647d5848f0cb2168c7d7406f84ee020402c8749211e427c85090cd00ce01bc846842d007200d41d583910b3e39dc1d18e78878700cc034803f025214bc7cd852f0786048c145898908be1cca36ac6150bed117e13b81d5069e438c12286e520d61d143ab908d044a1a5c17e82db20860cc21e1c32b08be0f0c3678e751f763d0a367c27703aa0bec1128749213e019c01a86d51ce10f0e19582770a5e0f0c7a1452f84ee0754040805905f63dcc11281610e92423c85d909f21424334871806700de4234216803907560e442cf8f6107463d9222fc32b06723e6c88c843d85a608321cac99b068718547ec412984ee07540948ec705f63dcc11281610e92427c87180671d4200d421e412984ee01d483182d71f360404399827720c60b5c0ea808100b200dc87186e520de41ac3c086cf025242342168343072a167c1d48fa8887b42ec71e43c38786106611f825f069e3d721e1c047014a02a40b0817d0dd21b0c01c841f1f4d0e3e21f84331e2a196478840db81ea036a14bcf6b0d8501c603890cc849315c42ca422382c63cfa0dac611028318c42fa40718546423c11f8220807f01a413b81d501020164019803f01ea03bc07c80fd1bce38646f88dd718a238a417d816300e230241128141036e000c84786f1219a116404b403f80d200cc01f8f0b1bce06d43eb8e88836b0b5c3fb8e4b036a09dc0ea8247100906d68078eea828f0ce4783403f80d209dc0ea808100b200cc01f814718a206d41118db11b6638646f882fb00ee02d40a08071044a000c081824904961bc40db874b211e025c285906d219a1f8c1c78144844709dc1978223201e3d72111c277065e435c3eb900f1d4106d613b81d502c637c47a182fb044a1d2483c81270fae3a5a0a3c27703aa051c0f98e1905f6063486b82251bca1d2c106877105a60ca20a3c27703aa05840f98e1905f608943a4874b20f21dc4093874d1fee379201fc06904ee07540408059006600fc0da8c51028e38646eb8df105f6435c0428071044a37940db874b211e017c2a2906d219a051421684d90a5e38ac0cf900d01a63884141843d1c59051e0348fe1028d06d601f806904ee075401981b51c32375c17d90d7044a37943a581970ee205dc11141b5807e01a47f681479cea435c3eb8e3c807f00cc034827703aa020402c8161007e051c62881b51c32375c17d8085078608941318749211e011c83c90cd014e049c2168de500be034c0cf8e2b086638a420c86c2836b09dc0ea87f70e0239d20a3c03f00d209dc0ea808100b2051c70c8dd705f6063404282250e92423c83c90cd024e10b46f2805f2219051e034827703aa020402c805d1fda39d417d818d044a1d248479079219a049c2168e3d032e034c185881880eb06340c58ec6807f05840348033050606d401f8e191bae0bec1e18263061617d44d8403f98a20a0c13b81d5010201640a3803f1cea39f417d8041044a423c866843d1cf20f1c03a403f98a20a0c0b080810db600fc11f826305321c7c110830b0bea423c8668ac105f63ebc21e8fa8828f0a0c13b81d500b20a5c0a38e7a852f3144141816104ee075404080590db608fc131829904420c2c2fa8749211e41e4866874f052e117a628c18d03063d0a22fc4351f5e0bec62e845f18a11d3e7d581270fae3b5a380c2fb0fae089471e874920f2049a1e1c161008e02920dac033036a0f0a01fc03f00ea11dc05343c3819a071a14bc54505061b6c01f823f04c601d4053822107560fcc28f874f08421e5c1e18467086a10c47db41b5852e0ce473886db1c25051e0408e751cfa0bec0c6843520cd01b632d86c280d33fe46fe806d1cc2035c01a8f691de600cc7b8827905f606340a3814100e21bc43728095012e01a411f83f307560ef47bd870101fa3c8c0da81b70656151415180d109151c067fc8dfd1ed23dc413c806d1cc2035c0a380351de6050437280690de2025c04a823f077a3dec1d583f3031a015403f803301f2156c068842d05461c043b8874c8ab703e4245848d0cb615820a3cef31ed23fe46fe806d1cc2035c01a8033028e019a111c74d038d051e0b18f2301f23dc40c682fb04f2035c02a807f0dca443c3a2900b0f020894111800d047e051c26c855b05461d3619583390ed60b4c10691128ab710b41418f7f086a10fc7bd8f7d0ab63fba036c0331ff237f47798f6900da3c8c06f874d1ee63dc27ffc17d0d853ff629186c29ee7050437280670006001403b414185f609e4887874502820034112474d81be03bc0b090bb1ea6))) (q (q (ReplayFast.packedGroup 6 0x20474b83c71ea1040e0388c51006600fc00680b10006040c0cf8127028e04d40cf81d504ee0bec112874921421114846859f0b4a116476841458afe1172081c52f088a314413b81d5024e0bec112874b20da1dc40a38557064a06a40a284d90a85000e13b8059010231440018103020a067c0c98fab1f5a0bae2198297a16241740c0875683270bac0c0c2d3025d040e00180cf18a209dc0ea8059024e0bec03482250e92427c8508147026a3b5c2188ed1211a040c2cf803907520d24765410384ee4234035859f07560e9a001c00301ff041409640b585f614d2001cc5104ee075402c8081024e0bec0348003072e040409a82d70e12064c7a8400383aa09dc09382fb044a435437c874b20da314402c8069085a14ac07f832b028e04d40d4832d1dae37046df843500ee051421882830006040c76886c5030203bc71e80b5012e092c2008fd48303018c0698029010a0ea471e86e10301051e0ea827705f608943a5877106523a5a093cf43026a3b1a07fc27703aa0bec39e822480e3003413b803301fe0a5c7888147024e03e406680cf032e06647858e891e2601c41c7843b0ac612441e28f0e852f3c2c0a38277052e049e0938f06852f03e406681991e2610cc03881971d1101c613b81d500b202040c78070824f03e40e3816102ee0b3c725832f1dd503fe019800d01620e4409380fe830302d411f82a8824f03e413b81d5077e03340c081970332049c2b181cb02c205dc73a90d9064d049e0ea805900d20f2476c843f1db6196415540ff8066003407c8391024e03fc0c0819703320e8c7cd40ff838e05847cd81d500ee03fc080812d1d81049e07c827703aa01640408127019a06040cb819907463eac14b8fac874709dc0ea805905f601a4112874b0ee20e5c194c2d70651049e07c8277038e05840bb83a3059e049a1d1c27703aa0bec03b822502021d2485083a31c7a0cbc73644359dae10d476d439184ee075419c83911f350efe07c9098872f3b5c2198ed88163003401f8033072e02c46f883bf1c2510f632c82a6877f379c22f8277077e1c1c07e843c8e371494361445f9c52117c70c470b87520f4a383cdd702c60cbc40443bf808e01346eb83bf1be9117e0c181d500b201a42198e2b08be3794297c10521a5117e0ea827705f608943a5877102020b5c03b81a90ed50efe0b1832e872f003413b81d5006603e40f98de7072e0efc13b81d500b202040c08197033238646f28e2b05f60f1e08082d703261c221dfc1c702c205dc6eb832f169d0e5e70c839185f61c6c3a64297886601c2093ce75065e3d72006c03f00663bcc0588dfd00aa049c79180df026a3dbc754810521a63dc47be800d085a10cc21d8f7b1eea0f1409783a104470b7c17081d386aa02ce1a98684801b3c8c0c18069001a074c0598f5302c242ec1114127816237f4019812701c6035c7bd8e61025342940238263052d049e7b78033016237f402a8ef3024e39840948f7b072205847b88279065e1c1a1c8c339072d04a60588dfd00663bcc02a81271cc20ce407c8f710e0e063413c81d3065e01a40b08433038e06647be4127867203e4852817704c6097c2aa81c703963dc42b08f531efa06047bd81d3086601a2059c08104f241a2058c0db006501a6040827905f6419a01fc03300d200fc06a80b1025202cc70380df01c6035c7978f8f1cd23bf4093845f1eb10d168308208824f07447c481271d6614bc7c3412785ae049c3858206816704a401f803301663cbc06c87f71cd102ce094803f016602c403480331fda39a406e8f8f212e403c3af83ab078e3d647c58f8d03a216941a283bf041104a601f80d5006604a407180d707223c443748e4a8a5f065c19c852e872300fc09480d701be02c403483911cae39d40ea82fb044a1d2483c90a1024e0e8c71e46e9808e10f621e8296872300fc09480e301be01a405880330dd20e447a146e983aa42940bb823f04c608843a4907921421d5c169820d0dd21bc4380d1131f351bc619c86eb8ac2072a374cfab024e3b5a367c099070514be0e6856104c6196c156445fa176012421e817b82f61b0a094c03f00d200cc0948de701aa1fdc72580dd01b23c44771845ba20e01e477583c7048e3c3c2d287e688b30f141d3443d84c61dca20cc41901b2039c73d44199cae03747a74129807e00cc094841901b6375c06c8df0883300cc3fb8e1907230bec1858986825300cc034803f016203541c8812903e6384a094c0b101aa036c19c8e191bae106417d80dd032e38a40e6830b0ac204a44d84391811a05dc0f98e1303aa06dc20c8fed1cea0e4471e441983aa38646f2839185f6049c3bb82248643200c11240678c6e1b1a01fc03f1f0e00fc034832100663bf47c4818d04f643c475983911cd200d403386e70de60f0c04a823f087a0b4c20c443d820a08340998f2f019a02ec8748fba878705840b18f2f01f206da1c8cf8904f63bf40c68391078626241858987063a106622d81d121c6418410343c386560ce479786e9006e116a1c8c0ef02c242ec7ac81d1006e438c3738735008e029411f81f0869f0adc1684321807e00cc06d8e068253185c30882ac80df113c1d4403f807e01a401981291e160d3c037839106421b921c8ce4b006a019a037c03f025200cc034834f1c9609dc0ea806f0442091c77582cf1e0d) (ReplayFast.packedGroup 6 0x184443b4dbf8186009c109823f016e022c0428089010e39147408eed1dfa0b3c772824d1dee0a9c03686c31df6186c77f82d707ee22b26d9c085010e091c1208e469b63396c1218f5a99e3087c3c24c518116021423e84269813022c043853709f11d6e3ad884692ef02140438977177f14840e1817e92ef0c4c3598977122e149c08e86c30bf6218c436832f8a120cba4bbc9770c1e0c4c359811d169e0cbe34387fb0f6e1e841974b4f8d0e22c44d8d0b5144925de287850b023a24b248bc3130d661a1c4568913144a1fb43af87b70a120474486475f81160224301860d0ebd24561eb84de917b12ac24c88b68faf022c04385170fad202634c9038900b1444401c699024a12fc81384aa8ff3009400a81208fef126425547ef8ad6087c1eb85e48fb7021404480871c863b941218ee68faf127427d47878d8205fa3c2c6b30112021c1818dc31e951dde30e826a8ecb180c10f83030bc21f4c3b240af886e02ba3b9c1ff04d91dc62e588448ed70c9c2f0475f9236003448b475b827e25620a0c08b011205023abc75712ee182444f47578bfa180c450474f8b9621fa0f3c69303cd1d363b1875a85b7181c3fd41e785b640fc0f387f48e97022c04486030c1a230400688bc8e930c4434982b1063a4112099c025018204ca3a2c499071f0e3c3db473d887a12a239dc28503c6085225ac0f90e76076c3a386a50502081415386190ade165415b86c30d0a0b9c25a81791fd11cee14087268e67012c054473196122bc41b18ade83d307a40f586848e4f076c10a40fd81fa123a0f8c1d103e1104e28f84130d851c8e07c819901a51c7e22883a68e1309fc12b870783ba08d2382c02d0ab6127c09046f98b9e172c67846f18b8a17242e08cea8ddb15ac2c546eb8dd623d41b289148dd70d9c1b089008dd31a1c36bcfbf062e42d22f1c317051a3f7a2d4c7bf0ff515fe0548621070d157602880308ab715e42a3c6a50d090ab60cd810d02650a9615680bd054914d615f83068a5f1af48234487892e12aa22fc51d0d851176083815688b70bc417344598c221b0a1c4c6190cc90e061c0801b0711115e3a987da888f03c405444458d02166a21ec7a10ff510d6280854a885b180c3f187cd0bc510663ee87d30bc910061be859a879b08b418643c9872e12aa1e3c5710be10f160e1833c878714641f184f48747146c1d143bf8e521fea1d1c14f09ed0e5e3d087f3207d0e463d8838f8f3a12aa1a4c7bb0f7a1e6c197c7ed095619b481f43298aea15cc01843278f9a1f8a192c49d09e90c8628a86c285d70a6487941478a06051a170c6390c6e034c0dd84870ac90b7e31c80d2838342e419941bb838206ec0694297a13a1c8a131c22d0be5097e14e8664844b1c9c39587ed04471afc334903e844315c42cb420d845a06fe15c8306836f0c640d6816883271d043d881818fda40fa0b1c56b0bc9051e24c84e4825301643c3908920ba1e140048208824f149c0df80d3010a05fa081c51909f502d61a483c1074102ce02580a681630fbc1f8834b039d02be1a383b500ef0e7487e806a80eb15dc2f840718506196401fc4470c8900ce27887168023041c0ca816f02ad00363098f96800700cc01f80031ed2036c703800d1e5e04d47c38eb3020a434c7c88f8904f6037c77e818300fe01640088e69006a01c47c781031f1a10ec3c086e5076a01aa038c10521a63e442198f94802304148698f911f1209ec06f8efd030601fc02c80111f1e040c36b8f8c8023011c077810521a63e4406f84330a8e1c143c087970dca0ef40358467006e0fcc7ac825f015100367c380db1c0e0ce400680e301ae3e3c0588e68801b036c7038efd00e239a401a80111d6608341e18f8905a609ec1678f5903a2081c006873b20ba10b437986ed012e01ac1f983ab08ae156c7c7401181b6381c77e80711cd200d403f818b02020f347c4827b002101c607c807f214a05dc12f81b71f123d64759807504f6074401b810100230b5c008400d80fe016413d818d20bd000e019800d0006035403880df01c6035c03b8f4f0dd2395a03bc0af00ee04a473840b1a14a05dc13186ea80ef01dc0588e4a80ef0ce413b81d5016201dc71e820d1cea0b4c17d832080ef04042b181cb02c201dc73a40b1a14a05dc13186f0815f39ec7d28339214a05dc1318bbe80e302bc001803300e2035406d8df101b21ba46eb4071815e000c019841900e21fdc0738e28815f000c057800d04ee075401980b30162083406d82d3016a3862059c0d51bce3fb472580dd08b63c42058c003001a00cc05780db1bca09dc0ea8e1905f60b5c29a40719be21fdc20c4003801a09dc0ea8059010200fc01980b100e2000c77181351e0e3a2408290d31e163c4c0c380b31e2203fc06681031e1e10ec858905d21aa088411f818101fa09dc3fc843d1e29040e1e2812f04463e4a059c1351d123c2c0c3810521a63c4c13b805901020baa034c55d0d85000e019803f001a02c4038800304ee01640408c51020601a406781a1020a049c7cd8fad052e10fc21d8faf1f520f1409783a71f260b8416f85a90165049e001806903420414628819280d303fc62880fd04ee075402c812705f601a4112842d21aa1be40a381351db210fc21d8edb1da20a0c32c87ef078a02142468e3d07e600d40b18096828f0bec13b81d500b2)) (q (ReplayFast.packedGroup 6 0x1ce2eb87df02661f6c4b8800304360ac418986870d66021400a80870bf601cc283813f0d7e1e147248e830ed2090c12383011e023ba416b833d096a3bba039c1330fb61f7c00187d7018a00a400a895109ba208c2628563128a23f41d08073024a3afc6ee83b31d8513763ed833c84371f5c42188410a3a117c3ed808b0112086c41d84dd108a0034721884689bb245c18986870d6614143f187cd0b961fbc2e08975108d086e628861f0ee22122001c5d70fbe25c410d85d900061d7c496875b0a0e13723adc21f0c060ac4189875b0f091d7e18986031c59000e2eb87df0fb625c410d85d90006259c3af870312251d7e496808b0112259c0068961010a00a400a83f30126391a001c5d70fbe1f6c4b8821b0bb20214043800312721d4c48680931c921d6e09f84dd981224a2001c5d70fbe1f6c4b8821b0bb20c4c3598085010e144400184dd1236024c7248c090eb51376349868718a21d5c6eb40038bae1f7c3ed8971043617642888753000617ec28884dc8007022c04480870bea17dc33f84fb0c62000a3a9c08b011200340428029002a1d4a2ecc8430bb220f23a9c6151c2517662ec8503181221022ecc91709bb1a4c1898e2a84a3189c36641418c22050210dc7db0bae1f7c4b8808b011233c428a851f0436087c12888411bca20ea128c2b10d0e087c30184ff06261acc35f87850ea609446df421b8bae1f7c3ed897119e2147c28a84ff0d820ac434983130d0e1acc10d800309ba246c3ad85d889bb1f6c04580150112009c00685f70d020814168421b8116022448b883d1082211c24c85f70ace3f4a001c2b106261acc04280870006246c3ad8e5c80071a4c34380c3011602140448027010e00342fb85670aee086c001875f0c1e024c7e98e4909ba256c2e589528ebf1d7c4868fd309322442678c4ff0d820ac434983130d0e1acc0458089108624b46f3851912a2126409f8cf112ce00342fb89610ace18347e94cf185620c4c3018cf09bcf1f6c4218913012624b404580850052005404480871cca392410f8de7001a2584723c38706ce39ba4b8c11d12e1390e10f8de587ae3e1a512c76f0f4212a24b8cbbf111d24962878dd6911f1a9c26848178c321b0a3efc5d7102e1f6c44789250fbd245e0458089122d24963eb83130d0e1acc0458089023a21042808a250fd61f0448bc6030c1a211c00688448fbf1f6c44786870116021c4b887df09fe142428088211252289427c84fb0fd2249429584950f4a406a3efc91703460c4c34386b3011602143ef87bf0a9e11547df87eb0f8217ec307875f0a4e109a5a7c3670951245e2a283130d66031406180c1003a021c09389170c1e0cbc5a749718fb6223c41e85090fbe1e843df8de512e214240458085010e153c2a584550a5613e4420849909520d742118e471075379641e85090fbe1efc3d0869306261a1c3598e430a32379441d4e438d8220f42848545011602144208529093212a41ae842508aa153c4b8c1a3067922f6307875e911f0c4c34386b30e9620c408e88b10a121fec3d087bf0a120214043888f034605fc28d88bc911f142404580850a9e152c295888f0a4e146c45688b70932391c254488f8a12022c04384f91179205e3ed888f12e222c43eb88b7027e05842a280c1016e021c7218816936317044aa49718bae223c343850d06261acc4b8860d1361094619d8093051609424b8c6930a1a0c4c34386b312e2375a72ec0931c9125c60458085011217ec30786090c061d7c4b8800d1272148c1be8428911f14342eb83130d0e1acc4478e5d0d2640fc3f587c10bf61824301860d12e325c40a0896e9cbb1d2c1974975811602244ba86110bee15dc43a4975811602244ba88938aee18ec2fc488f8a1a0c4c34386b3111e1f043f58fbf10a1223e0458089001a180c43b47df86261a1c35987f30ff63efc3a545d78fb6221c44988911cba20b4288831505621a4c35985d68bb3022c0428029002a021c7248f0707f60fdc7828f0909020e0a2ebc6870116022481f87eb0f8217ec44c888f1cc21f7c2b385f7113e175c2ec8f869cc3022c04384950932040c44a4e5d8d262efc44b8e5d0932386428d88949cbb14241e44e5b8fd6392e3cd84aa9c8f0ffc1fa8e709127221c3ed81330fae22540438815023a20b409f8e83024a224a721c1c903563b7a3edc2f511061f6c6e1884c9c5b14443498e2b8d6638a63438dd69c33022c0438495093213ec44a4c518c363142709c429084e11dc1c248998116022430586011132003444f4e078d0e26c26e1cdc31b671dcc6d94df18a26141c4884773810a022431087729b871ddc43f4db38b9621c23bbc08501120a743bb47db8fb6214a5dfc085010e2efa4bbc51518111f6e17a8883026625dc6d987db1056370c09f88690a2e1fe23edcdb30d820bd44418977018608fc05b808b0112087c3ed82a71be200342fa862f1beb21c42e088749be313fc18986b30d0e211c6f387f90a46246c30780930d7e1cac0b54de789fe0c4c359868711821d6c3498519123637963078dd783021eda3edc0850fb60bec6e082cf1b61370e0618027042602240438e811dda3bec16b88509b83091c1208e6a9b6704cc17a888312ee36cc415813f0ff21f5c4344dbf907604fc4884db39b7e087c6e087db9b660b3c3ed4dc1847e030c05b82a70d86) (ReplayFast.packedGroup 6 0x22fc3b785570ab223842a881d9076612ec03183bd076a3ec21d9c0df0756018c02f801f0026048416781610d8623a449983b31d921cbc7af493381be017c7668f630e5f061439748e98046004c1c2861f070523861d580630046004c4538f4507663d1a3b7c3ab0046004c3b788e10766229c7da85631e912386031802300263ecc453c4bb070a0e0c30f88a68edf0764031805f003e004c06f83b51f663e8c76984bb030a048416781611ece1cbe39790e283b30eac011801f0026076425d83850706169c09041d980c6017c0ec83b31f663b242ac876e83b307647da8ecd0ab204d47a341d98aae158c76781351e91075e0ec81d70db122fe2a286d0917315bc2cb48a7803e004c7ec81208b7b0ebc70e45b98b7a19e42dc481f9d7a04d479d476f826a3d12369c3e30be11b461d5800509a9153631180a308550ba63508c888413032c011820885ab0d1c1ed42d38a2e1b0a104c61b0c220fb2002c81119e20014104812505a6132460442d3800a2044104812505a604d42a6845500c6017426783d306ba0b5436882e9115d1b4624b84ad0f361eec10542d585d222e2105c5090a9508261698811000a04d4678854d08aa018c02e88f9128e13241e9892306ba14242a59041095d00161698cf1018e379405c8811039a153422a806300ba082c00288e109920f4c40f835d11d201de34c84970da612b2002c0e300c6018402f8e951d1610c42d286d1000a0b541044005801e001403b420b8a9a0b4c0718cf1018e379405c8811039a018c030805f114e3a5474584310b4a1b4410582d584f63a4a169ccf1018e379405c8811039a153422a806300be017445f8dd90d36238447484c907a6207c1ae8497114e017c02e80631bc601846ed85a51b5a36bc1698699126612fc2dd87ab0ace1dbc16a8dde917f031c6f280b910220734030805d117e04944748de905ae37aa45fc0c71bca02e40e68e110d3601740318def00c237a42d2805f117e16ec34082ed173922fe17488be9c23379440888a785d2229a678cde51022153406380b9039a33c41de806300ba0ec46f74de78c321652604c2e911510ee61d983b91f39258e3028072926722fc49989631292142424b812518110bce34f82f30d59379617a80909b7f18843614db385ea1ab26bcccf110210ba634f82f105d135d629187029ad312e43614491826a3d02245c0cb0172124430d848a99e321ac0d8885491ff17fc7e948a7917206c445348e191fe206c0d888e091d3251c0d888e89913018c03086350b791536048854d05ea031c05c81cd00c60174408886b10b221540d88c891be60ed47a64c898172032c628c4910916186c7ec8ffd003e004c090454d81221324408886510d6218424b82f510aa06c42a687bd0f52406c178884e988b095c151492b8a361b0a40fc81f125606c44724c09897e409c2544bc980c6017c02e8ebf1c2204d479e4b9d90222194092884e888b18840ff844505a10ba6030805f056e0ba2531c06300c225d62b785ba92e7018402f82e28fcf410c1994775847a1d0e15f8308879f119c5e48794808b01141e7434b86960faa316c6a30d9117760f28212851f013c25d83868107020c2ee81d50ffa08243f38743051e1dd43164971838a11fc2b2494d82fe2516083815e8bd711342f5835907d919ae348868d0cd635a4462c5370d951d960dd88748cdf1f743e985de8cd71a44335866d0d1a19bc349868f118a32246ba894d12962ffc34386cb0d9214ac29e853b0c4e190c31d80d30eca311415f8d7909b225344a583070612087409e89451a223f247e787b38fa61eca4a2c0d308fe25c411b809f0c4625124b8c02b041e245e09682ec8ecb35e41888fd71a2225c43118b9d122e1d924b8c47f1af2136448b8765173a027c4a2c0b11fe5245e09e813f203e298a462cbff1aea20f429e86c90c8614ec4a6894b01a6071485748c180be04b401280d29177141c35882b1027e40a245bc63511631a8436348ad8082414243ac5210ac920f635186ca81531b040bf8047015120c61f18428901715bc2ca47ef8c5215b42ef47df8c46028c135478586da0dec018475f809602b23adc0030eee1f6c3ad875f0d5a21fc3b888828ebf000c3bb887f0eb61d7c3b8c5c510e91d7e34d88828eb71a84001877710fe000c6d987db0d5a220a3a9c77312e50d161a2806a8007000c429474b8d5e050446e46e18d0e14346eb46d38f3219d63d284be8c57144424345d98d2e15b47e945d78d421b82099c5970d020b42001c0030266220a26ec5fb1fb222f21ecc6010fdd0ad615a8e3f07ea38e215ac3f707f63b32159c2770f01086e34e86ac82671f6c048c69b0d59023e231812a80f70a9c1a040738b52152a001c7db0266175c3ef8971000620c445d807300f625dc45b407b916214443a583130d0e1acc09f84990d7e1f8c39587ad0f9a051c270807b115a024c0b5407b887204fc45885110e96202c189808500f6022404380c50a3e23143a988c1043e0f647228e810f0a023c04881910cea0ad415985e10da618ac86640c58a3e3142039c7d70a3a22dc09f80850112021c77c8e49043e024c46087031159000e09987db0bae1f7c4b880030fae086c03980c50497117c4a840c58d0e030c0428089004e021c283813f05620c4c3598ef91c923a0c12586bf0ed20c0416b82131ddd)))) (q (q (q (ReplayFast.packedGroup 6 0x187c73649178d3e0afc18383090b7a05240a589169e131ac47844f658f821de419b46db8db60f4a7b0cdab0c122eea69acf611a6a183c5dc4f638f621ea480d4f618c0e18245c44f5f8f521ec26cfcd9f0b9617446744d9f9b3e173c67a4e139c2637827aecf5d0c1218145d64f5d9b3e18345dc4e218a1a3882112c22502cd3d6e0928e2e9eb30a0432f4f538d4a3d462bd86849e9703bc0524a6b94d636042838a7294d714042868a6a9e9316f41834f478c363ff27a2c8b719bd3d0e7a18a550a1629ca7a1c5130a1a349a690cd210a1614345274d219a42144c5364f418c0217fc6804f3f89362e3a71fc61d1c7d296679f85010a0e296279fcd430a1a295a79ec60d0f813c562818f149e77126478cc4971ad5299e2888a669e2b0d9c7244f138a06143c68b4f1186ce0d946584f0f8c163c361b3873c94cf140c2848a669e0b11047824f0b827a08741864f0989321cf26ebc3171bad3c1e18b87fa9a2b140c28785091a293c1623e83ee855f0abc1864edf843a058a3e4cedf0f913c060a9911509ed1b8630186e09dff432c332473d8d161cf277ec47d0ac93bee3d18715026d3be623e865c8f8b11e432e478f8d361b1a337c6270cdd101e1b386010d161fec3db8e090f1e1f142038247191137b628d8dec9dd717fc7754ef389021972777c28b08aa1992776ceed0c1a182c5c44eed975a183c6954eeb8c0618045c24ee9892a12aa129c75104a53b9e04987fb0f1e101a526ca4d1dce291c2858a589dcf14342898cfe949b143c28485111499012602480a69dcb06b41484edf8f4212ba76dc4a502aa13da76cc67d061110663008418887b10f42574de19bc21b2a769c13d09c53b46357856b0bfe19ba767c5c9166d3b3609281e692ff06b44bf4ec98b96173467b4ec7835a0c740e04909807a2422181c76706053b063488dd69d6709fc11e41f183e20cda754c7d302c53a8623d80d29d2f432481f41638bfe058a741c35907e139f63d087c89ceb11341438e749cf31ecc2724e75847a00bc1f84e6d86ea202a735c2e71ccb066c08681589cc315bc730416d877e05b220cc56d0831398634e85b49cbb3fd43424e498932051c81784a88f731eb43dc4e47872e12ba3e8c7d50fa217920e0c1c11f7d390e0ca80d29c7f0a7433044198d5e106271cc1ad081d38b62fe8da29c5709fc1554e27850e198a41bc03d106d389601e88f69c471a247044e21835a059a70fc69103013876143865e9c37078c142823c9c271b3436586a119e1384634d86ca9c131abc2ff856b083137066d586051b410f3e07183ce929b14844a642258d0e08926d8cdc11b6132262ff8c888e5b0c5439644478c2e111a418c51910611be62e086f8900b125c40247558c361d526ecc5171bb10ebe0ce83ae8a9b149c2a64197832e04b2376c5ff0dd91fbe2fe87ee9c0b142424342218c3208821e3c613078d226630788988e971acc3a54033833a00ca39cc0471ed517b62f687388e330a1438c4ded829e13dc341830c9bd702f405f8237005e0fb205ac44f0169378633e83068dbf1b7c7e24ddf838621d26ecc14f0ef937560ed82129b5f0afc172406580ca0d741e94dad850208626cec5710c26165a679c2b9061102ae07880aa99e3113414385ef0c89292e2818a4a99130d9c3764c5198a2322430386051a5532266288d9f0c1634d2628c5fd0c0217fc6964a4b8a22143c525492f8b9a24ba604c5cd0b8e17446ce494795de1714574493395ce24be2e88b3c91d30d9c1b28adc914f16fc2e685cb19e51bc667686f119cd1ffe0ee82048efb127427b4737833a1172396c50720991bd62bd80308b7b078c39645a98c2a15f41f085f0891714841dc4447845a09a2025c04b014910fe2a886c28873187c7e5441b8a061264254440f8b52153a1d7c4f302b107d619b854f03e31efc3be41d99bca13520c4c24d03121bd439b81f08313093404a40d9851a0c5c19b40838776122a01ec3ab019602e401e8c51114e07d4031805d00a716f40418e1a807b07d4453806300ba00f40298e1b1bde158c041c3b71c45014e02e83af1bda158c2de403d91d207d445381d900c6017449789331c36018c02e83ab076e388c01e8dd508361b0a01ec05d00c60edc71181890756036401e86c30192018c02e802100a6196c308861d0caa082470482371c4e38841398e05087e168c04140538196032405c806300ba014c010848d07e6188c30a840f046e3884702843904ee1ffc12182a71c11106e06580b90836111c246493383ea229c0ec805f00ba0ebc3688de0925f007c009851d0a4204822dec3b10b791dbe1d5876e91d307d4453806300c201746fd83af1bf107d61dd83b5114e018c0fa848b877a3ec20fac063114e0ed402f8ec9075623a42458811026a07d47a248e980c6229c1da805f1d92158c7a2813510211cbe30c880a83eb1cbc36141d183a207d2453c3ab0046004c45348e1843e0bfa397c0c7017205e40e446d1897a2192223c013088e0ee630e86c283b31b441d5806300ba008c00981d90772155c71283af114e387a1dcc1d90e5e0ee245fc14f0e851dbe375890b06c624ba397c3ab00ba008c00983b1075e229c70e43b983b20eac031805d0046004c71183b7114e386a1d9c5030fed07661dd86d1117e1dbc2ab83ab00c6008c00981d9114e0ee47d041d98da2) (ReplayFast.packedGroup 6 0x23965de8c831a120c5c8668308913b424429086c30c4a132c48b8309055a052409e8faf11ca1ec449b889d16a62e6c1708699134a14ac84949378702245c7858fab126e3b7c5414937969a2e3c5b88b8306c60f5c4d081251d9523961848149027a3ebc47289370932126c69e4937a122148436186250996245c3588d3b126e3c4439e831715ad24de69e893717ea0b8434c852b21262752472cd3b11ca126424d8c7b19f60c5c70448e5a1221484361862509960c240a4813d122e1ac469d8faf0d12239476f8ac9062e3c1c39e87b50dd6242e270852b05c123964ab852b05c2242c47283171ef5255e27087b51e0e2f1c63d86991e9204944da48eb807e34ec78588eb217a3e546a48d6b1f6a347a475cf0b151234ec78589dd12ae243c49388eb12861abc85049dd8612052484885210d8618947d782e10a563c2c4ee8bb71ace125c6a34bb79e161a245678f07160a1e8424b90b91a15277684884cb122e34ec7858689176e1ae433486af1faa3e4c6a18d6713ba1e9c80c4bb79a763c2c5db8c8f1a8e3c4418b873c976f3c2c56786891e0e1e8418b8d3b1e162c1485c873d12e30d9465542e18a420b8436347b189323cfa128c699220500fe8588f0b21223e747d785211f123f4401f81c31f1e0cf419f813d02e20c1c17a8fc304fe0a9c5de86a112e214ac84c84e10f621e7425585bf1ab900fe7e4869b177a1a8434d8fd1176e0c2409e90910d421a6c7ec85fb1fa21ac43448307043a00fc6d58ca51e0e0c5c3da87dd09c21f4c2958251210100fe3588689219e0c5c14687c10fc61de43d6833709c2068c29586cd10ea0a1c01f4bbd8932126c6a04bb7977a16fc5db4fc9a1223c2c7ce8faf1f9142666b18c1713d642646be50cf8b7e327a858c3f31e1642447ce8faf1d063f2618481711f873dfc3644f8d846e0c1a741c69b1b171a8485885bf1b15027634281491e163ebc848903908de046c0b788750a76132c7418fc3013905c60a4867b094e008c04c8357013a3e34183409d8a4211bc2118171013a21d429d80d288df11fc23780d28f671ecc7e450cd827a3dea865c6871d81138e2ef87b309c53dee35785051ef51bd62bc86f4a193186c1b991109ea73d4c01850c58a122c12861c1251d21424608e9090a12f126c84b50c183ba0c1a85ecc91062e2e9a602c2b91f3a30123e4c3670f9232227d6c60d0bfe2eea602c53505de16f47d64bfb8d221a4c5fd4c038f5a1f825a7c60d0d12300c6c68fbf0dae3f443f586711a361e6c5a74be3980a3f445f150b986ce12ba85bc6270d9142d676f8b8ca16336447e88d1ea15b172c6af50a38b822cba850c3171f69427e2e58bfea12f1a640929096a133126434c9092a123424426850978a5a3d2284ac2f72009424e0928f489ebf0d9c1b28cb29cfb39f46444f499ebe1382203c6af080d36be15f8f491b5d42468318cf30292423e70890790a8542362818b20a1171e9c25f5087824a01da203c3d7080d1a7e34f87d8a10b118c2074f5d9eba17f430185ff175d42062b585e0a0ff14242808cb8a0fb1ac43578d8c9b071ac43578d82a0f717345405079a06a114c70850778a8638427afcf5f097d41d622585429d43323418b8ba088db11b47504147828e41ce3d985dea0e300bc2535039a06a0a1c0df4f0b829e0c22704c68907ae1ac43f18e091e1640e276fc3d706ce106c724879f027a1f4c76f830c9f6b0d9c7da4eed8f4a1f8a775c3671e1134ee7758eec93a72fc44e981251a753d8e24d852d1ec61d02837c665201e0f4a834c1d3075140e63d687cd2071419e14485dca0c7053c67950618a1e2bda783c6af0c063c1a0c9c6910325417e3018a82a0bb189c295878ea0b7034414385430d99416635086c8a0af0a34565505388820fba828c13d19e541363d684e0a08f06c40395045862e3f5a821c52b1c21410624d852d203540e61eb8fc909c619cc29585df0c4e1e3a817c37b0b3140a62878d24a04f0a34568502588960fb280ec4550a56152280bc63708ea197236cc56f0b310abe2b684190db2087415750158c3222e2769c6190b3934562958ed299ff345467f440589320f5c1b0846109521014806c78d0f3d0e5e3498396a01714ac45b50078a561b2a1cbc39708353fe680a903e9fef3fdc307860117293fde682860317051f8624c87e09fc312647e44d438f361f0435886710d5e3f842544cff99fe142c2808cfc99ff33fc2828d428a8f15bc2a34fed9616172456f4fe19a360d8466b48fb807a23ea7eac6b10d5e351a7ddc6930d1e2fca7dbc5090a0636027dac4970e79206e01e881a9c93140c7244fb38ba226727cdcf9b060d3ec62808d489f5f021c1844fad8e86052409682e29f570fbc225844d0f1d3ea62b686290bc13e9e183833f04fe03bc1534fa3810e02241854f9d82960c227c4c74302961d0c7c4814902593e6e16282c700613e5e0e6817e9f1f0c2c18480890cfa3e3a76cced90d953e5635886af1b1d3e4e35886af1805088e3fa82229f2309fc11b4f8fa04a0c2c7c6c2870d913e2615f86a31e920bb27c3c54308a61b227bfc3070bda1a127bdc7e30f5a3f22047c50b011d34d669a86010c0617f45c54f7388c6118466c4f619ec2180c2fe8bbc9ee33dc4300860317193dc65dd860f1a6d3dbe09e8fc89ed7083c7b4c5bb0b6e3d9e22883a09cdb)) (q (ReplayFast.packedGroup 6 0x3f2630e82689f87145429b84f684330a2410c4fb5837e43dc19d4fab8a2238a221ac52d08693e9e28680729f3b19f435643598cfe13dc27d835920493bbe3d1879b0efe1eec19b8eef0a9d3e5e22583ea9f2b15dc2db4f9387d213d21a7c2ef069d3e2614e833e8ecf1d9c2704f83a08601ca207c6b303560c5420747e58a1e1f9480690129ef7181c57e4f6f8bfa180457f4f55832a055a37fc0550dfd3cde044808504ce213279acf371e6a12f47474f498ae217ca79fc6310cbd3cf631885f28efb145c3be40e181c201aa762c57704c5385e33e8f0a89233b142488e169e3317bc1f64f11827e1d02786c0cb0192179c3224f0986f2379a16cc2b1063a0b62782c61d053a197a775c4b30d09098e30b82629dbf0bbc4b940b187de186c78280b09d0716c45824e2186323882650c611194106062ff81809ceb17fc8404a678a46432252cca6714b1258e2f78e748803187c20048318c2a20c20fcc62103f1065e08281968e0b00bc382418981ae06222ecc6af0bb110b63448962884b1abc2164423884a1b042114e678d123cf26b5c5151ad5382602790110241375e0d48d8c9b6317ec04e46438d42190c3644da980e21b3216fc63705bd36362838499095640dc396472386760a0e14187229b17071419f4d6b8a6e15926b3c1ad0a1a152a69ccd391b56181c69b4d398bfa180469c4d47977a0a9a5fac087010a2fd2214c085011610a263ec087011613ea639c57306e21652638cc7118e6143c63e4d438a06143c48843838b3a165c2b983829a7b140c7844d1b8d0219e417345af8b5e1a1268ac50b219507e62ba81f90b2d342e161815e9a0b15d45f1429984da09bc14c823c990b05fc08b8c848ab70adc2ad4cfb8c662ef43304c718a0614146384ca18c5e17ca647cbb70cc53216043803098f731ec6a8850b1a1131ee284850f1a4d118630784610a16103a602cdb11f06399c1268f5497eb02dc0608f9697c718642cb4be18a12153a5e3c0b701860a8a5dbc0d1176d2ef613f82830be52eee13f82348337066c0964bb9819a41925dbc0bf05452e9614e826e97470d5c1f5414d8a3625c427b83ed029a400a5cdcbbd1e3235225cac1171fb92d3e3528b4f0d092e3e0888684971317dc31982349707165c2b9857516ab045c0184b5385760af40184b4f85820b0c0184b4d807a2162582c28904292a2633684a8880b180420249d5863a0c440e049a583fe09ba4d0c04f07060adc04c41098212042c34249718a3613d249bc1bb01a6026c4a64925894a13da47dc687124923962328f731955223625183ec87bb3fcc05883dd1ff51b5e24c8503122d11fe01e888c872f195436341818ad6177a01fc11d007d05c6860820482c7170c6d4406d8b9e172c576403f82c601b40c0909102c600fc29086c30c4a0ae47858171215901b684881c30a4201b433e89710d85060615c8163030201b68488bbf038614840a48307067e0a6c03682371bbe008481941819e16058c84885210d8600fc312818102e330147ce9091177e070c2908f8f02e20c1c19f8fc304fe1a8411b89a11f4e0a9c01787eb017e11fc3cd83f108460d742e0841b164906066028a9f1f7e1fac3e78f9d0bfe42445df8f8f02e20c1c7e1821d0d42420458786291615058e15c89a5007e3c2c84886470a423e243618fd10bf62d540b186d711ca06045c48b5306ce0e5a0c0c5030d621a2418b8eeb030123965d18d1b0a1e2d3a36bc5210d8617ec7e886890d5e23942818edf1506060618b86d70f6e06043488be091cb148436185fb1fa2191c54488e50d5e1a2436b8f07126e2f8a0b1d0910a421b0c2fd8fd11f123c2c3448fd502c62e544ea86d717e9058e29086c30bf63f44582816311f62e3a0b1cb83169a0f5c7df87eb0f5e1f3c0b1821d061a1ec47b74b8f8d120c5c36b8f070fba2f7c3da87d307ae17040b18bf3043a22dc68a830c96ab2b2c56b8f0b159e3f4476f8ac8934b3d7401f8f0b1349275668285051a8d26964d289d516aa140c2e58d8c96ab27547c4868916aa172c83e8c130dae2ee25aac9d50b9632824eac9a513aa140c2e58b2893bb0bdc16849d59f1226944ea85cb174a2d5424c8e5b1f7d275635786892122172c3358dd715b126d624c8497190926962e58b0e934340fc3488693213d00fe15c803e86cb0d9c1b24971867e195c36449578a6e0e8a49bc7a12171245e82687e291d711dc26948038a06125c401409d8a421b0a01fc03f013a23aa485c90b0a061414684490b9a92143c68f48eb9e1623ac28188fb8a0a2bc2475cb0511cb143c57a409d807e027447285031f921a847e88d5d0b7e358a472c3f31e16362c7e4409d9e1642447ce8faf061205c404e84cb11f6140c712409d8d3602720a4c14906110d961b28cb4913b0d9c4b842af8c721b2201fd0911f5e148401f82af03863e3c19f8149060e09fc11b80210d86189432b90230d1b14ec36642af807e34ec785889d0d3623945de89171e161a6c7ca86a10d1a1a2448582af1dbe2c02157cc831a12357418b83d71ef61f8c09e82ae91cb1a6c7ca8e83217a35247da8d6a913b00fc475889d11ca245e5cb90b517752396475803f113a2ef43588d3b11ca242e6b08ca31a6e0c5c78648e591d600fc44e8bbd1a7642447d786890a42239476f8c79123e3c1c36183090f6a189409e81491215) (ReplayFast.packedGroup 6 0x540608085004e00740148c850a4e1dcc0bc85211f461d2c08e894110c60bcc34383130bca0c9c3a2890c8bcb24a41978950864f087c18980c5002a03040428027003a00a464285270ee605e47d1874b10c60bcc34383270182022c04483d7010a031400a8027003a00a464285270ee605e404387870bca159c37d8596818b031417987d70d4e25dc26844259f7e40b417f424b802a009c85e90c0818b030443180c5049610947d18771101e21343fc88411066211441d8847043e0c4c1eb8e22901f1ddc42b47f990b63e8c3a582f30d0e05e43ee87d3109a217c3fc895311b6176c4b747f990d221dc1ec88528ee3031412584251f46217c41580c10116021c434887710a6204c09f81a907ae3b8a2edc21f0bb510960448ca10c91092e3fc861921620314060886305e61a1c04580891f461dcc1258771101e20cc41d8847105a087c1eb83131e5e205442181b1084a20d4313862d2181205630c845e8ee33e8c060808b010e1dc4541889f102a22241eb813f1dc606ac22f88968ee33e8c060808b010a207441180930ee2206446e83d71cae06ac22f88d88ee303040428087027e087c72088270356117c3b84823919e087c48d481d9f46022404385db119e207409f8edd0356117c48945db811602140448087012639a472283d7027e2372125cfa3010a022441188411222225404990c91c9e06ac12540c5811602142ed861b084e148c062888f05e5216e7d1831906360c544648bf51111176e17986a708f2176c47e85cf10fe254a2edc47910b60bcc062847910da11547d180c110c61a9c343808b0112021c2e485cf10fe21144b688db104a3284207813f035625bc77185db1db921fe30d80c50852135a431c01d010a00a400a802709fe25044318c8510821414280883b018a210a431c50d0a0e37c406289508ee30bcc0448967216232844b085c112c910a6291837d08511bf604280891fc519266fa82f282f322f444c8a828183030405b8179039a071c29086fd102e05e442b896b018202dc0bc81c7039a148408e87710d660bcc188888b10c625ac0bc80c1016e07340e3811d0ee20c4437e80c50c921acc179868710fe12ac257866d11e3161c714487f8f4236c43fd46fd92d605e406080b7039a071c290811d0ee21acc17986fd10fe0c4444585cb12b624f433586a891171a1c4a989310932140c25586c30f4217ec3fd487f85e623bc2e588f08dfb25ac06080b702f2071c0e68521023a1bf432490b10ee61d5c3b886b305e61a1c43f88ed11ce222c6a1c49906260e3a43fc96b02f2030405b81cd038e148408e8771062242c43b987570d66068c17986870d7e1dfc43f893d01b2224243fc6b306221d5c34387b70f3a21fc35983110d0e1afc3bf80d911ab19ac714487f9c3212aa3b8cfa305e6234446b86a90d222352324cd43125214144864179a1820d3c0138bf5002a0814860817917ea0d3c0f78fa312d6205c1274179818202dc012801502f2072428e8120849f42c4179868710d221dc43f8853109a087c3b885d10626216c736885f07ae093c282864908492fd66e182f28e9f1d3c179496b804a00543eb812112ee021c045851b09f61a0c33d80c1004a04b405b81cd1f5e42fc3ad49418fae00740428029004a005401381210a3632123a9cfa30ea6237a479c52b10791d4e4b585010d6223cc5fa83110a4a149c4a089210d160ecc3d087fb1132182c3a94f3787ae180483984de8f8b186c3e24ed185ea086a75dc6891da10bee0458089010e3cbc17d8ee28b6b19f434085b48bc718242f14c05a13a0bfa441cf39026a3aea041c3b501050bce441869f05e621467d1885285e7024416780c305e6215c428831d016e02140448ff1180a3cda179c2f321813d9628683150d6606b47b250c991ae087c4ac50c19f461d6a71cc50d1c7130160428089180942f6102834ea17312ec1c250658d4215dc83250b58c3e16527a8c6af0c02144c3e047fd8d423d42081c02d0946040c3fe84f4989329842848a72944314342848a5a943f2884624850d143d28862838501144142c6044808b0019111e116844704da03bc0534fcf8d5e17f47144417882e02ca73cc4850cc9138e27183d71f9e19cc73c44e38c020f5c28284e2a15b08b41198204a15718c481a50a1843236b432f472385ea1c8a83cc199032a3b62391d0791c221c8c81a4305860a00cc7bf47238e460cf284fc63b0be5426618e86b306223f7a849c10900614206081873709e941f6114830ca0cb18ec2da504d808e02b281bc62103fe22e2399c6210b2d0a0e2298282883f18ec3c7417b833a0c2202dc6a10c7616da02bc17b083e1884399405580aa015c02d8de2a06714542908158875f126c48a430b8c2e08b418583070d02044c1d785f6994315dc65050198c3e1672492c1071249035e06b806aa023191422986ca847b0a1c11e444388860e9a806c2ff063a42aa801cff3167a2d242df8b429fe73fcc59d85c5166d3fce2e085cb16813a160f48234873b112c1a54187830e3a121a3c347086e0e727eac6090c0a2de2246c0bb019e1232180c2b106011ff60ce81568893067c0984351810201fc72242858c2e0272109c1e3050a084a0cdcdd5008602f47f5410d821a066a079c0f3039904a622483510751003e026910a801704a41ce800b001e1ff27a4c6131e91))) (q (q (ReplayFast.packedGroup 6 0x233e34e8e6112ea22e41448dd49193083c0f648098562202245ec68b071d229e3518743057e39aa452c507027e245a450c35d095d1e2e345878a80e301c419f489f86321eda44dc5110dbe121a441c51f1df905a604981688ea3220c70642558636024c289875104a91c6631d80750bf2185c38c42e58d460b9244cc6890d1632f244bc4d10902134a44ac3751bcd20c61f19081094a048402780471061093602790b8848309341208e32912303e40e6488b9e3e3a8c09a8df68e5b3e741684297827e0c540d4831d0e5a0a5c1804889824a36e2443c3d70f66177a43fc2830d9516ce30985b290ef408c19f43639ebe330c1b18d068587195c36142c18d020b0c16087851bcd1906350853b0c821b1a438c37520310a0e19e833b05061b22436c86d141a0c44505486d862e0c4c50d486986360c545b1443d8d1610f2431c15702ba067427a4853856a3b2a398c8530e622be2126c08d04823a6c1268eae90bf006401581208e631cc4429836115cd216e08d81170de9215e12682431ead214e4748730801710c40054851951240fa1f8c42b0a320fc4211484d8d421b2a13cc27904f63c6a123cf171c9a091c78d4849985206c460c444188820faa37cc21f0df1211e30b86c2908b0adc2ad8f528def0ca40ff86f69087041c0ac4195820e06540ac484181da20ee02380a6906b074c1d248339f0a1ab2416c4a509463f72415c8e51ee63472371c6110c2e0aa219ac31d05fe1b8c19a4827904e16fc2e38ae6904f2ba42e68b368de3170c59d41638de230240b185cf0b92366a0b1cc0902c6368a369c6150da5058e2c18c0902c5005e01580170409209635983151c51208e19485989043185c116826c903b40cc36148198c363f2a407c6310d9120063178ec484bf187412f47f98ade40ba3fbc66d0cd21e2a25ac2b7069e0bbc19d833d05ca013425a478b8a220e3a0e7c477039d1e1e0ce90748ee30afc6854757960a17ca3a7c29d067505b66da8db702d91c8618d860f1dcd094e18d860f0126144c12946f98bfa3ea237bc6210b351b5e24b83670a1e12a226dc3171ccd0f6e62485110a1a354206ecfb71f62354204bc68b0dad001e21980dd07ee136c0a1872120da1e2c37b83db000e025a378c6f10df2229c67c474b89d605622f7c27f18890eb621883ad100116ce2b8859a8b5f185c137405b8aee016a2d6c5ad0b661a122d1c5ab0b5d1576352820f0b6d03d607a83d289db0c44806400184fa0002228c4510751043e0878b8e81eb017407a80d289d302642ae434581c601aa004c287089a17bc67883ed07de00bc27683b9046d00062d184e9000200241a247458d461b243188dae8c671abc31946fd809a048237dc9cd149e345c6808c751bae30d2120c6fb048e090471a46fb9c62090c74e464989363cda319c6b10d6631322f2c4511d0616c401783a880cf14ec03344e984fa43d20fac3190a1a07d226ec15319e510a618c8e3888231a743178f94864f36b41098ca082270c9c089439189320e4426f44078a1214344fc4327864e06c40d589f2864f2b440d489fe822726544c481ad12f503de089815680f303dc03c42fb8c222ef4319865e85f30c641888a1c85e7182c5b741f1836207c42a5424f862e0c645074245882213a41ce416b8a22144c68140c58d2223ea060c50b210900762a78e1f0f79005642882f9003a091406280c105e602140128015010e2504127895b0ba2171447e895511721b643c383790241007600e8850804f0c4c10f828d2019007635882452162031406082f3003a02140148015004e05ac17d88490ee6321408e87571142148449e8313065e25a217dc16b05f2136412290b1018a03041798085004a005404385c505f604843c387730eae093c45c859d126a226c1ae83131a79093e1228773018a07bc12742fb823a20aa0b5c6b1048a42c406282f30d0e009400a81610a0e0c5409f81210ee61d5c3fd872902d6092c17d809310bd0bee3b9884c8497187c2144245818a1d3c43841798ff61ca40b340c581820bcc0448941048a03144ac90b1194226c44a940c585e6031400a80c1010a009c00e8029190a09142938fa30e9604744318687049642c43b988dd127205e46a1889e849709140448649194221da122c0c5002a03040428027003a00a464285270a423e8c3a5811d1282218c1798327048a0bec11f84dd0626092c2f288ed11c6239c20388ee8bcb0c4c3438f070fba1e843e986fb0bca087c045808907ae0f6479788250362258237dc9110766243217dc327018a00540608085004e00740148c850a4e218c17986fb10be02144a08fa3023a0054013801d005232142908527048a0c443a586010bca180404289411f46047400a8027003a00a46428527048a0f5c1888015010a009c00e8029190a14847d1874b023a1a1c3e087fb0ef21e843fb8821125a06c417d83328df7203c4264245802a00a41c3874b0116022446888d7119e236c24c83670c161f241eb8f8b0e7a07bc12286fd11110c9e062801501820214013801d00523214293811d1f46250443182f3064e234446b88cf09320ecc1eb87990f421eb43f984df1f7e14ac41e88a4864f031400a80c1010a009c00e8029190a149c3b9811d1282218c1798327112a2a0c44883d7076612643cc87a10f5a1fcc26f8fbf0a5620f44434327818a) (ReplayFast.packedGroup 6 0x96612c888085af0964265888084b30ba43508a6304b221ea154c5fd1fa509662e5886e849b028c311826e839f1b7c2889012829b0c440ab40018002204202bcfc50fd61fd43cd877f2096121a010c2590551000602b809110aa09340e782d7004200044b988ae80033efc3f886dd029a2f2421d852b101a007c009812100be018402e888b07561344491852110ea12f436184550902377474885fb1276037c0d287910002194a0a6c05f00ba3efc3f487a50d26124426889230a6e0494493849b097d008616b81cf00be0174126809100c2008424882e309a22e3c29b903f0d52250c3f488b5092e049433a4021803e093400981cf0242024426885210a560b5c02b80610d8621d423b8021056e0b92010c023002600845c7903f0d521fac3cd91150dd605344b885e78bce1b32375c943121e11fe287848685af093404884d1039e0244126893f00ae0b5c281850f12ba247c196c4771ad50b5e126801f0026048429086c30bf60244126893f039e253c24387a30e2a1e74345885500be0174030888b05c61d4446382d71b7a04dc19687b6839f02440e7894f012209340e7893f018e02e40e3817708fe04944b988c688ff031c05c81cd0a8a068c02b83ab00c6017c02e8ebf1bba04dc71b909b0e1e00d4761879b0862121c28783ce839f031c05c81c702de068c42a81cf19e61a4c81f87f30e2604dc09289d511a5073e06380b9038e05dc0e681a3049a015c42a8973171e22cc457903f092e1fac3fa879b0efe121c256850f06ba22ac0e78819110a0364461424d80ae031c05c824d098a0732126c05701222154030805f098a047443581b11d2209344a7812505c6231a126c05f10d606c4748805d17920184445824d12e62e3c81f87f30f7e22cc41784bd209d093609282d7107e0c640e0405781222154030805f00ba00f4484805709a6047441b881b063206a44458e9112e622a416b81c080af015c048890910aa031c05c81cd038e04740d1803d1c4a25cc4548fbf0fea1dfc375847f01b20934482850f103223d2375c35d088a1bac31185610a99093601e8fbf0fd61e6c24388f880af25cc04884d30ede031c05c81cd0ab2426c0e3881b034600f412689011152024448488550196018402f802311f2049475e87491d860df402b88cb11ea38dc6ec83f707d61c023b7c05f00ba1dbc71284bb1c1e207c40d476f8122242401e88a90d2640fc3f5879b095a125c47c424d8046160c126803d115201847b6805f1d7a0b5c7cc46eb8dd61dbc47b42338d06156c119830c971f1a4434988b297130c4c18a8a128b772bbc59e85c3168516d6340867d0d0616ec83385b495130c4c18a8a0e949f17c42fb82871d09292631d9034948f1124708493386ea42d20edc57503b6165a497cd9f1b423b246d54087810e390a036c92f00da24cc59d492f969224bc5774a2d849242b2277c4ef08962e8a512c3d71e29286e344868b1ab1283682b8a84941718743b649b98b962b624a0c3151281214e342855b894a128c018418f982e329418e8c608087063c021435786ae156a021c2cf00850ad63b686c10ac9066e15a8853137238f2021c19b056e066c0218feb017a1c9c35282e693730ffc76b49b1a01e441c1a041cf8c46073a25bca4714aa2924525890c883b2d2454a828d15b5063e08290b30259063625b8ff4830f14142b686291e6d02ce20e80b2830b31b452181ad19c5060e0c1818b030a063c7704183830e060c0c68e92830f061c73f497f8aae1222498c93114a614346924975889a3c623a0c52d09361d0421a84bf027a068c09181a092df28242e08a0292db0174020909292d7144c2878a3492d332bc2898a3c884f12742528120850720f417782828097147c23e8665084e03bc02542018c4208040fc8784877f388428683be82f30c640bc404b884e012c210496792ce34bc3078bb092cf18343058b8c92cb3eb45d886031b41221e24d813f110d258630387e292b71a8c46249598a563f5a115c22b03d925560d58d8c92a706b409f876092a306740ad494189321acc1c74761863a1d840ab47e186ea092203ac63b00e91ee63f087b91acd24f604681b69273119421440f181e209ba3b3c31d06010a0610a873b0502099a100c595065208042ce43018a2204fc24c8767060124d62868ee49263142c2898a70925b0aac1334157863a0c0207bc0f72042055a494caf90c0a2bfa2f5c9c50bfe271a201c47d0cc90ff62f584f487f30fe41fe84031cf516de340867d0d0607a470d823d0b6d218e43184fa8e3315dc38c46f18b8e1bc21c8c5030721040e1ef8102875f14141d747239f461c8a01fc583007d246e066905a836f14340db42d5886e0b52489c6232079244614e8fc881af00d406b420984123c32420c6111e79105e30e8ba4864b145c19243d182ee210203cc3d100f106560b781948493184c124435180fa0d42078c0f1082d1c160148704921b1a2c76048fd8d16289247dc61117110a6630e829884471a1c11147c98a1e1f22477c61119f51016281840491db150478048e98b9e3b3a473c6011fa51e1e27987868e9701348244175833a041c0ba874a91cb23940d581b1145923964bf89b891c7170467741f5835a07d246ec5231fcd236e30e871a91b30c7440444f18d0619ec36584f10611235e15088d18c3239e2249c4931f89)) (q (ReplayFast.packedGroup 6 0x1fe303860b19d501ae000814f0746046c11940358d5e2bac03f80350d36031c03582b91e160c24183903506160c1201ac6af006a2baa070ccc506ca33b201ac03501c21332071c0010ab63e4c01840e1818e145429b806b0d8606fc2f486cc81af04043424035823e031c06b84c7023a01ac28b88ed0d361f5c24e82b90d0a046401a81cb0d5e04b408089c7199a038c6dd812517b20bc468d40d7818e127401a806b01c213544ab8fc3027a043c35b86af0d6a1ae406b410f818e145c36185370bcd038606380e106490406000814481c7239467040e18a6e135206bcc6b19ee29044e381a90449032e31d8ec4819314dc36340c78d622b8a01ac6af0d6201fc01a853719ae031c66d80c9000201fc01a8537018e1ac43578cd70a7614f40358fa30cfa1a84183823101a6071419f9023128e336201ac6b1006a031c66d86af19ae334403f852b00d61adc33480cb0cfa19e436283090f0e17c47fc86150c2220aa065c6b1006a031c66d86af19ae0326364880f0c7633642e28cd4818f0004391806a806b00d435786a10d9218ec575403580d600d4054c0010e4502564138aec806b000403f85410a7e01ac7d186af012a33dc01a9023017100d601a8162812b000403f85410a7e14ac0358fa3012a408c19f81a3015202e63088f3e81531adc3578ce10926333204ac6af02c600d467785c519e900d60358613006a1b0a03fc06b109a0254004807e812b384435786b119ae336c66a91230b8a336203fce1109a90026365867b109a1b346f08ed902aa054c28a84f5103a384c30d800880fb22dc616406b8d662ac2031c0011bda0e8c114855a80c318ec458405f8632141c48b405d8002046c5aa403781f238aa00fc10f02590006000801f05ea024400fc881102200dc435801f109e3efc3f587f30f361c4c4328b9d1c0a04dc43081ab023a20a202bc6711c9500f624b88bc807307fc3108132806f220401b8b4d10ca3f143f5879b08ee2174262847f10c100de031805d169a220401b83d3098a0d744308865092e3f143f5879b095900de4408b4d006e13441bc886f0b8221cc17485cb10f500de5a6806300ba0f4a01ac4eb19e5008e18a88a480430c54180401f9dbe0002009cd6b094d001628a8458800320444328b4d0026131443080010346001412c8b4d0026007c3f5879b0766121c2878867065a2172000c86504b200140108b4d00261314439868f10aa007c3f9871302761fd43bf87eb0f361fa4000803d024a21843438057090e125c13d86bd0d6e075c2568207066e00e483586e501c1007e81f8fc50d1e2522009c2590d4e001c00f400184b21a9c00f8001000f04742684001804209645a68005018e018c03080012136155c2408007026a3c8403e8f26800f018c030805d1bf6380425e80128003007c29080010346001c2958564802725242e2894a800f01740308021000204d45a684c51bfe21540d781a300be007c290854504b2032c05c80231c021b0c0038dfd00260fcc1f683eb0c2e13cc054401380c20174002801f0a421b0c6fe82091c06018c6fd8545007a119c3ca9089002624641d684131bf1004e030806300ba16846fd400780c2018c02e8dfb007a001c23387950f2642243c4834705aa1a3c3548860800f02e4030805d0046004c1f983f507ee37e42bf8dd28003008402f801f0a42151412c8005000200f4030800700fa01fc01a8f2501c60b3c3618f17006e0f3c1a283f30dca1bbc3c1879708d602540358f22812b032c06480b900c2008c10483ed1e521b8c3258f1c80d717141a340358a8a05840658061004615647c0816f02ee3bd4731818b020200d406b83cf0dca0fcc1fb910f00d63df203fc06100ba37a42ac8e0080fb1b4401040078a8a0584065806300c201740118f771bf63c842ac8f7902de05dc0c88ef11cbe040401a80d7000e0f3c3728f7507e6443c035c3eb09b2050a02fc06300c2017402f806b086210cc6fd8f79026a1564790406b80c6018402e8dff1eee04d421d8f250ab23e0202fc0c700c6018484d855700be04d4790843b1e4d017e031806100ba380421d8dfa80432154031806100be0084753807f036221ac035843b08623ab42ab8eaa80d7018402f805d0042376c000803d10aa01fc0d78b4d036221ac1678e99006e01ac37787970dca1e0c12c807d0d1e40fc3f5879b012a0b5c7554095898a018c030805f1d4e0f2c24084771d4a17141cd893b08fe247203fc259092201f6002887280430014439806300be017401085a51bc5008642a8653036206940d7800100c6017c010807d006e01fc1678e9e80ff0e64432407d807a01ac373873504b20004031805f0b82169416781d11d3d008612c88550d1e40fc3fa877f003e058401e806300be008403f827304ee01f42d28e3a80fb01ac37386f300fa062404a86ff062e09ec198427780c6017c2d28e9e84e70b3c000407f8002017c01b8035059e38c2010c86b003e14842d2801f000200f406480b900c6017c16781731d3e3a1c01b807f0dfe09cc13b827d1d6e3ac476a82c30041194e12c84918d1e40fc3f98713026d0b5e2e2846a84b300144398881169a132c2648d79018e02e40e6800100c6018402f84d105e22e7474585a51d29007e00f801302422d34264800100c2017c17b82b70d460bb2002c03d10b20b5c12c90430009) (ReplayFast.packedGroup 6 0x14ac29b880319a50d167f3824e865b14b4249430b8c16181465943018bfe181467a424f849e28a418d8b6485ff18343028b7e85e714dc1e142e99fce0d0c01f42838a06143c65541578a6e018a011c02309a6055c267427d8a6e3f0c44684f884f718c40b086d284ef0c4c71442738a36116212cc311062a28a2118c60d05e5082e30585ff19610826288850f1465074628681ad1f050646288850914750606048806c82af14dc708409798da0c4401a8fbf063a1fac3fa81c10ec6399c3bf818505fe2dfc198821d05161f7a04ac73d0cda38a2046c61b2079008e0118de5011a2b7a03ec56900f9023613b82e9004602541418899156209cc34f85d715c609f4563808d19be2f5c4a98a3e811b126401a856913ea04fc03e8bd312aa26aa03ec2b10d2e382c0ab4023812a0a0c30d8899006a008c03e8cb9184632f45b882590c1a206465d907f0ff61ed47ec8a351e2232da03ec02300fa02541418899006a023413b8a8905d2296404b8cd319b62dd430687b70fda170466a86350c5a3efc5e8409784ee0ba452c8899012a0a0c03e8023011a025c0c88a4482cb0774420409784622a2404b81650c36060436141b78cfa203a0c0c49903020bf4105418185fa07420b2c499151200d450788390c1a05143db8d3d142a161410440978c361b0c5bc8a3d1282180c17e8ce8811b00d44668c2b184e30cc5ad85030c1a3f4450e831b028a381c5e0402380fa0a0c04a88991fb606040468cc11972308c65e8cc5146a17fc12c8507004619b4412408d812a0a0c03e81811fb60a7430d8899006a025c0b28cd319b628e466b83150a2217fc0468cd10ff61efc2e08cd50c6a22dc80e866082cb059452288190323272c4aa8ce482cb059444c8190804700d40e888f30045060614e861b0c621984361840d03010646046850309321ddc11f8145060206440db81d10bfe17ac4aa8ce083a300d43db80230a56170445b8bd719de15ac10441b7806a074452082b10d2615ac47f4191862a062e2e0830a82cb28f440c827a812f0254141807d184e30ac04b85ff060230ba04bc4991fb6287401a878b011a30a47ed8a1d02ca3092046c47d04bd01f6141807d032232f203ec283012a01f4174809704ee29640998899006a02346698cdb18ca2dd46688a390c1a06b40db408d8266226401a8499065a02346378b65145218340c588a4811b02343068a0f16ee04fc3dc852d16e50cb66338cdd147a04fc3dc852d199509de04a8fd10505025e174807d0506025c04a4225847a1b2204bc277047e226401a83b904e613fc180809719b63194668822519ae06b42ff81b780e614ac2e088b719a9025e44c861b1fb202342ff8ce1148233dc635813f0f7214ac45b88e2811b1264139861b1fb200d404b8c6f148a339409f84291a7a1f8c35f845506ba1eb439584e5011a06da04bc2730c363f6401a832d145204fc04b818b8a5622dc0c5432d8932186c7ec80351a7a1fec1ae87bf0b820cb422a8345114a10a42958f44868b28ec51f900b0a910cb601a86bf0e561f8c3d6861b1fb20c2c09f88a509ca14ac1ea88b7084624f466f430b8bae28fa180c3b905fb18c430d8189081a197213bccd319ba186c7ec827714790ba6141881901290296052801b1ff5082e30685ff16f901f604a82830c3622646158c331832082c5ad83170c1a0ba46148fd9143a06b403e42e998560254141820b16b6309c281847d0a3e0ba46138503006a0c5c30684990c361ba439e85c117820d746168421116e0d5c7fd42e99856183414180350c6218b43748bc08417309c1748c290c363f641058a1c80fb00d47d3852b0b8201f2105c1ad0a061aa43478349185a402c10542e98a3e0ee216bcde500d90b5630a909e850701b46f2828282cb14b41d9852f0f320594601428395be01b404a8899156209cc048828305e22bb401a8fd505aa41ec5718ac715360a34281831d1fbd0b5601a8cd318ce2de45ea8503063a178a141cae30c463f2c7ed827d0506290c671895513910a0e24c8fdb04e600d430289f52086229213eca3d04f7337413bc955138909ce1888133062a3f6c514425986260c545b88fdb146908c635184b4844b2dd47ed8a3883a32d2c7ed8a14811b02341ea84228147188c051826c834b2f6c2e58bdc8287050c6364095844a379456e8225012a22640e88cb9197a42ac6608c2318c6069424d8cb6834b0c444ac83d7062214140d2878e83a3089404a8899046242ac12c8ae306ce182c0bb81d118d509666138177185d08c62eb8c2b18ce0c4466984990a1e339c8558ce90ada08c44ac878e84630f5c3008311006a19ba112c095040f175c103420985621a4c3ea420795ce16ec0ebc5c115d107461888d3c835f15ac1eb849906ce141451286d711fa1e7c17e8ea8834b189c75d4191998a17042eb8cbe8317170463441898c2218c40c0c5f102c319e4407409595ba2b8c0b0806d012a2b7c0bbc3d70a0a0d9c24c841b0f3e1e643e987ad0302417426f4095812a2baa0b0c09500da2ac444c8cbd19d2058466983d709321414675803512c23f5c3e6852b0fde213467341618002240c34d831118ce0bd443f414580021a8c14141438b9631ba09dcc2b1862172c6194135805641c2087d06500b63f9438c4095821e292404a413386260c445b2410f82c6031e350863b0d91))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc46e8fd485f3008c2638cdd138a06a46658319006a08cc6e4815705e204c44448bd48303025c0c08cdd19da121c51e8ceb006a058c0e0830101963f520e0c50d035a1a1c18c822308521dfc3288336830333b42438a3d063233ac01180350a3a332c4e2869103523a5c1468b791fce01fc4b48e28812f025c0c041a58bf63ff418540c1835a1434060413b938633245e981a921850306821842c812f025c178806c812f121c0118097098e11cc5638259034a1a2412c8035018204ec1ff831d028624d457241a58c0a30c46678ce3139211fc5ed4143947625f423f8a368277136401a8a1513562f4c0d48f828183096401a89af18520cd44248f82812f121c12c80c10276025c6768c67147a33747638bd4812f09643448097034a050c17c831d03810ffe50a850d17a50cd650e850d1851030601180c10a46121c12c8fe702c604ec32083ff08de24bc0d2814305620c7426f85cb139629145c081a9043e0a3419a43ff8c760ffa26fccf9199e3b344e440c1890e008c03f806d098e11cc1fd868904b22ac456380c109b30c7426c43fb87f6144c2868cac89b300d43e0877902260cca060c0c117b50fee51d850b14650be612c803518de339452283fb126907060e085cb0309096617c825918310ffe2d483a120c90fee6198c6f063a2f72180c3010bfa33a21fbc4c70395071e05f80cf038d01fe03f830b195d0fd61fd83ff07ee0fd473743ff9f3e0ffc73843fb9ce63e941fd8fa0899b14f425ac6450d99127e0af84918a7a1b2a060c9ab006a2f4c0608bce890f047401144739856319c66e847317aa332c4e2847f863a06c43f3880888df30ac2378ce888e730ac1888c66818306c4060446f99d6319c5ea802716f1025e35d8605061630c467c809717b504ce0998c19062e2d6a031c0cf0c89008e01180630152134a236c53d087a362c16f446b8a7e1b3221ec2a10879119e30e8f890ac2097a22dc80f0312448c33e8787061110f613182df0d190b1e7c386ca82b313c470984f4806700cc0ac82c71efd002629b80088467410c7d3406395be018c2674001800208ca043c001010d10ee0008852886700042ad443180021d2a100c00104011086000887e883f000441142c180020b02209c0011059103600086f687e700043b243cf80021bd21e1c00110b50efe0008844875b000443b43a3800213a21cdc001169d0ca60008328873300047cd438f80023ed216fc00105bd0d960008b8286c700045ca42e180020b821abc00116a50d26000846e868f000449b4345800211b217fc0010f090bae0008704850b000417541bb800206ea093c001024d0a0e000910084c7000481141b580023f72069c00101a5062e00084728063000401841678002127a091c0011f8103863188263045a1a0433c81b5061a1e1c3634063958e048c011806301c2062c5708819041227d40b3852b0a6e0a0c17888a68507262c4028a9a82cf0ae43c786270c622b7418c8367131606a4809879f0f461f4c3958167027a0c3410e8e7515d5048e011806301c2062c51e8511138a06a466584870f461c5409b8123024a026c5ea418b85060004665890309161a6c0ab89c505c20d1c5ea82f10e89038603180e118ce31bc2e085d718d105e600085210a6e385c47682e081c3018c011881902f20a0c1048899006a03844e5897d137a0c6430587b71c3e26fa070c17900c6062c070860b196a28cc44d8ca881c3082444c80350ff61edc39487a10fda0a140708a45035212a40b38495093204f47e18cda850b082401a88511c520d9c336878b1465062e18c818b14890a0e290848b08b200fa0bccced02f228f444d8cca82f333b40318521006a11641dc8fd11a762de46578317018a332a031c06315bd026e15c869b08b5018e5638063013606440368023113205e46758a4319c6061418c82b905060a1417f8301045a0c1a142c31905721a6c01a83bf1f4e1e2c09e852b092a1264186878f0d0a336448985ec850700d41858363087905e6573860500c6026c0c8802311320a0c4c5803502f10a0e03189f482f306a4828817882af0ae40bd8e108137018c011809b1392290c66781a90a220c6424387a30e2a1cac0b3813d026e1d0c0928bda8137018c57388990136147c7f3834502ae14444fa41578c0a00d40ab89bf092e0e3a0abc605006a1f043bc87fb0f4227d40d480d9090e2dca04dc06315ce08243028899006a27d444f879d090e2b82031c063099d01ae87f8aea80c72bb4036809b0046148457382e9013a1a6c15c80630c4a01ac141834902ad01ae7d1853700d5055e011852105d202742fd8899006a1fec3d081570a5614dc1428367113a32a45e7880313790a168098ae082af107c413406380463e8c29082e90236018c0ab828280c70a14011852105d202742fd8899006a1fec3d080630a6e121c1ab4063806a008c04e85fb02360a147d1852105d2018c1ab84970e621cf204dc0230a422b9c17483170136241c6598b7f050a046c67a817702ae336204dc0230d360ae41a4831715ce41ec5738a9b00020a1401182b9029240e47d186bd0a420ba41b2852b0a6e14ec1ab81bb01a6125c34c809b02fe12ac09e87990f5a1e9427084bf024a27021b2c02302360a147d1852105d2018c56e8aeb02ee2b8a1abcca9199a05dc663434985e21d0c08682e6868f) (ReplayFast.packedGroup 6 0x14dc31384e501a60c3c03f8ad3162e2be459c8b23151a126c822407f8b8211cc57d8b3f164a14142b5864880e701cc19681d7001e030434380150d4620f4316880f055e14ac229807f07ee13948488487132e2cb456981b116722a3450086af0c06065a243c6a70d0e1704851848712de136456a8b3f0d5e065a272c01509d1065e18c8fa680e70cb400780c10c5a01cc318819703ae2af45698b390d660c442728af90c02131458b80c5161113960eb861b098a2c5c584889b1fb228020cbc0c10c5a0cb400780730c62075c2e08b3f157e2b5435785ff032e20f429b84c507b1065e18885c10d4e186c262847316160c0c7ec896e828f2af459b8a0116722c8c584856d0c020f5c09f814680e718b4007832d018218c43518073132e2cb40eb8abd15a62cdc59c86b303620c443478e9705161d5427d40738d0e17048518abf13322b5459f81b10bfe13940cb807289cb075c30d875505163f6427244fb95f2142c3008e2880e70c44359900700e513a630e82850cc90f6631985c108e62bec55f8b3f164a0f6458544e58d4e1a1c2e090a312de2afc7b28ad4866b21b419a831506362d6226fc02f0036081226cc6a70b8225bc0d68ad4894717043058afa87670ecc70f8d648927124c58b8d212195124e2e090a308e6345457d400f81820bbc3a7800e890f17043068a8e85c71df4225846e832f1704851850b15f5003e177834f067a003c0cb82e288e7170458c41d791d2075c4748ae688df127428b846990c6041c27d443582ce1a12052c61b014a012a216c1bd0ac9100e284906087ff141452b42b5802a098c06981c5056907b62bd820f0aba08e40f6439b82ce0e6a021c04307a50fde23a848501a50fce1cf84a70b590a3e14783d287bb128c25283ed1eaa13e2175c01b05d50f6634881ae877f1a9c26943378d82154c32e430b823e0c2a19ac31910d90cb62eb80c0861f186c0a180ef07b90ba630d8ef8857f3d0458642758d82197a127c52b109903a63578e2881831a9c80180c10b9603a4353806d05d203042e582750d4a093c56182bf0e86043485f424f8182172c58e849701d209d4359824f140e0c54288878b1e1e17ec7e5892884eb03042e586a700da03a413a82e9898a2c3a13ac6a7018203a403685cb15b22c747e287eb0f3619ac44d86d7140e2bfc290847704ea0ba456142758b963f143f5879b1136281c187827516510c3e18886b30a0623c420d4275802a082632086430a6e0fca0aec10702b905a609483d281d303042e585cf002a08245998b1d133a03a40a289b881d306ac348850d10fa21e444d83191f8a2c3c3f587f30fea124c1968e970e4a1efc3bf852b0a6614c4594854f06661df40748275027a41540b48468841303042e58a07163a082406085cb061e0474587430f8182172c599899d15b206c47e287f30f7e10d459487eb0f36142436b854f20262bfc22a835d056e3c2c2a68ac3152602be35980ae84ab183c12a430b823200c2181c4970f1500ae15f883d05da14f4086812d061e00ac3ba43018a22140c53440c18d4e400c35280c10d4e01b458b8691118a131459186a91611093e0e190ae818303045964207857e1d0c08682ec8183030458b8fc50fd61e6c08e8e051611030659680c11675070681e8d84818328040e08ff306020bbc569811301822b4c18c850d0446081c3bf80d9049d0c060e08ff3002a401402686a5057e1d0c29a82e7020e077473283cf0875093e0658a8c83832cb45008ff3060200540e0888f023e093c2138119077d082600a81448383280400a8209157a1acc0a281c086031a9c316863b20050be60d6832c849f315c6b881f51b0908c6510851114d908262fe8b38840f07043578b38838307045694191820e048206fc19101be28d20e8c20912d6329a0b6ca3f06362dea0a1c61b0805037e0c8850d197502be1898e668077037c01d80ae8263087c10540238046379410340e193160494570409b8a5a22ea03fc2bf02f501f604d810d19e5008e011807f00fa081c09884c72122145c1dc824f023e3d1c07081cb015a2a040a18689158e00d457281d113e9050e1fd8c67147a3374657813b835a04ce049816c826301f410382b902ae0c2c84880f790860c2203ec2070d3e2b1c011807f040e1a6c03e85d715ce0c2c55886cb0a5604cc07b861b1fb209ec181814281ef01fc103869b0616008c03e8301101e0be45738231156204c428b849d0d1204cc01a811d0396050c07b83590d0a0b2c0e8813a80fb008c573807f02662ac42eb811d00f90c2e10384c7004501f64fa807d15c50be601182f900fd0c0e344803515ca044c575850d0bfe01ca180c5411c21050e514814314290be625c83b880fb04fc3448035158e2a6c5708ae9093601f216bc51d0771081e103807e852b14b424d88ba84b33e243189123052a38fa119c21f0fa1069609f849b0349082e1eb849b027e0c0c27240e18bf601fc011845f1ffa08cc11880e1041508ce03f80230bf63ff422f8caf0c1e18045bc80e119d107d609f8192826704cc46d8258834b1ecc1ec4185827e425a03fc2d700fd060680886c88183193c32681f480ff2b1c011807f00da069426384870d1200d40c08319018206141198ce281830c6401a80c115c9060624389f4812f1a841e7868480ff025c243802319d628f40c083f705f2)) (q (ReplayFast.packedGroup 6 0x3b4c2b9804f06160e0c20a82f682d705ac243851d102e082a2f6c6b30d5e316a2e4c6910d262ff21b7ca8f15f62cfc5538ad50c1e0dba1bec61b06fa0d867698197823210c20b5c5c9010619241b0816b032e29721b0c64906c1173e69885ed17d10d862e480831fda2a3c57d8b3f0b9e0d84357860f0e7a125c58c46499032121e2e48083090e173e547831b1405121e2e786930106121a2e7c5c90106173a074c69301d118b6282850b1afd17b65c38c77058230da2e8c687207e07443f544878b92121c59f8a8f14061abc37045cf801e2a9a2c8c52108a3205c0eb40f58a2a03d21dfc5c9090e2cfc57d84051649082e04181d681eb19e407a40838106082c81b80228417082c08e83be84170efc04180230b22082c04185d70ba2173c3498451006a38a22e8ca81063627d22e7c083091f003c54d446188c22dbc3008b7c88c3180c3078cb0841727d42898adc8107082c81b808284170efc08e84610bd20efc08e85d70b9e11842e8800f15562d1457f85ed1586123c50382b10a261a8458e820b118a2ca22e7c5d70ba2173c1df8591167517a63508f8f00121b2c3648033833a00ca2c8c56f0ce9118604190370b22424404183bf0ade19d42eb85d10d0e19bc59985e915fe2a4c2478a07035611822c8c5d70ba20ff404183bf0ade19d469a800f15562ccc57f8a931586142c2c7c3131c0d16361b8853185760c2a041c5d70ba2173c59d40538106014a00fc03515022a6c4fa8693003d13a62748311062e2d82274cb6b0626307a26cc61f2079123e503831b15250ff635986af18b902561fe809488a3114467a860316fd11462fe860916f910fe288850f14a50e8e1d183fd8ce212a21d9c5110a1227fa1d1c09520262a1c3018b1a87370c6c18c8a7e82630ac4098437f8626087c39e86730ed50dee18a831313d90dbe35786e886970c4418b8b5c8583087c21241b983723e22088c00f1549007e18d8faa801f003c00f811103da1a8c00a82b703f6080c0b3868504d315cc18541ed86f216a2078c0f107110446088801f001e00540f68553056e07ec101839a83db044400f800f002a186463981fb0615051628e84d48223003c00f837f0aa6186408c84d8820b04343b882ec81eb19fc29b83fd019101be228806f0d8d01d61b790b4803f1a8c0078015056e007c03a85710c263674124868503f60e8c088853105d901d608280f5003e003c03a82b70b1e0b02082c0f5003e00540a28345001e223c03a81ff040e193c2ad8105064218cc71484ff0d850416348868f163101d607a801f0aa60adc00a800f00ea18840fc859d05fe0414352419f84da09a4077883a80eb007c07a800f0aa621c43268207002a05141a2888f056e1a8c343864f00ea0d741bd895b0c5a18cc342858d06ca13a43db87ed033e3f145814075803e03d4007855310e219341038015111e0cb434385990cfe15cc2ba805d08ba3f0c31984e90f6e38a43ce86910d1e0ecc581401f911e1a8c0078641003e184c03a90650c76092438680c906ea0d2a00fc00f111e07b400f85930d4610fc365401f801e15bc351888f065a190c00a83bf0316007c15b86a30d92164417641ed83da123a006cf49001a18f41f5462d8cfe16641b6818c85831a8c16042078d4614d439d82068bcb042409045918bca010a0f6c2b70a8e40dc351864903da083c103455b8ab617142ae44e99496179a160c1810d4a033400f419f9496025207ac00f056e13a41df80150bae1a8c316863720d21a3436586b90582067c46083f701ea23422c2c9f3155e04fc56744e9802a003c30c8ed3077e0dec5f185d70aea13a42c242c18d46164400a82c10d0a1a342eb86cb0d72044486946b98e4e0bb2327c317062229f22adc64f0ab51ad618c831113e11a9635181810d920a24176464d8c9a17147b78b448c9b19346d286011a651a3631c862c8ceb0df485a466f8d5e2d12329c6031c51193e2fe8609176519362fe86071a6101fe03f8d230a1e3532325c64b1a9e142c683464b8a1240a2324c56f002a1b643fc809908763fd220dc41b16262bd428790128bdb17b42e88a8115d6087c55845eda1062a4a2f5cb0b0b8a2c3a2f4cfb31315179e578851313f116f628789f68b5b18844d24345868a2b622d4c0150b2b1664248c5730921161634086790b0a0ca21a2c5c515a909ae1a2826b07a5161608282ec8aff157c2e28b2f0a122c2a2afcb330a122c3a2aecfbd1525156e6d286031769154e2a986a7128e2bb22a9c5d10b922d022a2c31314fd010e02185988737059c2a3437f8ade1a9400a86d906fe0dc47b5839a891f15bc35285970db2187c4d040fd81fa40c4247453f956a0c4c54245398a721592299ccef0c062dea218cc73002a165433f867908610746357853282d707442e4816a8a671f047a8905e81e303c42ce41a18aa2157c0d045318e761d5a297c23704fe389a201c4030a12142c578440388062c1a27dc4510cb913a610a8b051eb109ae09484228093012413544d9802a16742cb837f065112462ba830a890f1724597441584be105440b402b8d4614d42de802a88a734ec5d583171ade36646948d530d5e0312196c6a30921065e2878a5081832d9c1898c1a80ff14242858d0280e72da41898c1c801f003c19680c10d0e00540eb807309021a8c41e862d101e0abc033852b0a7a) (ReplayFast.packedGroup 6 0x2c484a4019803a00fc7a3861d003e405c242807102520a7478280491f1241e411e801903ee029c20b4129801e175c00e803f0c3a10ac22a86c309fe3d1c169845f00fe0efc0b5830f01ee051c24983191ff214b44fe40b1857204a200ec0b1003e007401f84790a9a0ddc1b4825f001e1a9c00a835713ba050e0fb805c8163007401f801f0bae02c412f807f077e050c1cd82a1062205ac24582b48287187415c9017028502c600e803f003e121423a80b1003e12042eb8403007e01fc1df815107360a84188845102d7128c57c86011671054600f803f08ea121400e82b9029201c20a1c14909c902c60dc8070803b00fc00f801d017602fc24284e480ff003c3538142803b00fc30e801f202e0072024c61d0092244200ec03f003e003c353801d028601c4233807e803b003c01f8071003e1a9c00e80b1141614f417b81511bc217bc8024151807e175c1df839b06220a8400f8a0b05161204007842b207e3a5c3fa81a30efe35ac441833107b21bec0418451063a180455440b1807e18742eb83bf028e003c215801f061e40fc36187eb0fd21fcc3d787a50f7e02c415c84dd02f614a43a0875513fa0a2c0d683191d2d02c681f87f30f7e101c01f861d003e0e6c15083111c5202c414587550cca128c15f845515f22f8430081ad140902c6188903f0fea1dfc1988e97063a02c200ec5d7028e0a7412f8a0b0eaa11547c4830f0106068c00e414385ee00e2094c257060d02c60d680b080ff00541008817009600b41f6807f0a5101c630e8015050a0b7c32f403f807e047400f803f098a01c430c837906c101c603885d7077e05b400f803f025234ec00786a705ee072c0898dcb092501c601f801f098a007c2eb803f00e2050a0a3c473162d01c630c8f0906f2235c80b86810cf23b4c36586c920d20d7c038906e8287007c2eb803f0252050c0a88f8f057206fc0a3884320f2067419f86570d99051e0a3863708d5051e36088ed093a00541be8147090a37ac33183250d8a3dfa0a8cd3b05420e6c1bd8492828f195c13185410d99050e6b4803e81ef1ac43578d830b82362201fc03f0c32223c04e803f0c32007c44784811dfe1db400a8147177240ac6b5841901ee007c447803f0c321db40a390170902175c0258eff205635ac1f782a301de18cc0418335001e10ac343903f028638a43f583f9075a074457e4147803e00fc30c90170096175c447876d0902005413186c30a7a13fc28a8487037e1b2c31986791bce0d74007842b207e1fac3cd83830287003c215903f0fd61e6c71483a31fed01fe252854102a213f2039c6b30d5e2b02025c61908f221c41ba88950eaa42ec2b983f0807f175c00f8015009601fc240816b028601cc0bc803f028e3c4c68085051a89051e2eb801f009601fc240816b028601cc01f8147002a05e4007842b1b0634ec007903f1c521fac3f48ea10f9e1e941a5831715062d444d18bad17321ec4160434b936e31fc6438bcb18ea325c4da82c1824a15b41eb84c10b42177a0a3c453192901ce007842b069601cc81f87eb0ec610b40a3850f15062f9c63a82c11a5510b661e850f186901ce1508d3b00e50d2e69d800f0b82173c1a5850f08590d2e1508073801e10ac0394143828605ae00a8ddf08da14f429d82630cc501fe2eb804b21220a847e88d3b02d6175c0258fd11a76424415085c100fe17041cd8473151e2c2c189890c82d7003c1cd840302d60c4c5464073a07e1fac714807301830d2c06040738b8201cc18884db16bd10b661f8d5b17e632041608b92856b100c22842a18d661abc62a85ec828f2fc46aa8b9111c231fa025c5d7003e003c353888f009634ec0a382f708c20e6c15c8016828f007c44782a1090200540a386c1091e198c31c846d085a0ad2247c2630cae14f436641478bae007c4478481090e06fc02586c31de6145431383d9028e2be2243c85f0a5d11860418460854314ec31b86cc8097120400a861b0a3e050c3aa90170542098c0de804a88c31acc1bd8451801e05ae714866d0d261a3c7dd816b1e1e3032215c68f0b91106634082bb057a105617f8de687f7126448a439b957a170455f41298c3611e4291837314ce10ac09486da82db0e6c0b643bf95a6170456a43b3873605b44f943ad93ee18045024383895e14fa1bec1c907590c3e8518b2c85d331fc2878c74846708cc5f2850f17dd08ce285850917bd08c61b388fc84170b4408d8356837b06f429c416d862e27b200bc2d1002e1bf2058c00f13dd02960668237037d012e30d804b037a02c4052888282d7003c54e40838bce14442de406b944208c46a540358766101c583401f8106154c041801f0b22007c0b580830706424401188170a3613fc0b684610d0e123c56e8aeb006a2a04558806b043e0c4c20c40358d2600d45bd8277185905b629388170045037e1588232803f05ac06f808302da0e0c230820b0c32003c00f845f1fd905b60b580df07f6020c1c189f5091e2bac3498a810636174206fc20b0c323f2c06f414385d218e40a1847d20560a8c4418d6b061d037e0078083070605ac105837d02da1a3c06f8035150227d4575831b0ca505b606f803517ae14cc0b68e0682d7020c1c1816b082a082c40b85250a42146c04183bf1fd91056041838302d6149c2284383801e1a9c00a861d03ae07fc0fc80390e66))) (q (q (ReplayFast.packedGroup 6 0x124073831b02a20c4c00785c5154e2afc59f86930572424426285a716162bec81f87eb0f5e0c2409e814f1fc22c92009c00f003e002c0bc816b002a1a9c08a80c5098a004a062c115001e007c00580a700921af400c9091022214fc0918fbf0fd61e6c06281fb11421b62062c01f00160454007817902d615bc00a816d018904a6189898682472a5c1898a7a818b007c00c80490016029c08890910a7e003c0bc856f002a048c06280310d420422062ce6d0ade03a406241239cda0d7420d87a10fe6068a08ac049022a17a400f800b014e0064353811109a104561bd89f1063629f2088c1791cda15bc00a83790b5207ec0b3830b059e0e7c1ad812307ca03f44d883d281cf2a4c2e28a8e814f002c00786a705ee00e400c80490766003c353800b003e005405384e905724254184811b06c6045c0a7832901ce0d1418b8a9281cf01d41b680e6814f1a9c007801f00920ecc00586bd002a171405382b9212a0c2408d8363022e053c194836d00ea0dbc073c115018b0e7c091835a814f193c2a28aae8087062c02140838d7a391a005c0190092020c005866b0d7a007c2628b0f018a40fa041c00f0b962a9434986a70032400c005801f132e1314584903f0fd21e9458b8125092e093c25f400b8032002c07b800b010501960328a230632306a005c0190d4e400c024801f07560064073899d16663efc3f487f30f4a1efc58e90411652002c56180a720c6281a073c049003e0eac2e58b2d132e3efc3f487f30f4a1efc58b90411646002c55e80a720c62802005c1251f7e1fa43ac859f0d261af4158880905ba0c7c426852b0015029e127904e801740fc3f987bf0fd21e947fc854b0986039c0d3800a80e33ba4342406586220c545154049801e019405380490b8a01c455340a78d5e2aa2038c00f003e012403280a70b8a01c408884c51cda2a7c54e850f03710446007806500921714553800f00ca044405381290d661abc0cb9091178904a6007811100ca029c00f8e6d046601242e280710d0e1edc70f8aa0824715bc82983ef008611342dc4111814e007c02485c500ca003c0918aa6814f019402480838b960442032c083023a04a4053804900ca172c596850d140104a600f84c50107020c03280490b96029c58485cb0a122cb2041c08300ca012405385cb003e005458485110a06143c5008b2315f211dc10440a780ca1a4c02485cb1f9e2ce2041c0a700cb007c007808300ca048e1bc86d90ade00540bc81fb02d6059c0e840658246020c00f8065001e04a48488072832f007c007812882db1a8421d412982f21abc358856f002a2c9c0b586a110be10ea091c01f010639b40328403003e01242e280711c0d020e02485c5167e1abc00f801900e201945978693032e38a4286811d02a101c62fe8b3f1cda04a2032c2a3003e131403280490b8a007c00780150d4e01c43578073167e0ae4009407180ca012400f800f002a1a9c70381c10b8a00642f5850f08722bea032c01f0032019434980710ce21abc1e48b0c80e3007c00c8e0700cb020c73681510a2217aa024c049023a00640388b0f01ee019459985091f7e031672d84971639019600c8b1d0032267407b801f1f7e1fcc38987e90f4a1fac3cd8693092e0494260838b018a11dc2568065027103160b686af003231440628afe80e30064024801f024639b4150864b00320a8c84883fd1c52006400780708543003c00f81230092005435381c182f205ac0094123803217ac07b816d0d261abc1518123032f15fc714412382da1abc00c80f70d260a8c714850f08722bfa08ac11501d206d2009c56f0d421a14074801306c62772009c1c30162042c00940e9805e0d4c091406b8032007c00a806b01d2045c20f40e981ee0d74074852b210e2c72074c3cb1bbd01ae16783c4809307040248019003e0de42d484c500d6003c03882a31c521abc0b6406b9262187c0cb404983820a8c00c801f00d619ac0748a7702a21abc73680491c5103a600c806b0cd6070415180e90bd614447d58057207d03a603581c1003e39b481b8019009219ac2e88b4480d707041518019001e01ac1508a1701d229da150c1c10546006400782a118162fdc60986af065d0a8e00c801f054619342ad81ff10e10a8e73690371a690a86349801900d60a842f58fbf1c52015e02b87ea85431a4c00c806b0382007c73690371f7e174471487eb00ae357a0e0c019140e070415084c5003d0a8600c80f702da1abc3498b330a1a38a462888dd1eb908f664c85c11939080601683ec838300641008b0f003203dc34980191f7e1aa43f5879b095612bc3388e290bf631442c381c0840300645038511161d0746350868482d700540b541b98d0e1edc3f68fc51c521a4c55041a39f8a3efc550417984061fe20b6c019168905ae2da839f06ad054650385c5140501fe52581510a26141c67e406b8032007c526816b00fe39b42e5806a82d701fc2e2816b0a121444537416b9a9a143452e41518d6e1af452583ff096d012621f8048828f36a419f41298bfa3dea07bc00f155502c6426853d0c86062a053c0191fe501fe03f8a5f0a1a353a03fc5090a2229c2038c6910d262ffa024cd070a26297a00ec00f17ee172c5f84019803a047401f85d7003a187400786a71e8e117c169801904be199403f83bf02d603dc24983110736) (ReplayFast.packedGroup 6 0x8f423b86b30cd240fc3f5879b0b96025223bc5cb11a908f611e85cb1872143c620423d801611dc638853700c2172c11e44778b9619ac81f87e90eb211dc2878bf71a7e23644eb447797d6273c46c8d1085e714dc88a82f2812b30e462083670129007635386690cda0072071c5370a2a108c07144758d4215dc72e43c58c2a3f2a0b5c475145631fc646816b0d51082e10583c4803b38a445e8693003911d623a86090c1a326223acb6b0c0a2d9a0d4c1b1035229ca239cb63135208cc5cf443f93ca303c62c82331ae50c6e18d843f16d907ae18381eb014910fe18d843e883726ec20d8a3088df03347c643598b820d62236c04f07a511860d48a1280cb019425040c189d2172c060436b86d60c2a22ac4bb0709114614684ec80cb172c032444988a211221c2c3e50709114e492902508d1082e10586051345114618983171841113e6b185031b2111265b1831116d90d8e6b083631885111e3a9895e888b3ffc136443f8632284a00ec01d17f1103e33c840e886b13fc3818a4c8847145476d441f9b0a1aa46ab431b86360c5c518441b835606a4649440f8c2223ec2f8440d93d226044ed89df136627944e881a51351100679d88bc87d30fa42374021804235621fcc6b10d66313a1faca611a92310c68488871a81066e0cd83f5024a344a1f0c3e10da90f261e486090c0e18145c243c987922ebc3078d2c8793182c3068b8a878b269c105c6090c1a278a0a1c14304150d861b082e6875b2e244348a26854307fc1504399897638221bdd0d30d950da61b48b4684d337940a28267823a134a0b1c59900bb15d42b9805c828b22b41e28163059e0dec0b182ef04ce09a4011826706f6058c17a84d505de051422c84b305960e6418583ad0ac6155c3fe8146875b014c1d683a10672113c2b2439982c6099c0a2845906f60bd426a83c90732158c2ab814687930464017811f05960bbc00f414586f6058c17a8144814b0c24052884284d30f241344377933e0ddc55643c98c3215d42cd42698c3209a42cd426784ce0f1625d837a84cf058c17a837b05de099c08c838700d90e661cc8052870f047c20f4267859e058e456816306f60d7c133816308021032133c26706f6058c1afc4b908b1099e1bd84bb02c60924036816304920dec26386ad1aea122433c811f0972211c3ff84df081e0f220e8c42304cd058e0b181d1069e0b4433e83870841066e0cd8a5518762e3468f81d9843e04fc74041d186f612ec0e881d906f60d7c40a8022875b014c7b3866286bf0eb41af43bb87ea34da1d6c3f9075907461bd84bb03a10e1e7d1800283a30e1c1bd81d90966131c0b18341059a07441af83ba83a3058c0ec837b0a3a0f142b781d0871f08dc11d80bd019a03441c743c58d861894211870d07910eee00583ba870f0e1c0ec4341a176429a16bca6b13522e9c5ab8b6317522e7c0c28a1284cf0fd45f6426186e20c2a0b1c37b04c21d3c13382d70a3a36fc200816285af100426a426784c20b4415d9005069e07647e685b705ae0d041e8826685af1a0433e87471ed200a41e2426186f6106c16b837b083609840ff84c702c5106e04884d488330464166801e84c30cec1bd82610436117c26a440f8e1a3d9c2fc440d9b3a01b212ac68b04a9101e07c8d46811717cc2fa808b0201100617a872c85370a6c7c643ff809e17921c2c04f07090c8e2b0832287fb19f400b43f98cb601a21f2c02d003604821ecc04f032101c61658070839302f406681c8879f3e8c15c843a8793014c01143c58cfa10821ddc94719f10ede0e480cd054d0eb62b1834085df0bbc7d187da874718947a5842287333ee438f86cc871719041d043878ac60cf21afc35f077a0edc70740bf8c3e3ff203dc0d1017e402403d43839dd615e42bd830a86fb3ee438f878e86f737942694377824a2c7a1b7c125181d0db622486ca86d32c041eb8b2a86cb2a7c0928b0286c7087c5cb402194ea316460780211b0d0d86168804d1fd10d7e70a83bb1f41031622281ff01890d6e28d8dbe86b318b468c85011a450d4e35180c886030c046a2850714b50d3628d814f06b10d2e044808504d90cbe09f8e4880ff1aec03f416d8ade05b2192c1ad13a90b161628229060d04561bc8114863f14541dc42e3809a1ffa127c1a9049d0b76222858d05a109360928a86814707ec4ee4037849a00dc05142c184da3acc13742bf85724014184820303210ad610981be8547148c1dc42a18ee6188408d8364849710041258490849f28bc0d88a70822b046408f811483f31dcc3108c7303f20c2a0dec515037908ce188847e83af075c2dd42098cfa23120c6c34d0319040e28c810280eb15cc03a41c18d0e286a0dcc6af0ed5069e286840e8347146441841978a261c820b5c6670fed059e30b84468247141427141158ee61032088cfa3073103de1b1820a818b013c7e340a788de0fb4067845d05c5026604c8083809e0e1a00fc6a1003d01264e9850f17ce343c09289cc803f0f3c21a40198d4206fc679884d060a1b22009c17b1099002e00f80190092002c00980a70c4207fc2ce835d06f2031407b80830bd5031600785c5154e2c2c041c6930105029e0059037002501ae16782ff0db1004e053800b0092006400f801301ce0c6c1898151018a267456190910236131403585ea818b007c00c800b0026)) (q (ReplayFast.packedGroup 6 0xf942f2800d0602258c366403f8192057417b80cf007e02340f6823d09a241341678293014e00bc11d8377168e2c0459a8a95158a28244cf82410126087c0d583391c9d08f601f800b03db18440b5c2d309a100fe17b8269007e3d1c30d847910be07040b5863300160eb44b28484837b10b46c38c59027e29d20c2c185133d05ae318823c807f06f41f2885f02d600fa0dec35f007d06868048fef0d9906165358185166900860f3802082bb0bdc1778269019e20640de815d07ca217c0b5813082bb10ec17b40cfa006032606480cf09a1018e22e873700c5033e16782f703da09a2064c2cf052610e417b82ef04d210ec1e480c90c32205c46b81bd02ba405c0d0827481930f94067845d019204c600583ad0261032629b851507da09f427c867b089a03221e4c85f07ca10e42b886130b660c841e483fe8877131413440218382002c01043bf96922d0c2e38aee839f2c3c58e81cf140d02be52680af001625940398adb08762a52057ca4d066a02bc187cb3d163e2b145808b11092e1acc78740af949a10ac187903f0fd61fcc3df80af077e359c2959122815f28044f680af13e1105619484148927002c0398b4715b62a541ed860308750bee31885711e920bec3838d05046911a630c82d287c70f8c2398d9c838b2b6c0e28b48804300842348f3b092632445188bcd193e322c6108c930d2e15a404d449380160cd422741e781722edc5dc81e688ff0cd4225800b026304c454a444b8c2218c44078679108217c4891844b1f2e150c01780cd046904c65958a090a0e04c2025c619202e012a227cb2b166a2c7c296844e82632cac5a38a09163e2ab456281311601113e5958b1114122ab43b38ac4865f2cac5888a09065e2b1221dcb4716222ab4562821f0d1610ea0e2cb351622282454a8ac5083a1a2c3048f64837b14dc28a84810aca06f40e282df0d991036383870907d10fd630c832109a109d616f826304e90fa60e4833e86b31e6462c87ad07d1059626f8165007d0b5e1fa8d60819f033406784cc834b184c7a487070e1202f43668555067d00fe1ac803f075a0b5c206847f030a35b46298d811b2a29cc0d28d26830b2cac58f8aad1412061456243599e860d6469043e78c12181c541420b92361c1a0b0c63103f615c47a4816107ce082a0b2c80f02d619e40b2416182d6058442088ef0e0d10fe21f8a31062a3082013c363089e140c6038c4f004e324218dcc79063627420d7c699035d11c62388c9a892312743eb87fd0615123e29b884c891b37042ff8e2c89130ae46798843019e05ec25a448581ba1fec20087ab17f227646a08d5120823522228c8eb02dd009e5d380271b1d0d8e6218bf919062e5c6b1836308a10a5e1f2885f052d11a64b281c108a60f6c6218bf919060d8c21d40219b0e35cc010852d1b250fa653a8d871ae63c446c940219936121401043cd88a6182434587e30f9a00f46bb8c470df235ea0e3c1c716d9093e6518a7918be363c6b08dd713d1036619a83e901b20f34127416f82de35aa1f6c46907da4094067845d09ed121e6b98d591c0a364a008c5370a2a004427b867b1189121662c831d181d11fe6978da118b229d46078d87176204c46b943f59aba15b41fa44738bee17c431f87068277072c09d42e78d460dec173446192f2212c46f88a31242176c4af443b887e30143f1441b81ea25dc21d429190be02920c7c3f918f6326c5e68c9f18f2320c6108c9106ce15a434b82b1093223f206cc449052203640c7416f8a6e05bc23086ca87bb162c37685691b4d08c62b484970461061e4f589d113ce276c4ef89e113d2126c29681868403072c5b68a31179a080463c413b827626ea100cc8b0836024c7ad41c796ae11cc5d44005800a062444b8d6a831314dc28a81c707ba09f427a82011ea901260c4880f009219e4420447d94322994513823314e50c6e6938c3b17da08cc68940638d9a0334031413b9e8626a44e8898102762782099c1cb1e860c6c099436f86de35ca23bc3b90c3a05f413744719ab2316479d83111179118633d8fc288a71acc3578c5e847308e436443e993c226041f48934888326cc4f589a9135a26ec01389e8833b067464d443f86320c44513440f84c23822099c13316d90f3620785e3079a0a42216cd931b0e35cc4f28f63181d107e63089eb194a305c6be82331b2d103e06c81a907d1036635f82910efe03645b1831d16ad04ce5188c79083604ca0cec43f1b25056e0ad819d0d950fa64d9831d13590f3623089a882e70ae41e6817310410f9e1f3863d0be1059e0b3804710410f26180800d046a18fc366439d8d0619f45278209073a1b2a180c6c51f2e17c2179c10b0a2a114a174c89707a50a5e2c08e5c82d71844318816b047b203c3308679177621020b0c47d08e2082c0b0884084171c1c06681e78a86448a0b5c80f0882103a060cf970d9902561f4830a803b025400e4057893a145c08e84688093184431880b90cba2eec017844080231174008848d1ad5007600e83c90182012460d8bc316ba30f42168fbf00ae1ba2024c6b300922fec71440498092079c0b582e883cf2fc42878be682d70ac418e81e6803b030400586151fb20bcc00e8bc3187a312c34986a8803b05ac18086b3003a082c335841e8417082c3048a1116a20a5c5d0401d803a38a204ac3c90182) (ReplayFast.packedGroup 6 0x40e0608021012a1104067cb35155a2b1458f823315b5030621d80c0818b131403640c1812a008400686a1047223140ad809b854a2a545a38ac514121074595821f027e3bda04ac0210015015e16980570c4a047c1ef8357092100f60bc83790db207ec20c4021818e0032008c0c7001500360068011007a033c06283b909fe040c04d81150042114c0e08b3d012a2ab456289130181045600680cf08ce0312081c29d0c3a09a40ff88d70b5a02cc2ce41018ad615b459b40fd9a7235746b1862905ad031601e801101362b145888a090a220c5406240cf801a004401e80cf077213fc07e800b087e2d1c5a18aad158a2c7c5888adb0562125c345844f122617643008b0081fb002c010831f16222e6c345800b08a62d1c5a18aad158a282456d8b2b0ada0ac409f86770ed20532067c03d001a02bc80140c58042114c5a38b43155a2b1458f8b11169215b415884970d160aa2057c2f7018900f60068063013602bc1dc861d08be145c0de8b35007a2b12057c00d00c6400a01fcb3d1692267c344803e8137004400540638ee604540ff814505ee0b72008c00d0c2e00440318321015e09ec21a80cf01362b145568b3d0d660084060c2b116862c7c58882311601026e00680af0c62185c031801104f6033c1908435018203f404d8aa481fb10ac07e85c10946209450140fd94022cb4782832515a5033e0ff8220815f02bc0064063801a018c057c05f2005018e0318011001a0ee417e852880c7018c008800d015e400a060c063073502be31883c50c2e203c33c85f107ca0302031c00d00bf07fc6ce403d8042018c5564011801a004401e851700970ee4801403d801a004430b845f007a06f4025868907f200345628b35015e30046038bcd1432126c296813f00be182c3028bed0546305a057cb350042018e595868916862c7c5048569052900f60068011007a012c03140a78c1624a2031c61708be08fc031809b8b822a9a031c42b0baa428c0318ab9143e2abc55b82f913e1018e031903f0fd21fd43ac877f01360c4418e842513aa0b6419885cb03aa06cc138409b8b0a064c5664063959e0c944fe403d801a004430b845f0079012e12c9002807b2c8c5008abd162e07d45964011822a07fc0a282f700220b42010c02118021a5460840218d2e1a646bb400d801a0084001867d05961082010c00d0d06018c025809b004214640818c7d0a62124a010c03d00c6026c8018f470041026e03188190135018e01e800d00c6012c69d800b0596040204dc03d2005018e00682090262012e006803d036e400a01ec00d0cfa00f4001804b05921082025c00d057a00f413482bb00060bfc3408598807f2cd45808ac51412118c0d3403d801a00f4166861f0d02165a01ec00d059a00f40068d9d0926002c340803f0c32166c2c687d708c100fe09882cb019d00f600682cd001a082409886810c260e742d94011a16216342d9400d807e0034008826905a207bc026834100c600f47a3871d011a13fc105804b0382137c10281e1108218cc00583ad12ca026c80084790c360f741ae901707e1026e1ac8486812b2cd45a18aad158a2c7c5888a09168e2cac2b684970135012e30d8161009500f6031803f05a201340068095149a029c3ff820503c2210469d800b075a00f458f40a7902e0fd42944095807e004416882690006013403181190312137c006840d040a078442080a702c9018e80180af00c600fc008800d09b202540058a59075a03f2057d00300c600345268011007e02bc1d6809501fb2d2454a83cd162102be01f8011001602562b8809480f7184c0054063807e00441688269001a01ec4d88063017e0dcc26f813b075211ec1e94063807e004416889b1001a01ec13480fd00c6137c1d4828e80c702bc008800d007e01ec07e82d113621034149811906820134001826906520de404a8063030e05a402b418787de061c1dd819b03a104ee19d83b7067902be8018011007e0b4408c804d00060ca400580958c260cec203833c802300340088095033a02bc13d8492815f025409d803f001a00440ce80af12ce0402057c00b04f602ba0ced00302770254008800d02760bec249418983f6105201ecac5007a2c4209dc13b0389057630981db042d04ee00585710c260f8c2158335149a036409d403d8d6600f209dd03f1c521fac35986710f3612ac55a40d987ce2a4c3078afe812b0044006803f01b211a404a819d038e18347a381008267072c08983771d2104060e381cb05260cd4826831b0276080423e81a90126394204ac03f001a004406c87d7023e046400586310c22448c04a8101108213542a0822f07ee197206cd003019f0a943eb8119019e002c2298f61083e071c06c8103036a092a06cd04d02663d0c06c828d1ba1033e3eb809503f63672008c0cf002200340f38492819f00440068f4708fd0046008800d09a10046801800d09aa0de408c80110c3e10c41254011801a13541bc824902610036006803f002e13140eb400d807e004413482d1009a13140c88121001a042c7e1400d802209a401f82d1098a10e41f281310ae2184c0d2847312ea0032064cb111602107454a82551411004621c80c9002218641908130802304c44bb853701ea14540c48011124a13142b283e5079606d42cc40c98c260c843098571007e0b44026847308be)))) (q (q (q (ReplayFast.packedGroup 6 0xbe00184bb001a015c15c8269002e116c00c8309060e0cfc80481c903e6021c07d8237005e1c2a045c2b90612210c0ca817b067e1b3425c82c280af000c15c800d04d2005c268800305720034134801700320c1c02b808b0c4a0b4c48d84888117000c15c800d04d20c240838fa306f20e1a02bc0030032022a00ec99d08c6263200bc3090012210c0ca80cd017605ec19f86cd054e18c42628290801b000c15c8fa3001a005c4ee814f03be013421989572121005e02b84d1002e003428b83b9014e07dc00e800300db02c4801405780063e8c00b80a703fa00340fb8433003a0ae418f85370846025c801403181ca09b404f82aa802f007400182b900620bdc00b403f968e2c0459e8b11163e39f436b40318006007405382b9023e05c200ec0030572029c00e8309055a002c01882cf026500c600e800b014e080c0018fa3001a0ae40fd816d0642186401882f7057d00c626283be803b000c053820303f600347d180e30c2605aa006c00d000e007400182b9001a2774018848b007d00c6001800d003a0ae44ee8fa300ae046c0fb81170062400c350806c80af000c006801d0572277401fc11b02e10076006811d09a2000c15c800d13ba04740ff801d013a184c0058307046e0a1c366852b0073015c556400d8146175c001800d014600fc15c8307014a00e484a40a38006003405180a50c460b147e580b109a1029601f8003057202bc18340a3a00600fe006803f00060ae4183909503ba02946ba80b88073095c3aa81d6801b000c15c83070146029c12e800d019600e2058c2b91f46047c08c801e8147003400182b9060e028c057c2e3014f425400140a38006425400182b50d420ae42b781fb0d0a016c184846f0e2d024e5888a9514122c041b48b3d01260d9c73b408b9b3a400a025c05307a6008a008cc7919460f5c648400d80060ae417b9005060e0034008822d04ba00e6005830900060bdc1499005009a064422f8132804f0c240ba86ca8023000c17b900505720c1c0ee804d0ffe029430c8631078e28b4205865c801b000c17b9005001a07fc801400d80060bdc80282b9060e01343ff81dd014a0034309821d03de3e8c516835d06d61b0c27f80d900220d140a880e70632073c22b822280232cac35880c8801b07740268fa3081e28b2001c0030022003408e845109a1007615d80a28023000c08e84d1001a123c00e8003001a146c0258010803b000c006851b1b7e00460018007001a000c29b8011009209a2008c003001a0bdc053811d02de134c24082a5002210741bb8eb480230034001811d09a605bc240809d0016184c00e400d801a0fe401382690006022c7e885270b4e3f6c3818f61015e1a84008803901ba070456280c1168e15ac05840c193ca364c6078d87176235cc1898eed208102c654a8313043e42dc0dc40118c86070c02486410a7a0042057c00301163f442d390028117000c0458006814f045c097408b801a009c001809d0876022c3108617015d022e0138003087609a400680490a56022c5f68bf9180e029c60a83d70721029e001809d0c26184403d408b80060034013826908760124295805680f7031c80140579622267c5958803163d01265df81c31bbe02c42418481028e42a4366863f054d0036001800d0a4e1c0c0054039823a000a008c945024d00360088027001a002c12c8048801b3fcc006810f0015003600580570006009c3ad811d02ba00342b882690072045c0ff85b3059608ac17f400d99fe012406c800d0d6601ec547858f154d01ee006804901b233fc34785c50d6609dc549400d8092003202bc00300f60272016c3110ec1009e01385d70116000c00580271fa200b402b811d0c66063c56283110382242c5a18aad16022c445958b4702021a5c158849911cd015e01385d70116000c0058027023a3f442458056805b000c17b8027023a022c0058619013a111c07b802f005a006c20a84d6804f022c013800b019d009e001808b014e030408e8fcd0016009c1b1848d0c66112420040c18006047405cc43909a1029e04580030016047405380ae80db15e407486850b6a0e7c03640af8c662b140818b3c814f000c08e84d10006022c005811d1a7218cc2908dbf06c6112448584008043029c0108b3a81170bdc00180af1fa211640a086110c6214842258143036e00b400d89dd0116095c05c40af818e000c08e84d100060274309900280af3dc402b409583d2089202bc45316862ab45628b4716222cac1b48a950d2e15b4345849901bd00fe0fc80ae8043181c494400d9586171455f4003801a175c04a8003022a2b12001c095018200fc1ed8003001a031402b8020818b000c81b800c807f02540018063001a015c24680c50a2e03047f3803e819f033c4cf4115862a2822010c48d0041031604a818501830034247800d00063f3406380c1012a114c56280c502072d1c5568b1f16222cac0d78b00818b0034350815b0006031c3208fcd07de40dc04a8da114ea361c697813f07ae0db44f2836f1d11030600180630189015e2bb86170c7617cc109805a804307042298b47155a2b1458f8b11167a15ac15882508007008400184d080430034350802104720db4247815b012a2a545a38ac514120ddc0ec8b2a807b18243028a8c800700342eb809500420034060810304d2000c01e80570309) (ReplayFast.packedGroup 6 0x25412080e11535013e26782cf0b29013602684bb099d013613482f70d36131c165804f08721b3a024cfb90e3e1b1a021c99d13060a344c4403f8d6214b43e0908a8073157430485fd152100c6018908d160d00c628090c4805f2b2c2848ad0805726341b3898e803f08b441080a1003e0442014c3d5043a17da004c6a10011009603e8002803f15f41f0401982ae000a00bc0a90005004e81c800280231a2c1bf400b8c0e023a000c2b90236053c00080d6800f1a9c00140059336260c4cc899d0df2261a001c005023a13440038003000a1a8c15b8521065a190c0088fa30e8622fc29a883d20b2041409e814b043a0b9c29586270c76168c2d581e30056125408d8fcd1b7e007c005890b002e01c43cf87990fa61eb400984e11cea363a00bcd491a12048c6b0401180061a8c15b80111f9a005c0fe81f70836004400280170a42099400386410006190c19682b7068e25340128029023a0b3c25382e50b4615644584017800a004424580070c82000c321832d069e047403681bb068e35ac0c584d28023000c4ad8003000a0cb408b86a3000e004400b86410c86127c80f801501a5005e04e82b7023a005c2eb8624802f190c35185770c7600243428353026a08d2008c007000a027400186a3056e046c08e856f021200440fd8593059e00642a38643065a0b9400b84d2803325dc0b640178ade015c1f980428023001404e861300061a8c3108239056e001c2b781090a8e0b44464801100d61b644bb818c8023099c00240078006081c003400f951614245424007801e001c002400f802a003c0028003056e1a8c08e80111fa20264290868d00ce0cb408b82e1037641a429b815f02fe134c07582e8802735cc6c38da1075e34ba008d003001f000c002809d0c32184c15b832d022e04b435240098aee0b54007400580061a8c15b80051f46081c3a182eb021a0bb4107830b0032000c35180051f460adc10382eb0e860434176820f06161342002c0030d460adc00282cf06c20b3c15b811905cd001600984d10012004400b861d0012004c1f280030d46019c15b801110320d3c002847507d6405482683e5010600140058092802f18d445b83370d850046001834f0012004c35182b710320014008880f052d004600480030d46004c1a782b7103200141f28ff50d0a15c403088170ace1864002807f0aa21b1c2ce862706ba002c7b88b9b049e0b5c254879f0fa6177c2f08011002e087c4d48ba71bae284a00bcc3b07ae313a009c0090bae000c35180090d1a004c10a84b303c9004e00182b70232005a006c0530aae0e5a004c0030d460124004800d009a04842f2810b0aee15bc75c80130c463f2c268401383de00ba006c0090092000c35182b7069e003401f82110072386c00986230061004e02484d1007e0034004804900060cb422e8013065a084442f83e50d460d4c4bb8fc3084e134c2d585b112da0d24236401380060cb422e800d056e1a8c0248009007200fc70d834f002500e61f2857703463972006c04909a2000c15b8009001a01241f2801992b63fd42d19058801f15dc01c8684801b000c1a7800900921a8c0068063001e2934032801900160c3a032c6210ade0ffc2cd400f80060124031800d069e00244ad9037005e314403f8633001e11c41b48589065d018e02d80088033019421f400d80060d3c0048049056e016c26886a310be006403182348013012400186a3056e002416783608013000c0048049001a134435182b712b63f2c30f8296801b0024001804907ca1a8c15b81a31fea0032004c04910be002401f8215050202f441d403f809200fa031c06305d9018642f86a312b6089414b8621033d00fe00182b70d46134419680ff05d90026001834f009201840048d35066a0f9426882f3007d002600186a300c200240844061a00601241f28121009e018469a8003069e0cd4268895b007f18cc03f800b080200fa036c089010a02dc061892c80c7033407f4061a16206d42d940498006047c08c82b7096601843fe804880c3400c00182b70d4612cc342811f023200541944057804a00a42534049802a007a01fc0fd1ac100e603084ef11250066351895b003100be007803e8033056c007809a802f1a8c1bd82ec8027002c04d400d8d0a00262b890028007000c15c800d060e00240099091013a096c85440138012001c00182b900120034009843b1e1609a4024852b001600e2009c003001a002415c814921523e8c21e809d0c2601ea004c003001a00240098fcd11ba1342009c2b900263d1c40c808d08b60a42009c2b904d2004c00b84d08027006415c8309060e09a47d18d75017e13141b98ffd0a46047c00980cd02a61222009c84302b213cc009833f04fe0a0c1d14013a14a07cc0e4826a8013000c15c800d060e00bc00481fd04ba095c19f90790646097c36182b9060e089c11683091f46004c1c68529201213c40aa84eb012e12d2009d07908be0b4c80481a1058e1a843224009805e00340048f8907a2105a004c003005e004c00482b9060e08a4268806300d9004e15c8307044e08b4184884300261222017c003001a0ae41848307005e077402682cf0ffe064419e838f0c260b4c0ca402f8006003415c830704d2005c02b845b005e217c14d83e9046d00be001800d00ae3e8c04584dd0a2e00bc13182c308d5)) (q (ReplayFast.packedGroup 6 0x3c84c40078052001a005c0290196000c005801d1329002e4c6801113361abc01480cb0006002c00289970d1203243d0802b1322023c36b84c9131d004601480cb000a265c06380108057000c35380b88053000c34d8029099601d43564029932a00ac00b8fd1131a142c01485d7133100ae00b86b10d5e264c139899a805300144cb898d0c16002c34485c30ff602143d084c91322263c0159012802f002c00289970d12005c03d80290062000c34f8ed10436031406180348063000c4cc8031010a001403e40318052005c03d800b000a265c34480312156132c01ac99b132a044c35785ff1f0500c617a86ad0e9e0ff2014c0030d4e00d4001869f000e044c00289970016005c03d80cb132a000c302868900523e0c35986af130e266c15c800980b6084c0044029819600140088996800f032c003899f003b00144cb85cd0996021200bc007133e02e404780070992267a008c5bf1331002e003899f001602e400882f5099625ec4c483112122261a008c3150632261c00b8988801709a44c48311130e0c644bd811d131e0c5c4c18085000a265c2e185cd1332032c7e8848b0c3a24ac400898d132a264c202899a800b0174005801d072a002c00e8fdb13060144049861f132a191c024898f0d16003c01885d50d5e42444c383130fba1f4c0028e6d101602141ae846500224174095401d801601244c7868b001e00c44ca897b0052017c4cd86af003a262408983191f05017e3f084ce805301442fe86091336017c4c1401d8016012401882f50d5a133c33c89328017265402886470092263c34580310d4e263400e8607001625ec014899b0d5e10a44c4803585ea02e2014c031102615c46ce80290d62264c34d8413106500a6124835d1b3a07bc3098571001625ec4c68049131e1a2c01481ff1305002e024898f1322125c028898d0c8e265400e868b001e00d42a487bb0f361ebc254835d0492266c35780810016264c1ad8983212204a201ac0490a5600d2028c031132a01444c840938c0e18244c68fdb1305012608e80310d361324042899512f62644028809304d2023c4c481130396086c4cc8049072637346e789388127181c05f898c80a31a7c06580510126027c04886191bca0a8405183cb0cca2f1c167802e81471864167859c80a3186439780a900a1024e0658093001e379430c90a1011602bc0e58113014625ec4f78a0313e61a6c5238233024a27c474585a51d2a0ae403040a3a156291c0668acb153e2c34578898f06320494357860101450336066898900ae034a066c3191dde18aa049c4c90125032e0038b49019a2b640658aab133a1a6c068805d03962ccc50381ad019e2c74006836d2185033e0668ad900ba2ccc4ce81b101962aac58e8125019e2c3c0688a0701a73bec31540d180ba033456c80cb155626745998b1d0466424456140cf800e13245a440cd800e37945a440cb800e1a7c5a440818a0a0fea02cc059010100463578010806700cc4a840019f460002064c50b05b5030e17884cb0019027e08e805d099d02160428075811e000a028c61900ea1cbc061837100a101d680a8075013d02be05788708053094c0148196818b18443178411064e197a061c09f117102be1ba8e6d08f202ba060cf3310ae394a02ec05d013502f672c8e55097a38ba05dc2371f22387205cc091133d02be1c4900f0c32379c8378355010d014640588b9119e014478140a98782233a053c8d90e9a238200fc01f02e6059a02ec4cb000500d670884d08063001c4cf402f80ba2f8a007c00f0abe100c30d8035125600c2007c035212202a4058802f014e02e4007828d09da087c05740b988060d0c01a40a7814e02de35187d9000502c66f28002815f2cc42848b0c81532aec2848ab4801f003c01a8fdb0805029e54f8509154502960a782b920fa0f3a051cdb91f05028605083b5076237ca050cf4d077a37ba04fc56f0d3a3da46ea80d105120e84730409b8006024e046808f85e20032046c0910005022e0068090811306c47c1407980f2036c332408789f60f4a042c091000e2bba040c0810565020e0cc8e1080470334011406183a601ba029caf316062c5c58d81771625008e05d82aa801b09a417b800d0d3a0b2c011811d099e014c030868501d223147fa40618cfe0f0c06185dc80a7014c00a83c280a71a140748f6880470054165826905ee003434e806107061154267802300a6155c426407f95962b4c5648ad702ee2b3a029c3e5115a0e2c0294061859e018436c404d81a243b2006c015001a0474026407d8b86265a034ca8b150e29ec53f823314f90136456804c80cf196481a404d809a09a417b800d00ce12e436186552069013613482f70d5601f402682cb08aa20d4029400d899e0134033806904d20bdc7e888ad00fa027424586ab001a0e9c38f8443191d00361c0800c80d3133c13482f700ce01f4026838507ca0e9445686ab00a6155c1cb806880c72244066806280fb01340114067809a019c011407b92f614444c7406b8d121a2c58440678de2209c5a040659546049458a406381f20aaa030c4bb073210e4267404f843240d2026c26905ee22b4027804d059e4064769897f1c21015e54c81251599013e13482f70d360db41be804d0492014c02782cb059e058c2ce859920323b4c310867f01ea07ac82682a51502) (ReplayFast.packedGroup 5 0x40d4183830903020c142758846801b001c1958311063a003459080150226006c1994015863a0c4419580050196146c58a88d90eba1dec19880151b7e0072006c007001a0c74188832b000a032c00d8331002a0a8400ec5bf1659006e3bd80178eba236458a400d8656044c00689fe802b409c545400d827e00b2002c5d7000a026c00180eb0052005434d8db3001a1d543e28639218d003634d875f015602b41e9801b00dd0016001808d05e2003400180170e3a1b0c00a808d0d3600ac002801d055e0ae400c8fa306120fdc0308099032201041e9401d8bf6010c001869b215600a411c80151b660cd404682f106da030c015800f000a0044003807300d2044c03582411f06019200bc0150006023434d802b0052030c6d9809b002e14a43aa8bb9211d005e0018015011a00ac42f8005000642ac01485191a76005434d8db30d8202ec04d81bf066a0234178836d09fe00ac06181cb00220b2c03c83e5013201842c080870d0a019c273800700e601a4089806b002e030400e8b1b16062c5c2c487c880570bc4264800c8053000c855801500221a6c30e83b9069640d431b8029050a0064015826d05820254258885e8057000c2eb83b92156001400a869b0972011c42f83e50b021792014c61d0cca1ce41374005802a004430c800501e2000c00280110c320d2c81a863707722f8c2ba859d0442005414f828501660064160400580060234008861905e240540278be30aea1a6c6d98015044202ec0158bc7177240d403382df01aa03bc52386cb0c32167405a8be30d0215d401780451b6601740e582f10e6e205c1a88183048a0014438808502260282002c05d0c32167402285830c8e0e641d5800500aa072c353811300d200a412380310f96174a018c78100b209e4795402f861a09841ec402b8006023417880110c32167433283cb00190056008802b002a00ba015c02b00ba424408e8fd100061a6c30885fb00ba00c404682f11b66410c007800700d601a401a8ad300ae2b245668a9915960d9c03b40438006195c81a403580e600d458a8abb1546029c59840358c9e411a015c003125642ac018809d212218cc7e88d3b0d86149427f869b1b66001c035807f0c9e02240158af680630044001861d07721c6c495817d088a11dc033829f002218741a580030d3642ac32e82df00320a6409a80948057000c5838b21165a05dc5984029805210bc40340299e9a10dc7a7401d9f06343200bc0bd1e6a090c7968f31097a3a32008c2cf0119002e344873e800f00a40658005132e172c4cf85bf13323b444c485cd010a001c00b800b0c0a1a248488fdb0d3e13244c38043130a))) (q (q (ReplayFast.packedGroup 4 0xc00b90430a95005e3dd87bd0f361c447028365026d002e0d88003002e00643dd87bd0f861e6c3d4877f00360ccc708852b003a002c011831d15422a7c552862b054227ba011ca97156e40ec55a401d8d6636ec54b8125156d006e35a831105423f6c55b8ab5157a1b5c55940198ca2153a00bc1b100063a3c1b29043036207c42a586b506221eec1508fdb157a2acc00b8ab6802b00240d88003011a00ac00782f5000a1a6c145804d0046005483b86cb122614ac0f8854b0d6a0c443dd82a1157a2acc55b8ab5002f1e6c36b401580060ae434d81bf04b6009c36140138106426a004c0b100122b42006c0030d3619fc08d80a500061a6c012800d01d23fd2006cfa305720e0a004c0030d3600345978013001e2c1c3458091001215bc81b8a4915162cc478387a100e100260098b07001e02dc551800d165e00140658007165a181400a8abb0572002459886af002e006424b8b14802f02dc00280cb000e2a8c009800f160e2cb400a8abb0632005a00cc78b002f42444ff40158c0a1a2c3598311002e1eda009c0b700061324045400d8006003434f8aa2801b003455d82b900263c2c0068abb0032423c0014013801a2aec2cf801500260ae400280030d36384481a8309030208340194015801a2aec00982b90b3e0014001869b1c22) (ReplayFast.packedGroup 3 0xc0a005c011000602dc34d808d06da00ac00782f5001200140d8800b054a005400681cb0766004c00b8f82801b424400640179b76371c146824d14f5005601e8d9d0071004e3458a0d1b890036001808d05ea002c00480b70d3600ac00780690c9e0a3480381f08017002c00880050006023417a80630106073407685af039600dc1508021005601ac00980f300da00240d8800f016e1a6c165811b022e02640258061012e003436580730a563e0c2a58311002e2ada005c0090362004400180b70d3602341b6802b001e0054005801f00322c0c58d868b0d5e17f47c1831913f60a847ed811b00a60d3405240198362)) (q (ReplayFast.packedGroup 2 0x1e8c06387c70f1a1e9438a8ad7191210242608137007604e2000c003011a0bd40058011000a005453f800107660c4c8488aae8003000c04682f5159a02dc54c869900562b2c24b868b00ae1a6c1b6800f001200fc567800d00021f043d390072035000635986af155e2b5c08b8000801b072c4f981131b76) (q (ReplayFast.packedGroup 1 0x2dc00480051596015c566800100220a847ed8021001900464f9811301a5003654c8699092e0a847ed8ad3159216fc23183670dae1f9456a879f0f32) (ReplayFast.packedGroup 0 0x5d000a032c003800b00060234015800f05ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27817 : (runProg 6 (evenMask 217) (s27817,get4 s27817 0) p27817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h74 h76 h84 h90 h94 h95 h107 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z4915 u20 20) u84 84),Z909,Z909⟩,⟨Z1939,(R Z5479 u107 107),Z1939,Z1939⟩,⟨(R u62 Z2780 62),Z6815,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2073,Z5612,Z2073,Z2073⟩,⟨(R u121 Z2962 121),Z7176,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,(R (R Z5146 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u62 Z2351 62),Z5711,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7343 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4749 u76 76),Z705,Z705⟩,⟨Z1759,Z5256,Z1759,Z1759⟩,⟨Z2556,Z5821,Z2556,Z2556⟩,⟨Z3620,Z7624,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4012 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z4972,Z1046,Z1046⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z6863,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4244,Z292,Z292⟩,⟨Z1228,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z5647,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7209,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4548,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1565,(R (R Z5165 u20 20) u84 84),Z1565,Z1565⟩,⟨(R u126 Z2390 126),Z5732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3449,Z7416,Z3449,Z3449⟩⟩,⟨⟨(R Z754 u95 95),(R Z4774 u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1813 u107 107),Z5286,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2619 52),Z5858,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3713,(R Z7743 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4092,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1077,Z4998,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5548,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2868 127),Z6917,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4356,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5111 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),Z5668,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3207 126),(R Z7251 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5184 u20 20) u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2443 127),(R Z5759 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3505,(R Z7450 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z799,(R Z4841 u76 76),Z799,Z799⟩,⟨(R u108 Z1846 108),Z5419,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2668 52),Z6211,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4150 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z5019,Z1115,Z1115⟩,⟨Z2041,Z5584,Z2041,Z2041⟩,⟨(R Z2928 u128 128),Z6965,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4422,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1377,Z1377⟩,⟨Z2318,Z5689,Z2318,Z2318⟩,⟨Z3339,(R Z7298 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z652,Z4652,Z652,Z652⟩,⟨Z1723,Z5232,Z1723,Z1723⟩,⟨Z2495,Z5784,Z2495,Z2495⟩,⟨Z3589,Z7540,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z847 65),(R Z4887 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,(R Z5455 u107 107),Z1903,Z1903⟩,⟨Z2741,Z6756,Z2741,Z2741⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R Z4919 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1950,Z5490,Z1950,Z1950⟩,⟨(R u62 Z2787 62),Z6832,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2077,(R Z5622 u107 107),Z2077,Z2077⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7182,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4506,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5151 u20 20) u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u62 Z2360 62),Z5715,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z7357 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z5264,Z1764,Z1764⟩,⟨(R u52 Z2576 52),Z5828,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3663,(R Z7654 u95 95),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4050 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,Z4979,Z1054,Z1054⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨Z2826,Z6869,Z2826,Z2826⟩⟩,⟨⟨Z296,Z4322,Z296,Z296⟩,⟨Z1232,(R (R Z5098 u20 20) u84 84),Z1232,Z1232⟩,⟨(R Z2157 u44 44),(R Z5654 u107 107),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7221,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z515,Z4560,Z515,Z515⟩,⟨(R Z1579 u63 63),(R (R Z5169 u20 20) u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2396,Z5738,Z2396,Z2396⟩,⟨Z3456,Z7422,Z3456,Z3456⟩⟩,⟨⟨Z770,(R Z4782 u76 76),Z770,Z770⟩,⟨(R Z1817 u107 107),Z5296,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2651,Z5866,Z2651,Z2651⟩,⟨Z3719,(R Z7776 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,(R Z5003 u107 107),Z1084,Z1084⟩,⟨(R u71 Z2016 71),Z5559,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u52 Z2885 52),(R Z6922 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4372,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1316 90),(R (R Z5116 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2282 108),(R Z5673 u107 107),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7265,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z628,Z628⟩,⟨(R u65 Z1689 65),(R (R Z5190 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5766,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3521,Z7465,Z3521,Z3521⟩⟩,⟨⟨(R Z806 u76 76),(R Z4846 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u108 Z1853 108),Z5435,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2674 52),(R Z6309 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3782⟩⟩,⟨⟨⟨Z163,(R (R Z4160 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1124 u94 94),Z5030,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z5593,Z2053,Z2053⟩,⟨(R u57 Z2938 57),Z6976,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4434 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R (R Z5133 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2323,Z5694,Z2323,Z2323⟩,⟨Z3353,(R Z7310 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z676,Z4664,Z676,Z676⟩,⟨Z1739,Z5242,Z1739,Z1739⟩,⟨(R u57 Z2509 57),(R Z5793 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7572,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),(R Z4899 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z5459,Z1914,Z1914⟩,⟨Z2749,Z6780,Z2749,Z2749⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨Z1955,Z5501,Z1955,Z1955⟩,⟨(R u126 Z2800 126),(R Z6841 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z264,Z4216,Z264,Z264⟩,⟨(R Z1203 u20 20),(R (R Z5069 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2081,Z5630,Z2081,Z2081⟩,⟨(R u57 Z3021 57),(R Z7192 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),(R (R Z5155 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),(R Z5722 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3434,Z7383,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z5271,Z1771,Z1771⟩,⟨Z2596,Z5835,Z2596,Z2596⟩,⟨Z3689,Z7675,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z4989,Z1064,Z1064⟩,⟨(R u7 Z1984 7),Z5529,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2853 127),Z6903,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4332,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R (R Z5103 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2163 108),Z5659,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7231,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4568,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5174 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2406,Z5743,Z2406,Z2406⟩,⟨Z3472,Z7431,Z3472,Z3472⟩⟩,⟨⟨Z777,(R Z4822 u76 76),Z777,Z777⟩,⟨(R u52 Z1824 52),Z5301,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2658,Z6005,Z2658,Z2658⟩,⟨Z3737,Z7798,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4132 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z5568,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u52 Z2897 52),(R Z6936 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4384,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5120 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5680,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3318,Z7272,Z3318,Z3318⟩⟩,⟨⟨Z638,Z4624,Z638,Z638⟩,⟨(R u65 Z1698 65),Z5216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2481 108),Z5772,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3531,Z7476,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4857 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1862 108),Z5446,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2683 52),(R Z6493 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4168 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5039,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z5598,Z2059,Z2059⟩,⟨(R u57 Z2943 57),(R Z6995 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4460,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1424 90),(R (R Z5138 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,Z5699,Z2334,Z2334⟩,⟨Z3372,Z7325,Z3372,Z3372⟩⟩,⟨⟨Z680,Z4684,Z680,Z680⟩,⟨Z1746,Z5248,Z1746,Z1746⟩,⟨(R u121 Z2538 121),(R Z5804 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,(R Z7599 u95 95),Z3610,Z3610⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4907 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1923,Z5467,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z6787,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z4964,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1965,Z5509,Z1965,Z1965⟩,⟨(R u126 Z2809 126),(R Z6850 u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,Z4232,Z270,Z270⟩,⟨Z1212,(R (R Z5089 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z5640,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7202,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4534,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2382 126),Z5727,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z7405,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,(R Z5279 u107 107),Z1782,Z1782⟩,⟨(R (R Z2610 u116 116) u122 122),Z5853,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3707,(R (R Z7733 u28 28) u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z4994,Z1073,Z1073⟩,⟨(R u7 Z1992 7),Z5539,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2860 127),Z6909,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5107 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R u74 Z2175 74) 108),Z5664,(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,⟨(R u62 Z3183 62),Z7242,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4576,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1649,(R (R Z5179 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2431,Z5750,Z2431,Z2431⟩,⟨Z3498,(R (R Z7444 u28 28) u95 95),Z3498,Z3498⟩⟩,⟨⟨Z787,(R Z4834 u76 76),Z787,Z787⟩,⟨Z1831,Z5307,Z1831,Z1831⟩,⟨(R Z2662 u116 116),Z6173,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨Z2914,Z6943,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5124 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5684,Z2295,Z2295⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩,⟨⟨Z647,Z4636,Z647,Z647⟩,⟨(R u65 Z1704 65),Z5222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2487 108),Z5777,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R Z4866 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,Z5450,Z1888,Z1888⟩,⟨Z2726,Z6749,Z2726,Z2726⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4177 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5052,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2068,Z5606,Z2068,Z2068⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4478 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R (R Z5142 u20 20) u84 84),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z5705,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z7333 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z691 74),Z4716,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1752,Z5252,Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z5811 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7615,Z3615,Z3615⟩⟩,⟨⟨Z897,(R (R Z4911 u20 20) u84 84),Z897,Z897⟩,⟨Z1930,Z5471,Z1930,Z1930⟩,⟨(R Z2771 u125 125),Z6810,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z4916 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1943,Z5484,Z1943,Z1943⟩,⟨(R u62 Z2781 62),Z6817,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4184 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z5615,Z2074,Z2074⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4492,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1472,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1472,Z1472⟩,⟨(R u62 Z2354 62),Z5712,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7347,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,Z5258,Z1760,Z1760⟩,⟨Z2560,Z5824,Z2560,Z2560⟩,⟨Z3642,(R Z7634 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4020 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,Z4973,Z1047,Z1047⟩,⟨Z1972,Z5522,Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6864,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨(R Z1229 u84 84),(R (R Z5095 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z5648,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7217 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z493,(R Z4554 u107 107),Z493,Z493⟩,⟨Z1574,(R (R Z5166 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z5733,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z7417,Z3451,Z3451⟩⟩,⟨⟨Z758,(R Z4778 u76 76),Z758,Z758⟩,⟨Z1814,Z5288,Z1814,Z1814⟩,⟨(R u52 Z2620 52),Z5860,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3715,(R Z7751 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z4999,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z5549,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2869 127),Z6918,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4358,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R Z5112 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u44 44),Z5669,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7252 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z621,(R Z4590 u107 107),Z621,Z621⟩,⟨Z1659,(R (R Z5185 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2449 u107 107),Z5761,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3506,(R Z7455 u95 95),Z3506,Z3506⟩⟩,⟨⟨Z800,(R Z4842 u76 76),Z800,Z800⟩,⟨Z1848,Z5425,Z1848,Z1848⟩,⟨(R u52 Z2669 52),Z6245,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4152 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5026 u107 107),Z1118,Z1118⟩,⟨Z2044,Z5588,Z2044,Z2044⟩,⟨(R (R Z2929 u116 116) u128 128),Z6968,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4428,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u95 95),(R (R Z5130 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,Z5690,Z2319,Z2319⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨Z1724,Z5233,Z1724,Z1724⟩,⟨(R u108 Z2498 108),Z5786,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3591,Z7541,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R Z4891 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,Z5456,Z1905,Z1905⟩,⟨Z2743,Z6757,Z2743,Z2743⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3914,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),Z4923,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5491,Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z6833,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4204,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5066 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2078,(R Z5623 u107 107),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7189,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4514,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5152 u20 20) u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u62 Z2362 62),(R Z5717 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,(R Z7364 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5265,Z1765,Z1765⟩,⟨Z2585,Z5830,Z2585,Z2585⟩,⟨Z3670,Z7661,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4052 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z4985,Z1056,Z1056⟩,⟨Z1976,Z5526,Z1976,Z1976⟩,⟨Z2829,Z6871,Z2829,Z2829⟩⟩,⟨⟨Z297,Z4326,Z297,Z297⟩,⟨(R Z1233 u84 84),(R (R Z5099 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2159 u10 10) u44 44),Z5655,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u108 Z3107 108),Z7222,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z519,Z4562,Z519,Z519⟩,⟨Z1606,(R (R Z5170 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2401,Z5739,Z2401,Z2401⟩,⟨Z3458,(R Z7425 u95 95),Z3458,Z3458⟩⟩,⟨⟨Z771,(R Z4801 u76 76),Z771,Z771⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨Z2652,Z5869,Z2652,Z2652⟩,⟨Z3722,(R Z7782 u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,Z5004,Z1086,Z1086⟩,⟨(R u71 Z2018 71),Z5560,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6926,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4374,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5117 u20 20) u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u108 Z2285 108),(R Z5674 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7266,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,(R Z4610 u107 107),Z631,Z631⟩,⟨(R u65 Z1692 65),Z5210,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5768,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3522,Z7468,Z3522,Z3522⟩⟩,⟨⟨(R Z807 u76 76),(R Z4847 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 Z1855 108),Z5437,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2677 52),(R Z6311 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4162 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),Z5034,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,Z5594,Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z6983 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4438,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u95 95),(R (R Z5134 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2325,Z5695,Z2325,Z2325⟩,⟨Z3355,Z7314,Z3355,Z3355⟩⟩,⟨⟨(R Z677 u10 10),Z4668,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1740,Z5244,Z1740,Z1740⟩,⟨(R u57 Z2512 57),(R Z5794 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,Z7582,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z856 65),(R Z4901 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5461,Z1919,Z1919⟩,⟨Z2757,(R Z6784 u95 95),Z2757,Z2757⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4935,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5503,Z1956,Z1956⟩,⟨(R u126 Z2803 126),(R Z6842 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z267,(R Z4220 u107 107),Z267,Z267⟩,⟨(R Z1205 u20 20),(R (R Z5070 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2082,Z5636,Z2082,Z2082⟩,⟨(R u57 Z3022 57),(R Z7193 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4528,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),(R Z5723 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3437,Z7385,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z5272,Z1773,Z1773⟩,⟨Z2605,Z5841,Z2605,Z2605⟩,⟨Z3690,Z7677,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,Z4068,Z35,Z35⟩,⟨Z1067,Z4991,Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z5530,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z6905,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z306 7),(R Z4334 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),(R (R Z5104 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u74 Z2166 74) 108),Z5660,(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7232,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4570,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5175 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2408,Z5744,Z2408,Z2408⟩,⟨Z3488,Z7436,Z3488,Z3488⟩⟩,⟨⟨Z778,(R Z4824 u76 76),Z778,Z778⟩,⟨Z1825,Z5303,Z1825,Z1825⟩,⟨Z2659,Z6007,Z2659,Z2659⟩,⟨Z3738,Z7800,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4136 u20 20) u84 84),Z88,Z88⟩,⟨Z1101,Z5009,Z1101,Z1101⟩,⟨(R u71 Z2023 71),Z5570,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2902 u64 64),Z6938,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4386 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R Z5121 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5681,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R u65 Z1700 65),Z5218,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z5774,Z2482,Z2482⟩,⟨Z3534,Z7495,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z4862 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u116 116),Z5447,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6718,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3806⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4170 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z5040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z5600,Z2061,Z2061⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4464,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1427,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1427,Z1427⟩,⟨Z2336,Z5700,Z2336,Z2336⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩,⟨⟨(R u74 Z683 74),Z4688,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1749,(R Z5249 u107 107),Z1749,Z1749⟩,⟨(R u121 Z2541 121),(R Z5805 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7606,Z3611,Z3611⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4908 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z5468,Z1924,Z1924⟩,⟨(R Z2767 u125 125),Z6788,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4002 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4966,Z969,Z969⟩,⟨Z1966,Z5515,Z1966,Z1966⟩,⟨(R u126 Z2812 126),Z6856,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z287,Z4236,Z287,Z287⟩,⟨Z1217,(R (R Z5090 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7203,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4540,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 Z1520 62),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),Z5728,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7411,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z5281 u107 107),Z1787,Z1787⟩,⟨(R Z2611 u122 122),Z5854,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3708,(R (R Z7735 u28 28) u95 95),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,Z4995,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5540,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2862 127),Z6910,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5108 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u74 Z2177 74) 108),Z5665,(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,⟨(R u62 Z3191 62),(R (R Z7248 u28 28) u95 95),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4578,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5180 u20 20) u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u127 Z2435 127),(R Z5755 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3500,(R Z7445 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z788,(R Z4836 u76 76),Z788,Z788⟩,⟨(R u52 Z1834 52),Z5308,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2663 u116 116),Z6175,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,Z5015,Z1106,Z1106⟩,⟨Z2033,Z5577,Z2033,Z2033⟩,⟨Z2920,(R Z6950 u95 95),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z337 7),Z4400,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5125 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z5685,Z2310,Z2310⟩,⟨Z3326,Z7282,Z3326,Z3326⟩⟩,⟨⟨Z649,Z4640,Z649,Z649⟩,⟨Z1706,Z5223,Z1706,Z1706⟩,⟨Z2489,Z5779,Z2489,Z2489⟩,⟨Z3574,(R Z7513 u95 95),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5451,Z1893,Z1893⟩,⟨Z2729,Z6751,Z2729,Z2729⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R (R Z4178 u20 20) u84 84),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5608 u107 107),Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z7022,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4482,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R (R Z5143 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z5708 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7334 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z693,(R (R (R Z4733 u20 20) u76 76) u84 84),Z693,Z693⟩,⟨Z1754,Z5253,Z1754,Z1754⟩,⟨(R u121 Z2548 121),(R Z5812 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7618,Z3616,Z3616⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,(R Z5475 u107 107),Z1931,Z1931⟩,⟨Z2772,Z6811,Z2772,Z2772⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z4917 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,Z5485,Z1945,Z1945⟩,⟨(R u62 Z2783 62),Z6822,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4194,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,(R Z5617 u107 107),Z2075,Z2075⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7179 u95 95),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4502,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1490,(R (R Z5149 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u62 Z2356 62),Z5713,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7354 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z5262,Z1762,Z1762⟩,⟨(R u52 Z2563 52),Z5825,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3645,Z7637,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4028 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z4976,Z1049,Z1049⟩,⟨Z1973,(R Z5523 u107 107),Z1973,Z1973⟩,⟨Z2821,Z6866,Z2821,Z2821⟩⟩,⟨⟨Z294,Z4316,Z294,Z294⟩,⟨(R Z1230 u84 84),(R (R Z5096 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2128 121),Z5650,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7219,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,(R Z4556 u107 107),Z503,Z503⟩,⟨(R Z1577 u63 63),(R (R Z5167 u20 20) u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2393 126),Z5735,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,Z7418,Z3452,Z3452⟩⟩,⟨⟨Z764,(R Z4780 u76 76),Z764,Z764⟩,⟨(R Z1815 u107 107),Z5289,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2623 52),Z5863,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3716,(R Z7754 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,Z5000,Z1081,Z1081⟩,⟨(R u71 Z2012 71),(R Z5556 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,Z6920,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z326 71),Z4360,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2279 108),Z5670,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u127 Z3254 127),(R Z7254 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z623,(R Z4592 u107 107),Z623,Z623⟩,⟨(R u1 Z1663 1),(R (R Z5187 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5762,Z2454,Z2454⟩,⟨Z3517,Z7461,Z3517,Z3517⟩⟩,⟨⟨Z804,(R Z4843 u76 76),Z804,Z804⟩,⟨(R u108 Z1849 108),Z5427,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2671 52),Z6305,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3778⟩⟩,⟨⟨⟨Z141,(R (R (R Z4154 u20 20) u84 84) u107 107),Z141,Z141⟩,⟨Z1121,(R Z5027 u107 107),Z1121,Z1121⟩,⟨Z2047,Z5590,Z2047,Z2047⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6972 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4430,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u95 95),(R (R Z5131 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2320,Z5691,Z2320,Z2320⟩,⟨Z3351,Z7308,Z3351,Z3351⟩⟩,⟨⟨Z655,Z4656,Z655,Z655⟩,⟨Z1726,Z5235,Z1726,Z1726⟩,⟨(R Z2504 u128 128),(R Z5791 u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R Z4892 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z5457,Z1908,Z1908⟩,⟨Z2744,Z6758,Z2744,Z2744⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z4924,Z943,Z943⟩,⟨Z1952,Z5494,Z1952,Z1952⟩,⟨(R u62 Z2790 62),(R (R Z6839 u28 28) u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1197,(R (R Z5067 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2079,Z5626,Z2079,Z2079⟩,⟨Z3018,Z7190,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4516,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5153 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),(R Z5718 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z7371,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,Z5266,Z1766,Z1766⟩,⟨Z2592,Z5832,Z2592,Z2592⟩,⟨Z3675,Z7667,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z4987,Z1058,Z1058⟩,⟨Z1977,Z5527,Z1977,Z1977⟩,⟨Z2848,Z6873,Z2848,Z2848⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨(R Z1234 u84 84),(R (R Z5100 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2160 u10 10) u44 44),Z5656,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7224,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4564,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1609,(R (R Z5172 u20 20) u84 84),Z1609,Z1609⟩,⟨Z2402,Z5740,Z2402,Z2402⟩,⟨Z3470,Z7427,Z3470,Z3470⟩⟩,⟨⟨Z774,(R Z4811 u76 76),Z774,Z774⟩,⟨Z1819,Z5299,Z1819,Z1819⟩,⟨Z2655,Z5961,Z2655,Z2655⟩,⟨Z3733,(R Z7784 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4124 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1088,Z5005,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5562,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2890 52),Z6933,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4376,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5676 u107 107),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7267,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4612 u107 107),Z632,Z632⟩,⟨(R u65 Z1694 65),Z5212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5769,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,Z7469,Z3524,Z3524⟩⟩,⟨⟨(R Z809 u76 76),(R Z4853 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1857,Z5441,Z1857,Z1857⟩,⟨(R u52 Z2678 52),Z6321,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3801⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4164 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1127 u94 94),Z5036,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,Z5595,Z2057,Z2057⟩,⟨(R u57 Z2940 57),Z6986,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1393 u95 95),(R (R Z5135 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,Z5696,Z2330,Z2330⟩,⟨Z3357,Z7320,Z3357,Z3357⟩⟩,⟨⟨(R Z678 u10 10),Z4676,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1741,Z5245,Z1741,Z1741⟩,⟨(R u57 Z2518 57),(R Z5800 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,(R Z7589 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z859,(R (R Z4904 u20 20) u84 84),Z859,Z859⟩,⟨Z1920,Z5462,Z1920,Z1920⟩,⟨Z2758,Z6785,Z2758,Z2758⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4954,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,Z5504,Z1961,Z1961⟩,⟨(R u126 Z2806 126),(R Z6843 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z268,Z4224,Z268,Z268⟩,⟨(R Z1207 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7195,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4530,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),Z5725,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,Z7387,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1776,Z5273,Z1776,Z1776⟩,⟨(R (R Z2607 u116 116) u122 122),Z5848,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3691,(R Z7699 u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z4992,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5536,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2856 127),Z6906,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R (R Z5105 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2167,Z5661,Z2167,Z2167⟩,⟨(R u62 Z3181 62),(R Z7238 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z551,Z4572,Z551,Z551⟩,⟨(R Z1630 u64 64),(R (R Z5176 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2412,Z5747,Z2412,Z2412⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩,⟨⟨Z779,(R Z4828 u76 76),Z779,Z779⟩,⟨(R u52 Z1828 52),Z5304,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2660 u116 116),Z6041,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z7809,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4138 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨Z2907,Z6939,Z2907,Z2907⟩⟩,⟨⟨Z334,(R Z4388 u107 107),Z334,Z334⟩,⟨Z1352,(R (R Z5122 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5682,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3321,Z7277,Z3321,Z3321⟩⟩,⟨⟨Z644,Z4632,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5219,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z5775,Z2484,Z2484⟩,⟨Z3545,(R Z7503 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R Z4864 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5448,Z1871,Z1871⟩,⟨Z2719,Z6724,Z2719,Z2719⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4172 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z5045,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2062,Z5602,Z2062,Z2062⟩,⟨(R u57 Z2946 57),(R Z7003 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4470,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1433 90),(R (R Z5140 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2342 u125 125),Z5702,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z685 74),Z4700,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1750,Z5250,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z5808 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4909 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1925,Z5469,Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z6800,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z4967,Z1023,Z1023⟩,⟨Z1968,Z5516,Z1968,Z1968⟩,⟨(R u126 Z2813 126),Z6858,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z288,Z4238,Z288,Z288⟩,⟨Z1223,(R (R Z5091 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z5644,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4542,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1554,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z5729,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7412,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5282 u107 107),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u122 122),Z5855,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3710,(R Z7741 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,Z4996,Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z5545,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2865 127),Z6911,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4348,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5109 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,Z5666,Z2207,Z2207⟩,⟨(R u62 Z3193 62),(R Z7249 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z599,Z4580,Z599,Z599⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5181 u20 20) u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u127 Z2437 127),(R Z5757 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3501,(R Z7446 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4838 u76 76),Z794,Z794⟩,⟨(R u52 Z1837 52),Z5310,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2664 u116 116),(R Z6195 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4146 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨Z2036,Z5581,Z2036,Z2036⟩,⟨(R (R Z2925 u116 116) u128 128),Z6953,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4408,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5127 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z5687,Z2313,Z2313⟩,⟨Z3335,Z7295,Z3335,Z3335⟩⟩,⟨⟨Z650,Z4642,Z650,Z650⟩,⟨Z1712,Z5229,Z1712,Z1712⟩,⟨(R u108 Z2491 108),Z5781,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3575,(R Z7533 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4879 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z5452,Z1898,Z1898⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4179 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5609,Z2070,Z2070⟩,⟨(R u121 Z2957 121),Z7026,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4484,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R (R Z5144 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z5709,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z696 74),(R Z4739 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1755,Z5254,Z1755,Z1755⟩,⟨(R u121 Z2550 121),(R Z5814 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,Z7620,Z3618,Z3618⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4913 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1936,(R Z5476 u107 107),Z1936,Z1936⟩,⟨(R u62 Z2774 62),Z6812,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R Z4918 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1949,Z5486,Z1949,Z1949⟩,⟨(R u62 Z2786 62),Z6823,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4196,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R Z5619 u107 107),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7181,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4504,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5150 u20 20) u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u62 Z2358 62),Z5714,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z7356 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z5263,Z1763,Z1763⟩,⟨(R u52 Z2572 52),Z5826,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3649,(R Z7646 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4036 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z4977,Z1051,Z1051⟩,⟨Z1974,Z5524,Z1974,Z1974⟩,⟨Z2825,Z6868,Z2825,Z2825⟩⟩,⟨⟨Z295,Z4318,Z295,Z295⟩,⟨(R Z1231 u84 84),(R (R Z5097 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2131 u107 107),Z5653,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z7220,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4558,Z514,Z514⟩,⟨(R Z1578 u63 63),(R (R Z5168 u20 20) u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2394 126),Z5736,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,Z7420,Z3454,Z3454⟩⟩,⟨⟨Z765,(R Z4781 u76 76),Z765,Z765⟩,⟨(R Z1816 u107 107),Z5290,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2632,Z5864,Z2632,Z2632⟩,⟨Z3718,(R Z7770 u95 95),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4108,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1082,Z5002,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5557 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z6921,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4362,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R (R Z5115 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2280 108),(R Z5672 u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7259 u95 95),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,(R Z4594 u107 107),Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5188 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z5764,Z2463,Z2463⟩,⟨Z3519,Z7463,Z3519,Z3519⟩⟩,⟨⟨(R Z805 u76 76),(R Z4845 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1851,Z5433,Z1851,Z1851⟩,⟨(R u52 Z2672 52),Z6307,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4158 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1123 u94 94),Z5029,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z5592,Z2052,Z2052⟩,⟨(R u57 Z2933 57),(R Z6973 u95 95),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u95 95),(R (R Z5132 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2322,Z5693,Z2322,Z2322⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩,⟨⟨(R Z675 u10 10),Z4660,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1729,Z5241,Z1729,Z1729⟩,⟨Z2507,(R Z5792 u107 107),Z2507,Z2507⟩,⟨Z3595,Z7549,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),(R Z4896 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z5458,Z1909,Z1909⟩,⟨Z2748,Z6773,Z2748,Z2748⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3976 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z4925,Z958,Z958⟩,⟨Z1953,Z5497,Z1953,Z1953⟩,⟨(R u62 Z2792 62),(R Z6840 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z261,Z4212,Z261,Z261⟩,⟨Z1198,(R (R Z5068 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2080,Z5628,Z2080,Z2080⟩,⟨(R u57 Z3020 57),Z7191,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4522,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5154 u20 20) u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u62 Z2365 62),(R Z5719 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3433,Z7377,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R Z5268 u107 107),Z1770,Z1770⟩,⟨Z2593,Z5833,Z2593,Z2593⟩,⟨Z3677,Z7673,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,Z4988,Z1062,Z1062⟩,⟨(R u7 Z1981 7),Z5528,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z6902,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5102 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R Z2162 u10 10) u44 44),Z5657,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7227,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4566,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,(R (R Z5173 u20 20) u84 84),Z1614,Z1614⟩,⟨Z2403,Z5741,Z2403,Z2403⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩,⟨⟨Z775,(R Z4814 u76 76),Z775,Z775⟩,⟨(R u52 Z1821 52),Z5300,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2657,Z5963,Z2657,Z2657⟩,⟨Z3735,(R Z7786 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4130 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1098,Z5006,Z1098,Z1098⟩,⟨(R u71 Z2021 71),Z5564,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u52 Z2891 52),Z6934,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4380,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5119 u20 20) u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5677 u107 107),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3317,Z7269,Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z4614 u107 107),Z635,Z635⟩,⟨(R u65 Z1695 65),Z5214,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5771,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3525,Z7474,Z3525,Z3525⟩⟩,⟨⟨(R Z810 u76 76),(R Z4856 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1859 108),Z5443,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2680 52),Z6323,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3803⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4166 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1128 u94 94),Z5037,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,Z5596,Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4448,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1421 90),(R (R Z5136 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2332,Z5698,Z2332,Z2332⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z679 74),Z4680,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1744,Z5247,Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z5802 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7591 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z864,(R (R Z4906 u20 20) u84 84),Z864,Z864⟩,⟨Z1921,Z5466,Z1921,Z1921⟩,⟨Z2761,Z6786,Z2761,Z2761⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3992 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4963,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,Z5506,Z1963,Z1963⟩,⟨(R u126 Z2807 126),(R Z6845 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,Z4228,Z269,Z269⟩,⟨Z1210,(R (R Z5088 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u57 Z2086 57),Z5639,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7196,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4532,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1515 62),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z5726,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7398,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1777,Z5275,Z1777,Z1777⟩,⟨(R (R Z2608 u116 116) u122 122),Z5850,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3696,Z7712,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z4993 u107 107),Z1072,Z1072⟩,⟨(R u7 Z1990 7),Z5537,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2859 127),(R Z6907 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2171 74),(R Z5663 u107 107),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 Z3182 62),Z7241,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4574,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5178 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u127 Z2430 127),Z5748,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3491,Z7441,Z3491,Z3491⟩⟩,⟨⟨Z780,(R Z4832 u76 76),Z780,Z780⟩,⟨(R u52 Z1830 52),Z5305,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2661 u116 116),Z6043,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,Z7822,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4140 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨Z2031,Z5574,Z2031,Z2031⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5123 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5683,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩,⟨⟨Z646,Z4634,Z646,Z646⟩,⟨(R u65 Z1703 65),Z5220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2485 108),Z5776,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3546,Z7504,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),(R Z4865 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,Z5449,Z1879,Z1879⟩,⟨Z2725,Z6725,Z2725,Z2725⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4176 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5051,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z5603,Z2067,Z2067⟩,⟨(R u57 Z2948 57),Z7010,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4474,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5141 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u125 125),Z5703,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7332,Z3376,Z3376⟩⟩,⟨⟨(R u74 Z689 74),Z4712,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1751,Z5251,Z1751,Z1751⟩,⟨(R u121 Z2544 121),(R Z5809 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,Z7613,Z3614,Z3614⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4910 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1928,Z5470,Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z6808 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z4971,Z1032,Z1032⟩,⟨Z1969,Z5518,Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z6860,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,Z4240,Z289,Z289⟩,⟨Z1224,(R (R Z5092 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5645,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7208,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4546,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1564,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z5730,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R Z7413 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1794,(R Z5283 u107 107),Z1794,Z1794⟩,⟨Z2613,Z5857,Z2613,Z2613⟩,⟨Z3712,(R Z7742 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4086 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z4997,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5546,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2866 127),Z6912,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R (R Z5110 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z5667,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7250 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5183 u20 20) u84 84),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u127 Z2441 127),(R Z5758 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3503,(R Z7447 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z4840 u76 76) u107 107),Z798,Z798⟩,⟨Z1845,Z5418,Z1845,Z1845⟩,⟨(R u52 Z2667 52),Z6209,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5018,Z1114,Z1114⟩,⟨Z2038,Z5582,Z2038,Z2038⟩,⟨(R (R Z2926 u116 116) u128 128),Z6964,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4416,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R (R Z5128 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2316,Z5688,Z2316,Z2316⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨Z1713,Z5230,Z1713,Z1713⟩,⟨(R u108 Z2493 108),Z5783,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3579,Z7539,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R Z4881 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5454,Z1902,Z1902⟩,⟨Z2740,(R Z6755 u95 95),Z2740,Z2740⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4180 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z5611,Z2071,Z2071⟩,⟨(R u121 Z2961 121),Z7173,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4486,Z387,Z387⟩,⟨Z1469,(R (R Z5145 u20 20) u84 84),Z1469,Z1469⟩,⟨Z2348,Z5710,Z2348,Z2348⟩,⟨Z3385,Z7338,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u94 94),(R Z4747 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,Z5255,Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z5818,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4914 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1937,(R Z5478 u107 107),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z6813,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27817 ok27817)
