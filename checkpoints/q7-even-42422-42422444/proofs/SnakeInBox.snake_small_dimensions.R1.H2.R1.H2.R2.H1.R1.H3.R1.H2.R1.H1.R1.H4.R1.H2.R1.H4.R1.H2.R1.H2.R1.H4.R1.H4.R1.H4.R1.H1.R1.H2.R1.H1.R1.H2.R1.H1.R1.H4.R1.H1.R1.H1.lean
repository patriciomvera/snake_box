import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s42499 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 6124985642184786214924) (lf 90117)) (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1008900880974020652) (lf 1695823) (lf 1695823)) (node (lf 62129453998121) (lf 9372062998708729348180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92368641532038) (lf 3506553) (lf 7969903248337021779988) (lf 92368641532038)) (node (lf 7449468971) (lf 15704342618) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 8855355988668131672116) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090831) (lf 1130484879457419272) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 864783496760524840) (lf 8781587021274110623786) (lf 14027202705)) (node (lf 1414162721943142426) (lf 1053928081825792028) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745501) (lf 1080969471201968192) (lf 745501) (lf 745501)) (node (lf 8523800679) (lf 1130494776672829472) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397517) (lf 1144042957541720170) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 864783492264230952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1035953265466703944) (lf 1876069) (lf 1876069)) (node (lf 3522835) (lf 1103509466550960216) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597573) (lf 3424599) (lf 7305604284502109274124) (lf 1597573)) (node (lf 128104984289447) (lf 123158187999296) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972619) (lf 9371900847131911159852) (lf 14966972619) (lf 14966972619)) (node (lf 1117024664621465828) (lf 9150666042126304673878) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 95118293082253) (lf 11543830572) (lf 7231844337501482516506) (lf 95118293082253)) (node (lf 106114751766673) (lf 131956831289446) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881991) (lf 1008905279020679220) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 1103463281961631756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 8191327255104513048646) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 9150548916650155622428) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 8486466149786613104704) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905708437736) (lf 138003608223780) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10625612834976808796176) (lf 131951865233436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 8265060171711282511912) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 8634031101774372962380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277089) (lf 6272559592575707807752) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 7305586274501646270484) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 16643981384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 9150620983040286703660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224444023324234498250) (lf 1080992560946430042) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253959) (lf 15033491552) (lf 792724797103849508) (lf 253959)) (node (lf 12148170915) (lf 8412471988117571960860) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 9372062981116543303732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587504) (lf 1130491477332590612) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822230220957683957892) (lf 1080966174479351866) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55530505183301) (lf 9150620974244193681436) (lf 55530505183301) (lf 55530505183301)) (node (lf 139652943757518) (lf 9150639008433912496192) (lf 139652943757518) (lf 139652943757518)) (node (lf 17114783967) (lf 1130517867088445482) (lf 17114783967) (lf 17114783967))) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 8486511172588747358248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 9150593979034708475980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 8191047997842755108872) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3375473) (lf 7231844334202947633172) (lf 581639)) (node (lf 11068262641749675245580) (lf 126458065109076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 8486367063997741006900) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 9372063005305799114848) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 837755301926486044) (lf 999907975236206628) (lf 5435957261)) (node (lf 12013854871) (lf 7822230220953321111580) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930391) (lf 1144016568389943354) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 1130517865746268182) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 128649974726663) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 123709555343520) (lf 117653784674376) (lf 123709555343520) (lf 123709555343520)) (node (lf 3383707) (lf 1130534361507938372) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 810742496966901804) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 1144030862041104468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3244363) (lf 7305577262904345001996) (lf 286727)) (node (lf 57727112241161) (lf 12482986042) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 7896125292435443646508) (lf 7449747535) (lf 7449747535)) (node (lf 108807751456828358694338600) (lf 1053959967663145046) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 221195) (lf 3359103) (lf 8191327227616722354196) (lf 221195)) (node (lf 62125695672361) (lf 125359358771296) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098997070629994644) (lf 954862083089530932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 140203773485287) (lf 137997836386312) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 1026913083346157608) (lf 8191291214212866113584) (lf 1812111379)) (node (lf 1126002723126591642) (lf 918820091930968092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 696397) (lf 918839883140268096) (lf 696397) (lf 696397)) (node (lf 16712130791) (lf 1130514567882424352) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971467575444) (lf 92369446043676) (lf 87971467575444) (lf 87971467575444)) (node (lf 40136939708425) (lf 918826688061177896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 1080990361923141704) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211543) (lf 1130534363252768862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3178845) (lf 7231844329804901122060) (lf 1597575)) (node (lf 127555161366694) (lf 131954281152576) (lf 127555161366694) (lf 127555161366694)) (node (lf 16040845519) (lf 9150548925446248644652) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621465768) (lf 1035951066443415642) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112710479093893) (lf 12483387450) (lf 882790193923653658) (lf 112710479093893)) (node (lf 132504104607913) (lf 136355146301546) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804250415255) (lf 1080962874132348980) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662138928) (lf 1130491476795719692) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182981046450943836164) (lf 1144008872681259052) (lf 8781695123058330501190) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 1053928081825939484) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 9371909865326282195008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089211) (lf 1130500274633703462) (lf 2089211) (lf 2089211))) (node (node (lf 10625756967207516225552) (lf 98967321215016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745161) (lf 954855486019764264) (lf 57730333745161) (lf 57730333745161)) (node (lf 56631493189671) (lf 963882476483821644) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195173) (lf 7674512142180183867400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 8559964871516177481748) (lf 2483200005)) (node (lf 129205167038635) (lf 13690945612) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 9371999926323713490988) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444022773874507946) (lf 1144046255204073562) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647215) (lf 15301959780) (lf 882798990016725028) (lf 647215)) (node (lf 1466515) (lf 9371702679952213475356) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 918836584605384762) (lf 48934106603593) (lf 48934106603593)) (node (lf 974947) (lf 1130514567077117972) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 126452897726536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289283) (lf 9371999917527620468764) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 112156226453576) (lf 53332690018337) (lf 53332690018337)) (node (lf 3187075) (lf 1130512369932877872) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 8634103139577201721384) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941383) (lf 963886874530332756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178801) (lf 792708304429416456) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3482023) (lf 7969741118750436147220) (lf 1630343)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 954862082686779444) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 8855491123045232099428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 1008892087766876188) (lf 972891874627551268) (lf 3288604689)) (node (lf 135251876954262) (lf 837755298638151708) (lf 135251876954262) (lf 135251876954262)) (node (lf 1117015867454570708) (lf 9150620990736868098106) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1859795) (lf 137999044345882) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 136348502523994) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 7822230227550390878248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806339) (lf 1144031961552699464) (lf 6778806339) (lf 6778806339)) (node (lf 3260681) (lf 1130525565549002822) (lf 3260681) (lf 3260681))) (node (node (lf 10847144907794660253702) (lf 12080185396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912724082829) (lf 9150395803058917769260) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243913) (lf 9150593983432754987092) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 8560181037701221892104) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 8191020978444014092300) (lf 286739)) (node (lf 2751766537) (lf 131953878499386) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 9150503889449974857772) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659625) (lf 8412724221582542372950) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1269899) (lf 3473791) (lf 765694402843934742) (lf 1269899)) (node (lf 91882494649641645491191848) (lf 136354475212896) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641470535) (lf 8634031088580233429044) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017742) (lf 1130511267736879112) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 1080956277062172683) (lf 8781650074967428808752) (lf 10403094675)) (node (lf 2089147) (lf 8633995046589074866204) (lf 2089147) (lf 2089147)) (node (lf 1826911) (lf 7896161332227578953792) (lf 1826911) (lf 1826911)) (node (lf 17114783959) (lf 1130534359092019232) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214846491) (lf 10469572636) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745223) (lf 1026913080728682536) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132933) (lf 1117021358502264904) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326231) (lf 5903588682303826657288) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3318163) (lf 882782497342259212) (lf 1335443)) (node (lf 127555161366664) (lf 14227767368) (lf 127555161366664) (lf 127555161366664)) (node (lf 62128917192783) (lf 1053936877918961708) (lf 62128917192783) (lf 62128917192783)) (node (lf 1630363545429098570) (lf 1144037459110920282) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 1138760) (lf 8781587012478017601562) (lf 7526974222789667537028)) (node (lf 1080969475564863656) (lf 139654620758136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804653068487) (lf 8486511179185817124916) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192074449) (lf 1130500272888872972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 8781695128555888640080) (lf 117110136283283)) (node (lf 14161600707) (lf 8412724189696705167388) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 1080969471202115648) (lf 123710025162959) (lf 123710025162959)) (node (lf 16779215084) (lf 1130517866820010022) (lf 16779215084) (lf 16779215084))) (node (node (lf 123708011454621) (lf 112161460944936) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 1008898681950912552) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1053954470105006156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 5682272789415183171592) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 7305604288900155785236) (lf 13221568645)) (node (lf 1053944578930204810) (lf 128656551526476) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1080987069898670284) (lf 837768492777685044) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 15906726061) (lf 8634112177562782056544) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 15704612970) (lf 999895880608120868) (lf 1695889)) (node (lf 3557187621) (lf 7822194192156302082076) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 9371864826031473524794) (lf 66526426882121) (lf 66526426882121)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429642899) (lf 954875280517398604) (lf 14429642899) (lf 14429642899)) (node (lf 117111747289221) (lf 6862963506918730334248) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 1117004865827602504) (lf 123710025179345) (lf 123710025179345)) (node (lf 3252619) (lf 1130525564072607792) (lf 3252619) (lf 3252619))) (node (node (lf 55528894275619) (lf 116559775957036) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 8855491090059883266088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394310) (lf 9150548947436481200212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326257) (lf 999873890375467016) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 7453367392674450538516) (lf 9740205138888510980100)) (node (lf 129754184655018) (lf 126458199326806) (lf 129754184655018) (lf 129754184655018)) (node (lf 1744981) (lf 1080962874132201524) (lf 1744981) (lf 1744981)) (node (lf 69826438324303) (lf 9150639029324633423974) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 1080949681804935196) (lf 1071975465952673828) (lf 10805715085)) (node (lf 8120705065) (lf 864776896402423836) (lf 8120705065) (lf 8120705065)) (node (lf 6376087627) (lf 9372026955618059157562) (lf 6376087627) (lf 6376087627)) (node (lf 2040053) (lf 1130511268944838682) (lf 2040053) (lf 2040053))) (node (node (lf 102264984453258) (lf 1144037459983581280) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217821735768159698950) (lf 8855247895680004816936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 131948912263240) (lf 15369789635) (lf 15369789635)) (node (lf 3195149) (lf 1130522267282505802) (lf 3195149) (lf 3195149))) (node (node (lf 15503515811) (lf 12080332852) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 9371783753541599313964) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 8634112170965712289876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 8781587002582412951560) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 6272568601973985820684) (lf 1106053)) (node (lf 7046832169) (lf 112163071557696) (lf 7046832169) (lf 7046832169)) (node (lf 14027448519) (lf 8265096202707324796972) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803301) (lf 9371972927815693402198) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42334217805837) (lf 10470088732) (lf 8191237156723686408214) (lf 42334217805837)) (node (lf 91882494649641645356941328) (lf 131956697071716) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 103367511432038939215151126) (lf 963869282344288308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341966) (lf 1130522262853320712) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013723795) (lf 810742499986800684) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 175926222913568) (lf 954848888949997596) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001999) (lf 9150539929242110165056) (lf 53332690001999) (lf 53332690001999)) (node (lf 2023639) (lf 138001863180324) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 1116985074618269736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008066820260036) (lf 954875277229064268) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326235) (lf 5534689829625983565832) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7674638245168773726220) (lf 1089541)) (node (lf 58827026571307) (lf 15301640264) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192777) (lf 8855446056262632734764) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411962059) (lf 1053968763756265562) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 14362402902) (lf 1044923081459793952) (lf 385041)) (node (lf 1466419) (lf 7527028272577902870556) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9150620987438333214772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856689) (lf 1130525561656688652) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810733704834072708) (lf 1026919680415924276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8338874188302428700867) (lf 9371954881531346681884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340878) (lf 8855446067257749012544) (lf 123160269340878) (lf 123160269340878)) (node (lf 210015244697694) (lf 1130534359494672422) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 123158188531868) (lf 123156577386536) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979639883) (lf 1080956277062582312) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608643239) (lf 8412724216084984234060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326247) (lf 5903651732698609958920) (lf 3326247) (lf 3326247)))) (node (node (node (lf 882786900221427845) (lf 3244399) (lf 8191048004439824875540) (lf 882786900221427845)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 7822284277342989189172) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 15906676941) (lf 9150639026026098540640) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 16644137080) (lf 972885277557686308) (lf 1187857)) (node (lf 16376045746) (lf 8486276978811053899804) (lf 16376045746) (lf 16376045746)) (node (lf 66526963769417) (lf 8265105217603160948794) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007219) (lf 1130496975025029142) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 1117009264881107028) (lf 50029859676187) (lf 50029859676187)) (node (lf 954875284410613892) (lf 774711500924616744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709958062288) (lf 1035944469373550664) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 1130517868833275972) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 6862999537914772619308) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1035944469373599828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 8560036922513145774088) (lf 3178809) (lf 3178809)))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 7674737328758622568468) (lf 756683911430455428)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 7896125296833490157620) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 110621361578709332567638062) (lf 9150666053121420951658) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456905) (lf 774711497837576203) (lf 8781587019075087368230) (lf 11879456905)) (node (lf 1531963) (lf 954848888547246108) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 105559156654144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2023543) (lf 1130525562596212762) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1144040758518464614) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 837761895707918376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007331) (lf 1053965465221333064) (lf 15504007331) (lf 15504007331)) (node (lf 3244303) (lf 1130525566220091472) (lf 3244303) (lf 3244303))) (node (node (lf 2751782949) (lf 128654940913716) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 864785692495446060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66527500738601) (lf 9150639019429028773972) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 6272559594774731063308) (lf 155653)) (node (lf 57727649128487) (lf 12482838586) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 1116987273641525292) (lf 5436465227) (lf 5436465227)) (node (lf 66527500509225) (lf 1008923970718351446) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 92368641532036) (lf 3187075) (lf 8560199058696801173524) (lf 92368641532036)) (node (lf 7449468967) (lf 16107044954) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 9150503893848021368884) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140203907735783) (lf 1130485978969063432) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 92368305455144) (lf 8781695107665167712298) (lf 7674638256168252833928)) (node (lf 12550824107) (lf 1116978477548503068) (lf 12550824107) (lf 12550824107)) (node (lf 794709) (lf 1116998268757803072) (lf 794709) (lf 794709)) (node (lf 8523800663) (lf 1130496975696117792) (lf 8523800663) (lf 8523800663))) (node (node (lf 86322065875085) (lf 1117024658043895920) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 7896071247040891846696) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 1080989262411497544) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 1130531064315183192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3490135) (lf 7453178237092054122508) (lf 1138823)) (node (lf 128104447402121) (lf 125357211287616) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714443) (lf 963864884297777196) (lf 16040714443) (lf 16040714443)) (node (lf 9150666052579048063144) (lf 9372026971011221946454) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112710479126669) (lf 11543863340) (lf 7305631313796454940698) (lf 112710479126669)) (node (lf 132504104607917) (lf 136354877866086) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881943) (lf 1026919677798596660) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 1130484879725854732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 8560262136579375169606) (lf 1220629)) (node (lf 5033730115) (lf 1008892084881145884) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451407) (lf 8634040102376557953088) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905708437720) (lf 138004279394340) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10625756950164884652048) (lf 136349911810076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333810761) (lf 8412634124301227360296) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273252903) (lf 8855392030659290234956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293473) (lf 7231790284410349322248) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 7453160227091591118868) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 17046683720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 9371981911925203976236) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224444023324234498218) (lf 1117021358502264922) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385031) (lf 15033171979) (lf 936839987327189028) (lf 385031)) (node (lf 12148170899) (lf 8486258964412544385052) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 9150449853951027707962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919390896) (lf 1130494775867523092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954862087519248516) (lf 1116998269764829248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 55531042054213) (lf 9371981903129110954012) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 9150666030031676768320) (lf 1843297) (lf 1843297)) (node (lf 17114718431) (lf 1130525563669954602) (lf 17114718431) (lf 17114718431))) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8634085125178692206632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 9371954907919625748556) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391789) (lf 720650709586149384) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3408241) (lf 7305631310497920057364) (lf 1122439)) (node (lf 1351106279510458404) (lf 128657088397396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151123) (lf 8855301945472603127860) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929895) (lf 8634112179761805312100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 85771235688476) (lf 1044943972181000228) (lf 2214731785)) (node (lf 1368215) (lf 810733700873879580) (lf 1368215) (lf 1368215)) (node (lf 136904298930389) (lf 9150593969139103825978) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056419) (lf 1130525562327777302) (lf 2056419) (lf 2056419))) (node (node (lf 85231410240267290920763402) (lf 128652189450330) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 47834058006599) (lf 9150359772062875484200) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 1008923970718318664) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 1130514570432561222) (lf 3178761) (lf 3178761))) (node (node (lf 10846892702916925472774) (lf 139649520484396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996941) (lf 8264952087519248678956) (lf 5167996941) (lf 5167996941)) (node (lf 57731273498697) (lf 8412724220483030745172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 8560172030501967134728) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 7453151215494289850380) (lf 155659)) (node (lf 3288670245) (lf 123157785346106) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 918828888023990316) (lf 5302214727) (lf 5302214727)) (node (lf 108807751488355205487591464) (lf 1080981565830021206) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 352267) (lf 3383707) (lf 8560262109091584475156) (lf 352267)) (node (lf 62126769446957) (lf 126458870415456) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8265096207105371308084) (lf 1761367) (lf 1761367)) (node (lf 131407411994831) (lf 1130494775062216712) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 1035920280117379083) (lf 8781587024572645507120) (lf 1812127763)) (node (lf 1581243) (lf 8265060165114212745244) (lf 1581243) (lf 1581243)) (node (lf 696349) (lf 8265060184905422045248) (lf 696349) (lf 696349)) (node (lf 16712130775) (lf 1130517866417356832) (lf 16712130775) (lf 16712130775))) (node (node (lf 87971467575436) (lf 94568469331996) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933703852103) (lf 954855485617012776) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603338648727093284) (lf 1117019159478976584) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227927) (lf 1130534363923857512) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3162463) (lf 7305631306099873546252) (lf 1204363)) (node (lf 1044931881915957384) (lf 136352327729216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125297862) (lf 9371909854331165917228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621449384) (lf 1053965465221333082) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 112711552835717) (lf 12886007872) (lf 999883785980117018) (lf 112711552835717)) (node (lf 132503030800529) (lf 139653681234026) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 1116991671688183860) (lf 122609976631495) (lf 122609976631495)) (node (lf 1657386792661942320) (lf 137998104821772) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182981059645553156100) (lf 864790093830291508) (lf 8191327260602071187536) (lf 10182981059645553156100)) (node (lf 14161584323) (lf 1080949679992815644) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 1008911876090445888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2056427) (lf 1130511269750145062) (lf 2056427) (lf 2056427))) (node (node (lf 10625756967207516209168) (lf 102265856147496) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 99135754527527676485877828) (lf 8265096200508301541416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 65428391780391) (lf 1008918473160212556) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227941) (lf 7969660047360073564168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 8781325800401094754324) (lf 4630814725)) (node (lf 837764100167843978) (lf 123158993305676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556881) (lf 9150666019036560490540) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177963) (lf 1144050653250650202) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 972870983906312228) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 6641602571436743295004) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 8265060181606887161914) (lf 66526426882133) (lf 66526426882133)) (node (lf 974899) (lf 1130517865612050452) (lf 974899) (lf 974899))) (node (node (lf 1252047976952643590) (lf 128652189450312) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 125907840311491) (lf 9150666010240467468316) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 1008918473160097864) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195139) (lf 1130514568956166192) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 8634112146776456478760) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941351) (lf 8265105231896812109908) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211569) (lf 882780298319003656) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3359091) (lf 7305676346494193844244) (lf 1122313)) (node (lf 130304007577771) (lf 14362034262) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 98962086887476) (lf 14430134467) (lf 14430134467)) (node (lf 69826572574767) (lf 9371999957110039068772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 1035913685531148316) (lf 999913472794427428) (lf 5436088337)) (node (lf 4362510377) (lf 8264979100320919928860) (lf 4362510377) (lf 4362510377)) (node (lf 136354006221012) (lf 9371981919621785370682) (lf 136354006221012) (lf 136354006221012)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 837755303000948874) (lf 139647305891930) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 98531217785703672605851654) (lf 810740297943646248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 123151745499208) (lf 7181492323) (lf 7181492323)) (node (lf 3293449) (lf 1130531063107223622) (lf 3293449) (lf 3293449))) (node (node (lf 10847144907794593103878) (lf 112162266251316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 9371756731943835041836) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243881) (lf 9371954912317672259668) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473729) (lf 7969930263337716285448) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 8559955859918876213260) (lf 548883)) (node (lf 7046766629) (lf 136351925076026) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 9371864818334892130348) (lf 7449731143) (lf 7449731143)) (node (lf 136905372803303) (lf 8486511197877514797142) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1400971) (lf 3506559) (lf 792716001010810902) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 139653010145376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 8855392017465150701620) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144046262788374758) (lf 1130512367248523272) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 1080956278874701864) (lf 8781695110963702595632) (lf 12013707411)) (node (lf 17047224506) (lf 8855355975473992138780) (lf 17047224506) (lf 17047224506)) (node (lf 53332690034775) (lf 954868680159297600) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089207) (lf 137999849668644) (lf 2089207) (lf 2089207))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 1035920280117641256) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229124) (lf 1144042956669141064) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 630578717038575624) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3342687) (lf 891789696731217932) (lf 1597587)) (node (lf 1400875) (lf 14362001480) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1116987273641672748) (lf 53331750395977) (lf 53331750395977)) (node (lf 1630363545429098538) (lf 1053967664244621402) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 13691347020) (lf 8781650062872800903194) (lf 7527046280383705464964)) (node (lf 1080961228892078224) (lf 6346436651858344083484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 8855446060660679245876) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074417) (lf 1130512367516958732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525670533) (lf 98965106933812) (lf 8560289168072744091736) (lf 117108525670533)) (node (lf 15235342531) (lf 8634085118581622439964) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862871) (lf 1116998268757950528) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 1130522264866586662) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454609) (lf 116559507521576) (lf 123708011454609) (lf 123708011454609)) (node (lf 50033081294923) (lf 1026913080728829992) (lf 50033081294923) (lf 50033081294923)) (node (lf 108203214782563847118798886) (lf 1080976068271882316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 7969669054559328321544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 7453178241490100633620) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 131955086458956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008921229322190992) (lf 8264979113515059462196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175177957) (lf 8855473106447699329120) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 16107233392) (lf 1044931877552914468) (lf 1695883)) (node (lf 3557187605) (lf 774704903854850076) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332425) (lf 954865381624414266) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023669) (lf 1130488178931875862) (lf 2023669) (lf 2023669))) (node (node (lf 117657878806662) (lf 112159514902604) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907840311429) (lf 774711499716657192) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179297) (lf 963886874261880904) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 1130531061630828592) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 117659287601196) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228362) (lf 9150638995239772962856) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9076870068535266394278) (lf 9371909876321398472788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 1044909887320260616) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 7674728321559367811092) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 128657222615126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973385299) (lf 1116991671688036404) (lf 5973385299) (lf 5973385299)) (node (lf 69826438324271) (lf 9371999958209550696550) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 1071978764487606308) (lf 11879456909)) (node (lf 171528109326376) (lf 8265006121918684200988) (lf 171528109326376) (lf 171528109326376)) (node (lf 6376087579) (lf 9372062984415078187066) (lf 6376087579) (lf 6376087579)) (node (lf 2007269) (lf 1130512368456482842) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 1053968763756265479) (lf 1286173) (lf 1286173)) (node (lf 127007486173379) (lf 9150395800859894513704) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789603) (lf 136347495645256) (lf 15369789603) (lf 15369789603)) (node (lf 3244301) (lf 1130525565817438282) (lf 3244301) (lf 3244301))) (node (node (lf 1035920284480454790) (lf 123157382692916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 864785691287486508) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227529) (lf 8855473099850629562452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 8560262102494514708488) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 6493929530858903093260) (lf 1138821)) (node (lf 57727649128457) (lf 116561118134336) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966989007) (lf 8634031084182186917932) (lf 14966989007) (lf 14966989007)) (node (lf 132506789388457) (lf 9150621006130030886998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 80999653353768227677749252) (lf 10470121500) (lf 8191246163922941165590) (lf 80999653353768227677749252)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110882003) (lf 8265105214304626065460) (lf 122610110882003) (lf 122610110882003)) (node (lf 1144045712696983758) (lf 1130525561388253192) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14161207443) (lf 810742500255236140) (lf 7969930297422576746566) (lf 14161207443)) (node (lf 12953460897) (lf 8265096193911231774748) (lf 12953460897) (lf 12953460897)) (node (lf 69825498701911) (lf 9371900858127027437632) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 138001997414436) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1144006672785145896) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008067021611204) (lf 8265096220299510841420) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178785) (lf 5682263782215928414216) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3424613) (lf 7969876222341210996748) (lf 872488965)) (node (lf 58827831877675) (lf 15435874376) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 9150593961442522431532) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411962027) (lf 1080990361923141722) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1106010) (lf 8191291205416773091360) (lf 647185)) (node (lf 3959857203) (lf 7822176177757792567324) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 9150639001836842729524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057660081) (lf 1130534357749841932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954848892909928580) (lf 1080962875944468532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 9150611967044938924060) (lf 1613893) (lf 1613893)) (node (lf 139653010940118) (lf 9371954901322555981888) (lf 139653010940118) (lf 139653010940118)) (node (lf 210015244632158) (lf 1130500274902138922) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 123158188531856) (lf 125355600674856) (lf 123158188531856) (lf 123158188531856)) (node (lf 58829979607107) (lf 1116985074618417192) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777095) (lf 8486511192379956658252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162411) (lf 693629111821877256) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3285391) (lf 8559982885914686996500) (lf 73735)) (node (lf 26941055131661) (lf 14227816532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 9371999954911015813216) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 17046757502) (lf 1044942872669356068) (lf 1140957193)) (node (lf 134152566751380) (lf 8633850931400998748188) (lf 134152566751380) (lf 134152566751380)) (node (lf 12691900407449987498068) (lf 1008908577555562554) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056439) (lf 1130500273559961622) (lf 2056439) (lf 2056439))) (node (node (lf 50029725442067) (lf 1144030862645379156) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878448541828) (lf 8264916056523206393896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709958062240) (lf 1053958868151468104) (lf 123709958062240) (lf 123709958062240)) (node (lf 3416479) (lf 1130525565414785092) (lf 3416479) (lf 3416479))) (node (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 810742495758942252) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 1053958868151517268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 6494019600652427411464) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 8191246162823429537812) (lf 79174032212100)) (node (lf 3288719399) (lf 15033172058) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 918833286070501428) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332299202606) (lf 9372063010803357253738) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940553) (lf 774711504212951080) (lf 8191327237512327004198) (lf 14026940553)) (node (lf 32439015923739) (lf 85767947354140) (lf 32439015923739) (lf 32439015923739)) (node (lf 794715) (lf 1008911876090298432) (lf 794715) (lf 794715)) (node (lf 8523817079) (lf 1130531060154433562) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 1080992560946429959) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 8264979106917989695528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442819) (lf 1080987063388209224) (lf 15772442819) (lf 15772442819)) (node (lf 3260687) (lf 1130531063778312272) (lf 3260687) (lf 3260687))) (node (node (lf 22542605918217) (lf 131953475846196) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 8265006130714777223212) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 57731139051561) (lf 9371999948313946046548) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 6493920523659648335884) (lf 286725)) (node (lf 2751782921) (lf 112162668904506) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 1144008871808401452) (lf 5436465223) (lf 5436465223)) (node (lf 108807751488355205487820840) (lf 1026938369496268886) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3219847) (lf 7969930269934786052116) (lf 1138699)) (node (lf 1450033) (lf 16643981402) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 9371864822732938641460) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192058063) (lf 1130488177992351752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 92368305602600) (lf 7969876242132420296752) (lf 1204243)) (node (lf 12550824091) (lf 7822338307344378200092) (lf 12550824091) (lf 12550824091)) (node (lf 794701) (lf 1144019866924679232) (lf 794701) (lf 794701)) (node (lf 7986798679) (lf 1130500274231050272) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223348365) (lf 1144046256076603504) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 864783493472190504) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339076) (lf 1117018059967332424) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227925) (lf 1130534362850115672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3227993) (lf 7969687071156861091852) (lf 1204359)) (node (lf 128104984289417) (lf 126456722931776) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 8265105209906579554348) (lf 14966972615) (lf 14966972615)) (node (lf 1080992019110461608) (lf 9372062999808240975958) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552868493) (lf 12080701492) (lf 7453205266386399789082) (lf 112711552868493)) (node (lf 132503030833297) (lf 139653412798566) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 1035926877187555380) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129454063665) (lf 1130485979237498892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1080958477897957420) (lf 8781623065464292442182) (lf 46732801187861)) (node (lf 5033746499) (lf 1026906483659063324) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451359) (lf 8855401031261475225664) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933528) (lf 138004682096676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756967207516225564) (lf 139648446742556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852041) (lf 9150503887250951602216) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808365639) (lf 9150539935839179931724) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326241) (lf 7305577260705321746440) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 7674521155976508391444) (lf 2483134469)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595533) (lf 8855491092258906521644) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224444023324234301610) (lf 1144042956669141082) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 385055) (lf 15033524320) (lf 999890383049900068) (lf 385055)) (node (lf 1532083) (lf 8855193845887406506012) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 1053944574500208698) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 1130496974890811412) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237015) (lf 112155286896647) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 8855491083462813499420) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 9372062987713613070400) (lf 6510338081) (lf 6510338081)) (node (lf 1148555360443678942) (lf 1130531061228175402) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8855446054063609479208) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 9150611993433217990732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440941) (lf 747672307484622856) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3441009) (lf 7453205263087864905748) (lf 1237127)) (node (lf 1351104630041640972) (lf 131955623329876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430150867) (lf 9150449850652492824628) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 8855473108646722584676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473609) (lf 918820095219302428) (lf 1071965570347876388) (lf 3288473609)) (node (lf 2023591) (lf 8264952078723155656732) (lf 2023591) (lf 2023591)) (node (lf 1117015867454570708) (lf 8634112156672061128762) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 85232590831888008332066826) (lf 131950724382810) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 9371720700947792756776) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 1026938369496236104) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 1130517868967493702) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 102266661453876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8486313016404165951532) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 8634085149367948017748) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 7674512144379207122956) (lf 286731)) (node (lf 26940786647049) (lf 126456320278586) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8265060173910305767468) (lf 6375989323) (lf 6375989323)) (node (lf 132506789404901) (lf 1117010363385856086) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 614411) (lf 3408255) (lf 8781623037976501747732) (lf 614411)) (node (lf 62125695672337) (lf 128657893703776) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 8412670159695316156468) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773485263) (lf 1130496974085505032) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82814444134824463330082835) (lf 1035920282600914984) (lf 8560262124484747264048) (lf 82814444134824463330082835)) (node (lf 17114341563) (lf 8412634117704157593628) (lf 17114341563) (lf 17114341563)) (node (lf 630813) (lf 8633995066380284166208) (lf 630813) (lf 630813)) (node (lf 2040055) (lf 1130525562998865952) (lf 2040055) (lf 2040055))) (node (node (lf 86321998758028) (lf 98966515908636) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874311) (lf 92365017120808) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474425541) (lf 1144040757645852744) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277079) (lf 5460866824533992112136) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3211615) (lf 7453205258689818394636) (lf 1335435)) (node (lf 127554691580040) (lf 139650862661696) (lf 127554691580040) (lf 127554691580040)) (node (lf 1712209) (lf 1008900880974168108) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 1080987063388209242) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 12886040640) (lf 8191237158922709663770) (lf 112711552966797)) (node (lf 132504104607889) (lf 136355548954736) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631447) (lf 1144013269855060020) (lf 122609976631447) (lf 122609976631447)) (node (lf 1657386792259289136) (lf 1130494775330652172) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516339626131) (lf 98965375221812) (lf 8560262142076933308496) (lf 99516339626131)) (node (lf 15235326147) (lf 1116978477548650524) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 1026926274868363328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056379) (lf 1130512369261789222) (lf 2056379) (lf 2056379))) (node (node (lf 106113677893777) (lf 105564391079976) (lf 106113677893777) (lf 106113677893777)) (node (lf 99135754491495030974873608) (lf 8412670153098246389800) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 61029808136231) (lf 1026932871938129996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309861) (lf 8191020976244990836744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 6272586620770541846548) (lf 9463472261)) (node (lf 1053944578930204834) (lf 125358016593996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132505178579089) (lf 9372026947921477763116) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906726117) (lf 9150612004428334268512) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 15435874315) (lf 882802288551657508) (lf 1187979)) (node (lf 12550824083) (lf 774704902646890524) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 8486421110491804434490) (lf 53332287348809) (lf 53332287348809)) (node (lf 811059) (lf 1103500665894404116) (lf 811059) (lf 811059))) (node (node (lf 1252047977422446598) (lf 136348502523976) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 125908377182403) (lf 9372062967922403770396) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510223393) (lf 1026932871938015304) (lf 6510223393) (lf 6510223393)) (node (lf 3219847) (lf 1130517867491098672) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 11543314476) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576194228418) (lf 8855473075661373751336) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407143297191) (lf 8634040113371674230868) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 891787497707962376) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 7969786154746709934100) (lf 40134926016521)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1008905279020531764) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324327) (lf 9150666049822886068324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 1053928081825431559) (lf 1044949469739221028) (lf 5436219409)) (node (lf 8120705077) (lf 8633913981795782049820) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007638) (lf 8855491099955487916090) (lf 136354476007638) (lf 136354476007638)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 85772310036618) (lf 1035951068926492768) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217821732469624815622) (lf 8264952085320225423400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 126450683035720) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 1130534361642156102) (lf 3326217) (lf 3326217))) (node (node (lf 11342766243) (lf 116560312827956) (lf 11342766243) (lf 11342766243)) (node (lf 112713566560397) (lf 8486340038001930223660) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755017) (lf 9150611997831264501844) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 8191291192222633558024) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3293521) (lf 8781316788803793485836) (lf 548899)) (node (lf 57727112224777) (lf 139650460008506) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 7896161321232462676012) (lf 7449862223) (lf 7449862223)) (node (lf 132506789404841) (lf 8855446079352376918102) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1663115) (lf 3539327) (lf 882787994900398102) (lf 1663115)) (node (lf 91882494649641645491191824) (lf 126459138850916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65427317907479) (lf 9150539922645040398388) (lf 65427317907479) (lf 65427317907479)) (node (lf 1080995317913796814) (lf 1130514566271811592) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161191059) (lf 1144006673658003496) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 1581121) (lf 9150503880653881835548) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 8634031095177303195712) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577781975) (lf 138000118136868) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 1053934678895558696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008067021611234) (lf 1117024657037197384) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244315) (lf 6272523563778688778248) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1044912086343516172) (lf 1597603)) (node (lf 25841543503907) (lf 737352) (lf 25841543503907) (lf 25841543503907)) (node (lf 62127843418185) (lf 1144008871808548908) (lf 62127843418185) (lf 62127843418185)) (node (lf 1630363545428901930) (lf 1117018059967332442) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 747685501624156192) (lf 7527046286980976582794)) (node (lf 1080969475564863632) (lf 6641584557038233780252) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653068439) (lf 9150593965840568942644) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507191877809) (lf 1130514566540247052) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136348821) (lf 98965375369268) (lf 8781650096957661364312) (lf 117110136348821)) (node (lf 14161633475) (lf 8855446047466539712540) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 1144019866924826688) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884563640414) (lf 1130525563401519142) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 105563922071696) (lf 117659019165736) (lf 105563922071696) (lf 105563922071696)) (node (lf 50032947060803) (lf 1035920280117788712) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777123) (lf 1117004865827717196) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260711) (lf 8191029983444245594120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 7674539170375017906196) (lf 13221601413)) (node (lf 1053944578863022218) (lf 136353133035596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080978823360118928) (lf 864790089333997620) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175177933) (lf 9371981940512506298464) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695879) (lf 16107266160) (lf 891820483057057828) (lf 1695879)) (node (lf 3557072917) (lf 8264916049926136627228) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 8265096210403906191418) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056437) (lf 1130491477466808342) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 7822194198753371848744) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025113761) (lf 116554273030216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 1130534360165761072) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 11543461932) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053954476615417994) (lf 9371999924124690235432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8781695141208057757862) (lf 1008922871206723668) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 6494001586253917896712) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 7969876226739257507860) (lf 9740205152082650513412)) (node (lf 129753983303820) (lf 131955757547606) (lf 129753983303820) (lf 129753983303820)) (node (lf 5973385285) (lf 1144013269854912564) (lf 5973385285) (lf 5973385285)) (node (lf 110621361578709332567834702) (lf 9150666050922397696102) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14026940557) (lf 1144000076588236828) (lf 1071984262045827108) (lf 14026940557)) (node (lf 171531867521076) (lf 8412580074508629049372) (lf 171531867521076) (lf 171531867521076)) (node (lf 6107521051) (lf 954868679756546112) (lf 6107521051) (lf 6107521051)) (node (lf 2007253) (lf 1130514567479771162) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 1053968765970890854) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 9371756729744811786280) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772475619) (lf 139646433181768) (lf 15772475619) (lf 15772475619)) (node (lf 3162383) (lf 1130531063375659082) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 125356405981236) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 7822284272944942678060) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227497) (lf 9371981933915436531796) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 8781650052977196253192) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 6272586616372495335436) (lf 1204357)) (node (lf 7046766601) (lf 117660629778496) (lf 7046766601) (lf 7046766601)) (node (lf 16040730831) (lf 8855392013067104190508) (lf 16040730831) (lf 16040730831)) (node (lf 136904835899561) (lf 9371981935014948159574) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000833945388945089052676) (lf 11275395112) (lf 8781650060673777647638) (lf 81000833945388945089052676)) (node (lf 97318390276241) (lf 139653278580836) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441748167) (lf 8855401024664405458996) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 1130531058946473992) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 837764098019508268) (lf 8560226107782356140102) (lf 12013756563)) (node (lf 12953452704) (lf 9150539909450900865052) (lf 12953452704) (lf 12953452704)) (node (lf 53332690001951) (lf 963875879414054976) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121032793) (lf 138002265882660) (lf 8121032793) (lf 8121032793))) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 7822338313941447966760) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 8412670172889455689804) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 5903624711100845686792) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 8781587004781436207116) (lf 1409359877)) (node (lf 58827831894059) (lf 15704342600) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901283135817486237712) (lf 8634112148975479734316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411765419) (lf 1117019159478976602) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 1138778) (lf 8781587015776552484896) (lf 253963)) (node (lf 1482931) (lf 756690505345335324) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571222) (lf 9371999930721760002100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132506789224625) (lf 1130485979774369812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954862087519248530) (lf 1144013270727770164) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 55530236715075) (lf 8634112140179386712092) (lf 55530236715075) (lf 55530236715075)) (node (lf 139653010940110) (lf 8634112159970596012096) (lf 139653010940110) (lf 139653010940110)) (node (lf 140204310388959) (lf 1130512369530224682) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1144006672785293352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 8634085144969901506636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195179) (lf 6272586614173472079880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3309935) (lf 8781343814799604269076) (lf 188423)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 864790090541957172) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 9150666047623862812768) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 17046790270) (lf 1071964470836232228) (lf 2214731789)) (node (lf 1466535) (lf 9150359765465805717532) (lf 1466535) (lf 1466535)) (node (lf 123709622509781) (lf 1053944574500356154) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023651) (lf 1130512368188047382) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 123154631229530) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276495052932) (lf 8486276985408123666472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709957996704) (lf 1080980466318344264) (lf 123709957996704) (lf 123709957996704)) (node (lf 3449251) (lf 1103509465208782916) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 128654404042796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436448843) (lf 7822230229749414133804) (lf 5436448843) (lf 5436448843)) (node (lf 1908841) (lf 1080980466318393428) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 8191147077034557440008) (lf 3309881) (lf 3309881)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 8560181044298291658772) (lf 756683911430455428)) (node (lf 7449485359) (lf 15301640282) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 8265060178308352278580) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090855) (lf 9372063014101892137072) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879587985) (lf 810740301231980584) (lf 8560181056392919564330) (lf 11879587985)) (node (lf 172627285393434) (lf 1008892084880998428) (lf 172627285393434) (lf 172627285393434)) (node (lf 745557) (lf 1035933474257174592) (lf 745557) (lf 745557)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830093) (lf 1080992562758418538) (lf 2214830093) (lf 2214830093)) (node (lf 1035945575395639430) (lf 8486340035802906968104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772442787) (lf 1117015860944044104) (lf 15772442787) (lf 15772442787)) (node (lf 3293455) (lf 1130534362313244752) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241189) (lf 136351522422836) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 9150449846254446313516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642313) (lf 9150666041026793046100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 5903624713299868942348) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 7231790286609372577804) (lf 548869)) (node (lf 7046766631) (lf 116560715481146) (lf 7046766631) (lf 7046766631)) (node (lf 6376005711) (lf 7822338316140471222316) (lf 6376005711) (lf 6376005711)) (node (lf 108807456308923179341512744) (lf 1035945568885227606) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 106507) (lf 3416479) (lf 8560226080294565445652) (lf 106507)) (node (lf 35737416605737) (lf 17046683738) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 7896161325630509187124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203907735759) (lf 1130491476527284232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1543675923) (lf 1008898684836642856) (lf 7969930285327948841008) (lf 1543675923)) (node (lf 12550758555) (lf 7896125283639350624284) (lf 12550758555) (lf 12550758555)) (node (lf 794653) (lf 7896125303430559924288) (lf 794653) (lf 794653)) (node (lf 17114800375) (lf 1130512368859136032) (lf 17114800375) (lf 17114800375))) (node (node (lf 720662262378037388) (lf 1144050653854679160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 8855301938875533361192) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339044) (lf 1053968763756265544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162391) (lf 1130531064717836382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3359067) (lf 6272613637970259607564) (lf 1335431)) (node (lf 96768366002312) (lf 128655746220096) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714439) (lf 8634040091381441675308) (lf 16040714439) (lf 16040714439)) (node (lf 1117020816129425576) (lf 1026943867054456922) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293049477) (lf 12080734260) (lf 7969714100451206758426) (lf 95118293049477)) (node (lf 106114751733905) (lf 131957099724906) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441649815) (lf 1053941275965472820) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662138960) (lf 1130488178260787212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182836931262867980292) (lf 1116987274648551468) (lf 8781650087062056714310) (lf 10182836931262867980292)) (node (lf 13356277955) (lf 1035913683048022044) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 9150548936441364922432) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905574121688) (lf 1130496976098770982) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 87046201075363972919820304) (lf 94569274638376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 7896161319033439420456) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365607) (lf 9371900864724097204300) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178789) (lf 7453151213295266594824) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 8191029990041315360788) (lf 4630618117)) (node (lf 129204227498147) (lf 117661435084876) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 9150638997438796218412) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224435015574619766954) (lf 1117024657037197402) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 647199) (lf 15301927012) (lf 1044926379994693668) (lf 647199)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 1116994970222919738) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085497268139327664) (lf 1130500273425743892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1252017190627065862) (lf 9328869448) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97926681079912863791333380) (lf 9150638988642703196188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 954875276826345544) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 1130534359763107882) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 9371954888128416448552) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 9150666036628746534988) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522861) (lf 765686706262540296) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3457393) (lf 7969714097152671875092) (lf 1368199)) (node (lf 1351106279510409228) (lf 136353669906516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 918833285130944564) (lf 14295916739) (lf 14295916739)) (node (lf 69826572574823) (lf 9150621013826612281444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 85771235835932) (lf 972888576092618788) (lf 5435957257)) (node (lf 2023575) (lf 8412526031313100505116) (lf 2023575) (lf 2023575)) (node (lf 123159866687700) (lf 8855473085556978401338) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897410068490) (lf 136347495645191) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 810740296735686696) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 1117010363385823304) (lf 7181475939) (lf 7181475939)) (node (lf 3227913) (lf 1130522267014070342) (lf 3227913) (lf 3227913))) (node (node (lf 10847144904496058220550) (lf 105565196386356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 8633886968994110799916) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642343) (lf 8855446078252865290324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 7969885227341442498568) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 7969660049559096819724) (lf 548875)) (node (lf 57727649128485) (lf 128655343566906) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 8633995055385167888428) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 1144031961552732246) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 3441023) (lf 8560289130689348747284) (lf 1155211)) (node (lf 91880723694654925561987088) (lf 131956428636256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 8486457135990288580660) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452495) (lf 1130500272620437512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 1053934681110429736) (lf 8781623053369664536624) (lf 10134659219)) (node (lf 2089153) (lf 8486421093999130017820) (lf 2089153) (lf 2089153)) (node (lf 12839366270349736509468) (lf 9150503900445091135552) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 17114783975) (lf 1130531060557086752) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971467526284) (lf 105563585773596) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120453641) (lf 1008898681950765096) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497681093) (lf 1080992560946430024) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293463) (lf 5682227753418909384712) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3277151) (lf 7969714092754625363980) (lf 1597579)) (node (lf 1044931881915957384) (lf 13690830920) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843434569) (lf 1035922479141044268) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076604459) (lf 1117015860944044122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 1105992) (lf 8191246166121964421146) (lf 6346382602072256233604)) (node (lf 864788446778294416) (lf 139654083887216) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 118211661586583) (lf 8412724202890844700724) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 1130496974353940492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 918833289358835764) (lf 8781623070961850581072) (lf 117108525670547)) (node (lf 13624729795) (lf 1144000075715526684) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 1053947873035239488) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2056429) (lf 1130514568285077542) (lf 2056429) (lf 2056429))) (node (node (lf 123705863938193) (lf 11274879016) (lf 123705863938193) (lf 123705863938193)) (node (lf 99135754527527676485877768) (lf 8265105207707556298792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 65427854647335) (lf 1035940071327088716) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162407) (lf 8781316786604770230280) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 7231817312605183361044) (lf 10000343173)) (node (lf 1053936882281627786) (lf 126457528238156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353681) (lf 9372062976718496792620) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906726093) (lf 9371972933313251541088) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187975) (lf 15436177510) (lf 891809487940616228) (lf 1187975)) (node (lf 1482805) (lf 7527046286976412385308) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 8633995063081749282874) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 1130522263658627092) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 139647305891912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377247941) (lf 6641602578033813061672) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287299617) (lf 1080976068271767624) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 1130522265537675312) (lf 3227907) (lf 3227907))) (node (node (lf 1017911383730471075) (lf 112161729380396) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 927853687049044106) (lf 9371981909726180720680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805189808295) (lf 8855401042256591503444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 936823494652755976) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3473779) (lf 7305793440084505690132) (lf 9740061023700435124228)) (node (lf 96768634470540) (lf 125358687682646) (lf 96768634470540) (lf 96768634470540)) (node (lf 963886882651390098) (lf 1035926877187407924) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 61030076833871) (lf 8855491124144743727206) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 1071971067906097188) (lf 9731940489)) (node (lf 8120606761) (lf 9150422815860589019164) (lf 8120606761) (lf 8120606761)) (node (lf 136354476007636) (lf 9371999934020294885434) (lf 136354476007636) (lf 136354476007636)) (node (lf 9224480056518695862450) (lf 1130500273828397082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102265051635850) (lf 1053965467436007520) (lf 102265051635850) (lf 102265051635850)) (node (lf 98531217821735768226848774) (lf 8633886966795087544360) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772459235) (lf 128649974726728) (lf 15772459235) (lf 15772459235)) (node (lf 3178765) (lf 1130517869235929162) (lf 3178765) (lf 3178765))) (node (node (lf 15503532199) (lf 117659824472116) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323589) (lf 8633913990591875072044) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500754985) (lf 9371972926716181774420) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 8560226073697495678984) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 675616912335618060) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 12885491776) (lf 3288670217) (lf 3288670217)) (node (lf 14027448523) (lf 954857685043019820) (lf 14027448523) (lf 14027448523)) (node (lf 136904835915945) (lf 9150593984532266614870) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 9060286475) (lf 6494019608349008805910) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 128658162139236) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 9371900851529957670964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788374734) (lf 1130517864806744072) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403111059) (lf 810742494416699399) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 4362477601) (lf 9371864809538799108124) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034719) (lf 8855392024062220468288) (lf 53332690034719) (lf 53332690034719)) (node (lf 2023655) (lf 138000520839204) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 10469720092) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1080956277062434856) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099005867797004484) (lf 1144046255204073544) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277083) (lf 6493884492663606050824) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7305703363693911605260) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 15033172040) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192781) (lf 8412724198492798189612) (lf 62128917192781) (lf 62128917192781)) (node (lf 1630361895557480490) (lf 1144039658134208602) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 14228217940) (lf 882793492458536992) (lf 253969)) (node (lf 1080969475564830864) (lf 756690504137375772) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 135804116066455) (lf 8855473082258443518004) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 1130517865075179532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283269) (lf 1008905281906409524) (lf 8781695132953935151192) (lf 117110136283269)) (node (lf 15235375299) (lf 9150593952646429409308) (lf 15235375299) (lf 15235375299)) (node (lf 140202699579599) (lf 8412724209487914467392) (lf 140202699579599) (lf 140202699579599)) (node (lf 210015244697710) (lf 1130531060959739942) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 123156108116112) (lf 11275026472) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979623499) (lf 1053934678895706152) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643271) (lf 1144026463994593356) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309863) (lf 8559964864919107715080) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7969687075554907602964) (lf 13221666949)) (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 7527136372163099492404) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177901) (lf 8855491120846208843872) (lf 16175177901) (lf 16175177901))) (node (node (lf 113259362467974) (lf 16644104312) (lf 936856480001851428) (lf 113259362467974)) (node (lf 1387137825643986964) (lf 8412490002516081475612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 963872580879171642) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007267) (lf 137998775910422) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 116557561413716) (lf 32437673631771) (lf 32437673631771)) (node (lf 1026937276964839618) (lf 7895981175048344272936) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709622460577) (lf 1008922871206674504) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326211) (lf 1130512371275055172) (lf 3326211) (lf 3326211))) (node (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053955576127045770) (lf 9372026945722454507560) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076843046387410583718) (lf 1026937269984641108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522869) (lf 7674593206973476683784) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205152083120300038) (lf 3375481) (lf 7453376399873705295892) (lf 9740205152083120300038)) (node (lf 129754184654988) (lf 136353804124246) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704818709) (lf 7822338320538517733428) (lf 5704818709) (lf 5704818709)) (node (lf 110620845065368920025317422) (lf 9372063008604333998182) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 774711497837576199) (lf 8560081975002093977638) (lf 10805715081)) (node (lf 171531867521064) (lf 918820090991411228) (lf 171531867521064) (lf 171531867521064)) (node (lf 52232909840411) (lf 963875879145504832) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007221) (lf 1130517866014703642) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 1080990363735162982) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 837761894499958824) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007363) (lf 1035951066443415624) (lf 15504007363) (lf 15504007363)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 7896071249239915102252) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500738633) (lf 8855491114249139077204) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227975) (lf 8781695088973470040072) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 7231817308207136849932) (lf 1335429)) (node (lf 97318121824393) (lf 12885639232) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 9150539918246993887276) (lf 13893198023) (lf 13893198023)) (node (lf 136905372803241) (lf 9150639020528540401750) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 11275427880) (lf 6272613645666841002010) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 128658296356966) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748119) (lf 9371909858729212428340) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 1130534357481406472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 94567328858156) (lf 8781587036667273412678) (lf 14161240211)) (node (lf 1597507) (lf 8265105201110486532124) (lf 1597507) (lf 1597507)) (node (lf 69825498701855) (lf 8265105220901695832128) (lf 69825498701855) (lf 69825498701855)) (node (lf 1693419988264484952) (lf 138002668584996) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 53330676293661) (lf 128653330300956) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 918826689000734760) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616135) (lf 8486457149184428113996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244321) (lf 666607514057605128) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 5682272796012252938260) (lf 2483101701)) (node (lf 58827831861283) (lf 16107044936) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298487312) (lf 8855473077860397006892) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 129207851638955) (lf 1144040757645852762) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 15033171975) (lf 8560262115688654241824) (lf 385035)) (node (lf 12550840499) (lf 8264898035527627112476) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 9150666023434607001652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587536) (lf 1130488178797658132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 954862087049461892) (lf 102263910252602) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 8855473069064303984668) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621446862) (lf 8855473088855513284672) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 17114783983) (lf 1130514568553513002) (lf 17114783983) (lf 17114783983))) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8412724196293774934056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805324288199) (lf 8855446073854818779212) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244331) (lf 7969687068957837836296) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3342703) (lf 6272613642368306118676) (lf 319495)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8265006135112823734324) (lf 6107603027) (lf 6107603027)) (node (lf 8855504637150434525356) (lf 9372026976508780085344) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 936857579513495588) (lf 3288473613)) (node (lf 1466519) (lf 7527082315773431414812) (lf 1466519) (lf 1466519)) (node (lf 136903762043093) (lf 1116994970223067194) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023635) (lf 1130514567211335702) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 126453166162010) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839556) (lf 8633850937998068514856) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1013431976446263456) (lf 1144030862041055304) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3482023) (lf 1130531062973005892) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 7896017206044386557996) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 1117009263874228308) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368171745412) (lf 3473785) (lf 7674755343157132083220) (lf 92368171745412)) (node (lf 3154468903) (lf 15435874394) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 8633995059783214399540) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735787) (lf 1130480481410842632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027071633) (lf 837761898996252712) (lf 8781541985277836836906) (lf 14027071633)) (node (lf 172627285327898) (lf 1035913683047874588) (lf 172627285327898) (lf 172627285327898)) (node (lf 745549) (lf 1053947873035092032) (lf 745549) (lf 745549)) (node (lf 8121147479) (lf 137999446999072) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397525) (lf 1117021359509012586) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035945575865442438) (lf 9371783751342576058408) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8634112179769926238370) (lf 1144037459110920264) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326223) (lf 1130525566756962392) (lf 3326223) (lf 3326223))) (node (node (lf 3288670247) (lf 139650057355316) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027648652) (lf 954857684640268332) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528037642281) (lf 9372026969911710318676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408201) (lf 666609713080860684) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p42499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148490884f71dfa02440b880c1020a04447a38ed1029e1e1c3a48f250f4e0704024c2d50092077290ac1e324271d543db52118a2a1484288872d0e561ca437286db1eee02548ce84c3184a13cc77e816f02e200cc1eb84170626483e0d8855ca41b476c1dc873b0c62480e4468851910e2142900c7b701961d543be41278e5a4802060c72d0e56094205ec72d0e520304062920b1e2202f477e81971dca049c90683130f920b8c18d87491e723d543d781e32412480c0de8f4711f6092a093c0bd1dfa065c77282e31e7207e479240bda4163c4405e80b70e462764396809102de05c40bf8173030204147688ebb0086026c3b887730e9a1d443e58785241a3c940eb8126a41b482c78880c5016e1cb43948313062a0c6c1478f54a4171cb40c881931dfa3b94902c0912401480e396872903ea0c4c18a80c5017a02dc3958285051e0c743e487cb0e921d343d787f30ee24814069825124063d1c7c4841b08423df47bb92091e720b8c77281971dfa05bc0bf81811da23aec1ef8043013d482606280c1240f070c0f15205818e03140608729240a3bf40cb81991dca3e24171854122ba3ce424584a309663df40f18f851eda00541c58368a40b1ca40489205240614f47c452058e5a05bc0b881b1022e3c440c98ee4a4071cb40cd81991dca3bf4900c11702e147fe14791fd819647ee3e491f991061dd28f8c17302ea05dc7688ebb23df014c05751db8e56104420688679eda46747bb445988b21cda03fc06300fd1c8e3918b6310ce3a7c03191f896c71b6c36a861d0e41219e39186db0daa219c3904889890204fa433c7230e561ca42ee86190c1e219c5b08b5316ca2d748fd8b5e90cf0844792475f91221aa43aec75f10cd1c8e8ed87230e52313c3958c470bba300c8f88e9f23fa2d8c444860d188215ac38091ef108e1d744478736a3df17742d891ef0b6522265b18729189e312c10b8f550d520acc43080fd02021d847be888908721cec61d85110ab947f62ee861b0c22312c62091fb8ad61c0439b8889111e1d843ae8861108e1a9c1c785b0a3e3249c8f8807f044a3d548bb8f11063a0c5c5fe47238bba1c8c26291e923e547e68f8807ea3ef03e48fac31d062547ce39489e2a3e31cbc37186d500a216628f7c38f04023df435e8f54a3db03bc03d51e98df61cdc8f1d14b0e3d476e39786e30daa1652391c72f0dc61b542ca91db0e561c8c62385dd23b63e143948c03189e478c625861b0c1a3104380856b23d2223c3ae88470b620e4c1c583851d3e3df47b091eb80a2457a8f4c7290e6e313a8f1d1db18661ca462785dd0dca1b6c8f186a710c21d8442788890e761cdc28885210d9230a431884bd09ee05448f3d1e11df9478e4938c031f0a1cbc395842d07160e5c1d2843508723db47b08e9f182230ec8ce91d900a20fec30880ef00f9476e8ed91e31f0a47964e984d11399478e7c2872b0dca1b6c0a891e31eda12e48f28f77012a10841eb83291ec20e144e651e59f0a275439589dd139a0edc26b8385139e27441a78f60a3c7478477e872b233a12cc7bb8f8909ee27528f0c72d23bf02440b851dba3b6475a8eec4250a81476e7c287290dca1b6c1718ee50e3a3e2c8ed91dd097e3db429d848f1f123094611851518554776033872f0dc61b542e091dd064e16628eec6e50db60dec1be84250979476e7c2871d1f163b9437286db23b612fc7b6848f13a5476e033872f0dc61b542e0859923b30c9c8b2837b084a15628ebc6e70db60ba2391c6db0daa1c8a8eac72d0e520c4a8e9c72f0e561ca415486c10d8e107434d51d18dea137c39151cf838e072437751cda34a035a8e5c6f50e61472605183fea38f1bf42f6871ea38b1bec39c47d3910e1f4a8e0c6f72381470e3828367092d470615e82daa37f1c348dec6f10e4546ee22686c2a373047437751b788361af406b80ff063946d637886130e121c82413c88b104d46ce07e82aea36306c42b0481d911620728d7c2ad01ad46b63578730a35700c4019857ea353028c0d7818aa34f073412751a5835a028c0c551a38dc61b5c39851a18e6a1166353888911162182228c45101a21162882c01d00660d6281dd03b04be44128cfc4b309560482260c32f0981467604a841f065e0f5a7f3c6f705b13f967f28feb071a3f9a7f2cfe91fde0e447f2519b852646663d7919791061f22184c72d061146563948730a32703440db4fe987460e2c7f4519180d20dec38a8378a31f1fe48c6c85b0f19462e1bd85b70b7e1bba8c4c2bf05b1461e06980d5006d4616034841f06f1460e21083d6a303018c07f807aa2ff1afc8bec42901ad45ee201843ea2f303dc0db517781ee45d6031807aa2e71ca48ae91689057220c41547278de21c9a8b8c6f10e0e1c8a2aac55522df106c22b516d8fe645ae441880e8983025420f83ce8977130436f84baa2d33a5427b8e9aa2cf1bdc2cd5159812a0ca48ac51658832458e034832706f5458620c8456a2bf018c07d807ca2bb155420d853ca2b7018c07d807aa2b30f9c20b83cea2af10641bc5155838a092a8a9c87922a3221c41c514f8cba1cc28a6c6ed0dbe07bc174514b90ee45264458888a28f047c0b6514588ce11a401b514385161ab28a0c4cd086644e289fd13f099e134467d513f99ee136468f513d8516098a89dc4350872370289cc3670755) (ReplayFast.packedGroup 6 0x4848c3831f078a051c78e87890c5e1d3440383bea3e7017401c804d122e3a225e4c8830f0d2e6e5e4804d17353e161058eee9ec3017401f80e31e4b01bc06591f90ec53c66249814e9dcb032c75dc77917ab1d443c5814696df007c5e48b6e8f2f216c3cb4bc983ea019c5bb807917372dfc78b82171d112dfe10582111d1d2dbe0f6801f0e5e023c0a0827100ce02f439687290dce1b540f882d9049a2dbc3a98f1516ee02bc189831d030a3b1416a89a896ef1cb439480f123e92dbe1268035003e023c397872b0e521b8c36a8bcb17aa2dbc3338bd10d8603d4059844507e201f41bd8b950b3227640ec8bc893b33c6474483891e351d4e396872904762dfc3368b7c849b1cac3948b5f16ca19b45ae41418e5a1cac12640bd8e5e1cb439580bd1d76023c79c814104e209360e282548283490479c92211e22482c79282e31dca017412681470f0e1d243b18141043e3a7c01f80e300dd050605e82571d763c941348f4703823ce492082e31dca01749108f11241609340a387870e921e9c4ec87890e9a1d2c045808f02823df43a98b77007e457c74f4b778e56077c00b8581063e0f547bb832306b63d824ecc03900a6077416a8ed08ea7070404583f107d23d847bb804b0646005a0a0c72d0e52050418a831282833ce49108f1124160b8c772805d049a051c3c387490f3603ac5cd8efd1d76276403380bd04d23d1c9208b771ec201543c687530ff21b9c36a82d90e5206a40d085430a9e152c0b981751f0a3e2476884810a7a14ec2128421028210042458f6d1eee00c419281f30b3a0dc25cdc72d0e5247c41898173062a06825bbc6d51e4a1cbc371833b0b3247cc0258f1101d63b9402e808b24161cb439587291d3e01bc1cd8763172a2ddc5c68b9b17221d2411e85670eea483406552419e72019c7928ebb13b207d410891f31d3d3ce67928f3903f23c9479c81bf00be02f412b872d0e52490405b80c524163c449108f550626491618a922ea4833c9479c81bf00be3aec04789d9017a49047aa82691e8e022c13f924503c61ecc43a891b0ef2035c20080caa49b032c925c77924931d443d99206a48b02f475d92411eaa488478880e301d63a7c7be804d2489491e14d807ca48b1cb439483130536457a920cf251e7206fc75d808f017a1cbc396872b050a09c412a801f0062478477e8089248248f407480ed01ca3c447be91811d3d490e25c8152a4831cb43958ebb011e095401389d9247f100406b523d84f648ee02f9215a42a032a91cc7b303c50bd617a87aea46f065c0a35235830247c2919c03d00dd48c618b828ea45f0a3c8cc81e2a45b220c3d7522b80c601e275dc0bd0e5e3aec914c09304e93aee05e872f1d7609d2913c8850f253aee396872b0e52095400f8031038a3ce418991e11e4a02f491292210dce1b5414d82d903f23aec7888efd031605dc55a82d502723b42912c72f04ed276605e872f0e5a1ca418982a104ee02f4396872906260a84078831c817b48447a389d924423d5405e82591e49488e44187f2a4431cb4394921986360c4a8c1c7490f36068a4eccf110e5a1ca48c189d923e9485690a877ca3ef1cb439491f6a30748447a3921905c63ce413f81c300be3c44905872d0e52460c06c8313062a0c740d080f90f363a7c3a482050f5e078a8c1d2111e8e02f4470921905c63ce413f805f1e22482c48d808b2306487a470c72d0e56023c048818b11de08ec470521f8e5a1ca418980d7062a10040d0921d8196486e8fc879aa3073c4448d80dd01c6460a90ccf112416246c39687290dce1b6c772805d05d20c4c18a831d049a051c3c387490f3627640d080d901ba038c75d8e9f043e47ce026807c93b305cc8f88efd13b205dc0798ebaa3e31cb45ecc09102dd27668f88177011e3aea48dc6e70db6019403382e892331e3442d87b4922f03943c1c14700de1c8e3c382f591061d8a060c79d110a1e0a05ed1f323aa0c5406081f5017a1c8c4ec92111e8e022c396872b181e3c940eb82110426082c48c8bd917ce246c48b8e9f1f163d5411e80f90636035c1598f1108021af47be80eb01961dd43a4879b0fb206a417a854f23d147ce060872313b21b9c36a82d90e522fac0eb8f24818327549088f47018247ca90bc88b10d54846396872b23cf024c12840c1a3aa03049088f8901160c5403289a705c63ce402f81c304fe078c3d787b30e921d443e48779242e3d548f3828ea42f02f4153831b1e22485c06b84010836032c0758f7ca42f3c4404780911d76062c77e817711bd484604591d50182019405e91db05c63ce402f81c304fe078c3d987510ef2032c06c91e706363c4406e80eb1d763df4047812701ae3bf420b84f71eed479e06c80651eaa037c07291839d763a7c5f7c04d00f50eee1f483d281831cb439480c106250936082810b23cd030618a80c11f123b944d380bd0e462764396872b0dce1b6c174806703da09347a392111dfa042c8e68bef063e0eec7bb8adb812a460a1ddc72b0776248c56d4bef8216022c5f751cd80ba051a5f7c31500ba1e1c3c487490e9a1f643a582f317de3c940e88016981f1b9c7f34bef85e6076c7924adb9dfa1cb439583bb064a0ed45f78f6d181e057421291cd15b5484602e872d012205c408281111da2051c792878705aa1d243ec82f281833b9402e80bd0e5a)) (q (ReplayFast.packedGroup 6 0xa0c0fa805f03c61ecc3a887790f621d344038eb1010e313437386db05b2032c06e8f0512420ba2626c72b081e104c613cf4b233a3d22490c1271dde019491292111e763ac4043872922ba03fc7a884150196036c747892101ae006c8c04921882a105c20c8f4b1e9218bc19284f707850b6639491d7024e3bbc0cc81911ea2457478240799e5248949088f3b03860a0c0fa805f03c61ecc3a887791d62021c07084090196475c0938eef033206447a880791e09049e048812680f3021c20487b70eaa1fec3d8874d100e01e421084251e963d2431783df064a0efa03cc40900be1ca429e85410aa6122c2598f4f1e920e2c2d6836e801302f4397872d0e561ca416c922500f23e14004831305c607bc18e89211d623b6c92b819b23e23d440d8915d0a7a3d342108f4b07f618bc1ef8a5092430c7418a80b70502022c0fa80670e52309c12d8921051e1f243e587490e9a1eec3b88c4d22ba03fc76580d723e205fc20b81730136001402182410c5e3b22626c72f0d8630fc35186a11dc23dec0cb82231dee3c7c8f8817324ed30fe3958729187e31346224c27863a1cbc39587291d4a066c75c915d0d863adc3518aa1155e19b45534009817a3e1403c81f505b2489490880670e5a1ca49358313062a0b8c0f7920d00124a04752805d0502022c39587290dca1b6c49091b71d6e457407f8eb901ae105c20c8eb51d66130c3178493184d002618a872904b600242008409082a248406b80ff036614f47bc49218e561ca449489230cda2482906c281011607d439787291d623b6c02e920d22ba1b0c7a680e10812032c94287771d1e1d3411187bd1e2e3d4c12e81c10d3e090461f8c4d8cda3132906cedb0502022c0fa8f51082a4a1474792511e2e47848f8817f020a4834763528580ba00ec06d8f24a4a307d49289283809e45da004c08b04b6037c00451f5a33a3da27c2c07905b2489490880bd1e763abc941926b01be021c0fa872d0e523e14189831505c647d4004528385b248949088eaf1e7602f4397872d0e520c4c171926b1db249540cd91f11e8606c48ae853d0d863d0421086a307f63cfc1ef8a5280f30b64912921100ce02f4396872900f23cec757827d010e037c935831305c63b643c98f851dca495493c91f584be3c52772c05d1dc93e163948409082a3d048ae8f428f27041408591e11dd901e6396872923ea1e4c05e82d9244a4844033872d0e520c4c17180791d4a3e14940c2591d5549fe02e80e5042e49f606587750ef21d243a887630f1649ee03792538006051a7c2c05d062a0a040458f85236e3adc07f92530e5623ec5af80d70c5e105c75a525384163aaa8dbc0ed0812494a14ac29501953e16397872903363ae48ae86c31d6e1a8c4ef4079862a0a0404580670e5e1cac394825b01be01e492c88fb16be2d645b28f850cca14945b08ee30d8246dc361525984163b5a7c2c72b0e522d7c5b288f70ce247fa03cc0df04b60c54140808b00ce01747c28155032e49ec10b807901fe03dc92c84091d2d01e606f825b0502022c395927d01ae006c04a89230c5e01e474a527d8216065c02e84011dc93e1606f806724f249ec7c28ee8a4f70c54397872b0e5223ec5af8b650cca19c45b080090d821b0c8db8ecaa4f30c548f091f1003a05cc0d6807924ee3a2410b89a6a4ef037c0228b7f01360a3c93ac77124c322143e54793817a0b6491280670e5a1ca4758926b06260b8c930879324e7097478b52619db60174140808b0e5e1ca48ae86c31e9a038420492611dde495c937c10b1dc949868f091f1003a06b403c8e8f1e2e084493047939db60a040458f51082a1e4c77791e123e200740d680791d1e3c5c10889a68f27066c02e810b24de1e2c3c9875102f21de476380cb01b2036c7479271809e01e2937c19b23991e4e3c4878b0e9a1d443c9877902ca032c27b80d901c23d2c7a6926d812a105c06b526b8e5a1ca48fa5269a4be032a933c8750f154996074831723fd498e18b8f06a4c31cac39489bf138219944e2525f8f16497643a8778a4b7085c10c8e9ca4b309f448b8e9724a7032c35182958efa0a54927c7550f9d47e610b8e84a3e7085c7414ecb97ce3be40cd8ed297cf065c0cc8ee296df001c1b5400984fa1cac14791ff0f92002402e80610e923b6476e87bb233a09043178ede969f02240458eec922f03b40728e9685b3023c0a08067017a1cbc39687290dce1b541388b6f06260c5417182d916ee0c7406b92351736490448b91f3169e0b5437386e502423b1c75e8ebf04fa065c7654b4f8e561ca45a78beb17ce07bc3368be49d970224200805d021647fc07680e5241a023c37286e31d023b2c0268417083202cc8c383f1067147ce774925323f1245e3978271063a490418a808f24b2494448b86c3088a02cc9278ed71dd2042c8f9524f84b23bb476c924f1d894966929925504b2495e77781971db5495677681971db1494e76b81971dd1245e3978271063a490437386d505b20c5492889171dd247e604491f8a4a33bbc78b8edb1d8e493e085920ca483023c0c291eea41b017416a82f3028e482e5e487d8922f023c12c8eed1db20174085920b015e00e402689171d19482e3958729030a3b1416a89f913f619944ff51f988021cbc138808f0dce1b9478b8ed71dd23c5402e810b23e602cc05783d9030a) (q (ReplayFast.packedGroup 6 0x1ef43a687b103c50eb639586e50daa09642c3883710721d843ad886b0ffe1b441d683af08e60cec262926b8906376a5f7c05f24991d460938b4f02ae02f403c827d03ea00243958f271dda017c2d68f3d233a08fc5f78f3f1e86103c0cc80cb0ef21d443d9828d851a078a69ec6670cc63912146c1bf1e29055e09380bd00f209f40fa80090e56055c8ce823f051a34f47938f431dda3cfc20a925d811a2fbc02f823f253947b60cc8e6f9cde032a5f7c06501b2039406f8e8d17de3aba739d2a9168539be3bc87510f6607a269ec72d0e5630be0498251044e4894032804d23d90a360ab823f024e02f403c827d03ea002414682d90c5e310c7758c2f1e69310e045805f038646dc12087b1187f22143de4c2f817a00240fa807902ae0a3416c862f04661cbc39584f70cd309c461842d9811608fc395919d024e019477a8f2f1ee606640e18415247a036407280df1d2a2fbc75a428d811608fc395919d024e09f40fa825905b20a343348ef51e5e3dcc0cc805f236e10549004973a4ba1eca334c72b0c5e3c844b9805f0cd225824b9c1f5081e3c840458c4312e52cfe0d8831c92e71de406581991dd10b6611f812704fa07d416c840f0c5e19dc42c87510f6625cc79a897b80be46da4b9c1f50e5e1cac4bd86c10c2a25cc59f8e3892f71cac4bd8e41167f46dc334c4f71dd50b6612c872b233a3c7211fc42505b1055e09380bd00f209f40fa80090e5e1b8c36d85db02ae2cfc11f82590cd230bc36183bb187e18bc78e4c3fa5464a343958e390cee21643a887b3236e3bac27a8f2e8cd30964045928d04fa07d439587290d4633ac145828d047634f47398e39187e19a473780cb02be149477c9243a2ba0c72737d28d0ef2310e3a887b3236e3c4a61fc08b251a3cc47b28ef7236e104c93b87b2985f1cb4395926b1cdd08fe3978157046609c411f4bed8cca38fa56ccf2f1d2a46dc072919a847f2cfc0ab808b00121b6c37185db024e01e40fa80bd0e5e1cb43958729185e2fb461e8c43187e08fc31786710d8603d41dd8f2f1dea057c0ae923d15b203a407292a922e63c2259fc1570116002494686db0dc6176c09380bd00f209f40fa9225167e490c947825b01be4a9a947c08b1d5a3a9c75491b701d2064490052438e561ca42008409082a104c9518eb31eca3da404a83d304b614f42248c3e967f01e405e872924862cfc204841508263d948ae8f68a487049c03287290dca1b6c06c80ed01ca037c75b8e7f22ba4aa403d9179003a155c9214b3fa44a055c0458009251a1b6c37185db024e02f403c827d03ea1cb43948b3f01a20c4c95381b304b614f494d4b3fa44a055c00486db0dc6176c093807903ea02f439792ab0d864a3c61f825b1d663a9c75b86a3071e2cfc9548e7e987f1cac3948c3d1886199461f52ab81164a34093827d0e52457494d825b254d4a6e0458ead1d4e3ae494d91b6a54f09f4396872b0e5230bc5f68c3d18861994945529f832205dc065809d0eea220c3b74157a53e0194396872b02ae024c1288255244a007c8f6415780124a3436d86e30bb6049c05e807904fa07d43978b4f1e4e3bb479e8413254e03ec954815704e23c540df81e50f5e1d243e48b431d5e037c12f82929687023c02680ae82af09f40fa872f0e561ca41388f15037e07943d987510ef233ac0ab8b3d0cca2d0a0abc15702ba032c1468c2e99d71cb4395872919d619946724b3f8e5a38ec673815d167d4aa6032807b009a013c0c652a7817a3cf42098127169e002494686db0dc6176c03c827d03ea1cbc39686c31e8203b43518e3b2516339a952c03b16de01cc0f28763002a1d243f9836a8777105c1dd52a3881e104c7b152778ea2057c94c4755a54646dc3db8b6f0eaa3a543fd9276a5471cb43958eeb1e5e18bc1928ce51c720dac0af92a18ffa1d6606587590efd2dbe3d787b70e921d543b187fb16dd4a7e0048226a53b07a47a1929b8f6606643a892998ef2032a94bc91704fa1cb45a78eed1e7a3d0474684130d4638ec673815f252b032c3ba87790e921d443b187f716df2dbc039529390ea1fda945c1270e5a1ca41898315052e1f243a487750f5e032c0f4928aa5231edc41887faa51f022c94686db0dc6176c13e872f0d864a2494791b70f5e1ecc3a487510f921de494886a31eca3bdc7bc84130332032a948c72d0e5639bc673823b05254a3e045827d0e5a1cac7988eeb1e6a102435181991cde339c065823b0efa493c149528d80be01847965289811609f4396872b251210243518e6f1c76339c11d82930f921d243ba87af019646dc945c15f1dd54a263948f311eca46dc20987b70eaa1fec1b5836f064a122c7b7928788421502942c1bd04a946de0e181e480f3002403c91b701b249440328bef044d49de192836a8777023c39583baa4d708ec67352518012475a906c32509260dc216cc72905b146de0048f29017a01e49068f3b0386023c8db8c4d0506017c0fa872d0e561b9c37186db12362ddc17481e301ae049c3d98eef0ea21de406581991ea2109421085db1e923d2c2d6862f19ca057c71c520d811e1cb43958255003e009c5bb807b044d46de396872b0112022c7778f3b23c23e1601882549e9f017c396872b03c6481c0de82551e75248691a8f0485b312cc2a04079801202f403c8f4d1e5248949088f3b0386) (ReplayFast.packedGroup 6 0x23dc12686650ce2176c5b0919d0d86148c3b08b551e3f049c174476182be16ac07280e90ec12d56776862f1de9148e48d86d50dca148c03e801d009e013402891e1090e06345aa850b156530ae142822f001230aa291c0f723ed08be1178523185707fc1058f12973745a47424b57886e0edc7b7480b83fe3cd2291d2110db61b9c394872d045e0ba40938b4f051a0a14189831d062a037c48d872b16ca2d445ac88fb11ee202c34d869701ae167434e80d9035a06cc9458ab30a7a148c0ae8ef890171004211841d0852202c8ff80ed1ef23dbc27b8ef69017057c2928ef8845f1cb4394831301be246c90886db0e561b94171822f0d261a6c0f9869d0802109c20e84290062130c8f08b4f1d96202c5b28b5916ae2d742908f6906ce2d4a405c7290e5a0b8c1428313062a49645cd805d04163c547558f1f04f2038414a422f850a0c7436d87290dca17342de92790986202c92c822f22be30ac24982191ed5457e1429279045e496c37286db09861b54390866122be10749418c330a4230a2941c22f04323dac7bd91e9092613142a385591849457e07b87290e5e1cac34b80d70d8e006c8af52798e521cbc395915d08521b1c34b480b91f22d643968b510e522d94142831d0db61b942618b570a423d0c13c880b1df248d493c8eb89017057455981b109f62d6a3e7c10b0eb508be10c8f8681bf4844148828500f2246c37386db0e521cac39682e906260c5418e80df084e1a6c2dd822881bf049c5a7828d03ea4a3411780d90176037c07687cf102a034c211841d0852245c7988eb71dee3de47b78f65240e0134059832509ee1edc1ec883110160ef240ac6e30db61ca4395869b0d2e18542eb47cf9d5e3d0404787ab883a035a146c27904f63c9a117d28d024e07d414787cd10ea1eac3d9822f051a481c07b81f51e26070403d928300723b0c16a81dc851b4a340fa828d1e4d08be0fa828f0f9a21d43d98767251a2d3c14287290e5608bc3e781e9240e078c2ce8e8d1e7a001434980730d620e3c7a047cf851e1f3c4188815251a1ca43958eeb1e5a3a2c94e869d0d2e100421491ff03323cd294ed29d1e6203fc358841d124a035a94ec729080a0e3c2d584410332150c79a91d3885214f2148c28500f207d4394872b23aa0c540f782e30d261a6c34e91d30d62109c2148223122e0a4414c87cd10ea1d3c3c5879304f24a723c9c05d1e863cf43c9819b1e314a7602e87290e561a6c21484270846022c9408ecb033647847b48e9b1e423dcc08281c1007e0c9400b4291922e3b6413c82911dc23b743e68ed71d060e3c0308875007e1d9c039529b809e01fa3dec411081a1ef25a1c0ef16854a3e08891e09d833b049478ea302ea3a9a947c17b02ee3afa760cec11dce05e475452818e521cac349869b0d3a100414a519b84f6017c394872b038648f4200869b0d2e167434e919b236d49de78481931dbd0bee17d8ed303223b5293acf030322064c77681271db149ae0a3810b020e3afa930c8830f752fc65f892811d5d497e3958f3f233a3cf2928c05f04fa493290bc0930e5a1cac12a81bd247945ce0e185ad03d5337602f920703d216b479e4c2f90ea1eca5f8c25f04b63c525f7c79f12c321d43b3482d8e56103c20987bd9e5e4674796475b80ba032c92f814e8ea31f2414b474d81da032a337c88b0fbd19a607f85570375169e19483fe87d31cac04a919d07a63acc1f48f64875f070c02f83ae85f7064c0cb8ee685b31ef4930829280f34944004872d0e5630bc03c41579e5e16b47b1407982ae049c05e807904fa07d4004872f0e562d3c3a882fb0b4a0b647978095233a4a3479684130cd2169c331866d0cde1b0c1dd841722b23ab41e98f2b04b6011c1ec829324ea027a3a4c8850ee119be39687291c9233c411d815f0b5747f414945a7801201e433480bd0b56169a334c0ed01be3cc41dd8eac8b4f02f4004807904fa07d433482930f921d242d3466984b23c4a2d5c72b0e521a8c3338f3107764894756825b18910b6605e8009024e055c17d85a50ea22d3c03c81f505b202f42d681c300be01e413e81f51ec616ac1d780bd0b5a01e40fa872d0e5219bc331866d0e9a0eec9128eb3186a2fc406f86688e9b01e40fa872f0e5a1ca43618f651c9233c4076866982be48f22d5c0bd0b5a01e412c8f1a8b4b1cac7758ef50b5a467477942fb8ea2049c5a78079001202f431782fb1dd6169412c8ee88b4b070c02f85aa85f702f43a8815700f2002417d8127169e18bc3a68f35047e3cb42d2859f0c5e13d4397872b17de0964334474d881e1674032827d0e5e1cac39486e50daa066427b8e450cce390436086c30c3638cc6b7874d1e5a10648b2837f1e56129c1a1926a8e9b1cac6b78961064a0d9c1e188070e9a1ddc41680cb0a52036407480e50a863c0474592a922f1169e3dd824103823c4a17dc0bd0ea218bc0938b4f02ae01e42d385a105f61d6c12c84f517df1cbc39587291c8a199c72086c10c3e186c7218e330b0e471441cd149106d1ffe7b2823f1ef11d868b98e868eb7070c02f862f0b5709f40fa83ae88e7161c1d6c6d1242e20da17dc157017a16b42d085a70b561d440e1805f0c5e103c0938b4f00f209f40fa872f0e5a1cac394819909ee391466e866705f6390436086c30c3610b47198d6f17de03941d683af8482)))) (q (q (ReplayFast.packedGroup 6 0x16c96fc38f06d54b7690387af16de4b3e441859d0f924b3c34952db81ca036c75852b7a56e032a96cc80f08794b5e1009200a5a31cac96852d5923646ba969d2211e954b4604a83d700524af28f7c72b0e5a024c12a802723dd4af6395809525820f4a8f7c72f0e561cb40498251257a035a764c17301a2034c0ba81771d9247bc75a52cf8d3a0a5a966c02901ad4b2e12c822ea59309e493f4b77840a1ca4396831300b61cbc3958f7901ce4b1c5bb8f72a58f3de40448403258e3d0c13f924ca58f3de420183b101120554397872b0e5a024c12892171ea2457c910829b1d720fec0c583df15712dde04a842307a60f5c06b869706520ab45bb83fea58b107437186db0e521cac126869b05c6175a961c1c3040a4852960c44d01ad4afe0798b76a47b02240aa87290e5e1cac3968f3f1ede024c0a082510626039c12a8f2f037a081491e8f4b22be0a8c910829b03160fec562855d157e10dc55c52bd81ea09da95dc72d01261cac12a803508460f5a95cc41d0dc61b6c394872b0126050434b869b0d62175a95bc77912c201ca95ac7290e561a5c91c8f490d6a3d92959ceb907763de2958cf431d5e3d0427b83bb1e7d0fa67b68f071eee10240bb83e8a55f1dfc0654f47a4be103c7a352ad96c23b8a433c72b10cd3b1678181751d89496602d81489e47016c0fa822124b23c8a951c05b003e00e495152ab89263b7a954c0df16ab2d5477e52a78c5e0f0a951c07303ea07ca75fc54b1d7d48e6394872b24714a5602d9294a53b124c3ad4bd582162f527bbd2a31eda102c7bb528b8eea032a8fdd1fb01954a16065877511061f2418b8296a5072d3c77681c3240147ee8fd8296a4f73d4c2dd8f48a3eb47d47b95201a4020792939c1e923320a5a436c88710da1b42935c05b03f6496601f806ea483122c2a1853aa47f038c100827b0f0533662a5849319b148e62e6869a8f7b1cac3de521b8a9611023c1c05b23f220c43db81e3002200143c151f980b61dac3c7927aa3b710548ed4f0f9e1e1acc78851f78196486c0d451978d661a4a8b5c0650946054a8b4c7e50ff9457e047872b0e5a09a41284ed78eee032a75fc0cb088245ac3ba4ebda3e20bea734c0930281398e5f781a09893016c7808ead01c6068401d8c490f411f6637186db0e521cac3ec4c4580b6036c6224c4980e2216c3b44c45813601c461ec9610ee52d86085814682df4784088818e81bf2d8406f816f2442085c78b4c2b806247825b0c21101bd1f8644387e093b3016c07181930342051c36ad2670f3d05be8ea8a0f01221cb418e928f02de063c07986e70db6283c093891b05d2037c0fa91e1006207cc019801d01221cb40b786d5251e0b6c035872b13f20bbc55487210c1e184c2e08a3d152e0acc0eb80ad06b62762507c0df16c23bbc8fc8a0f1d7e037c0fa929a96c3283c75f80df03ea2d84031804f01f201f25b0cb611d092d96245853b1df12d8606f82111dd12d7e9108eee8eb31d6440b4a0f8246283c5af82d51dd12d7e39589f8941f1b5437382da91271ad434b487b90fa21ea3f1c77d01951f7e910922481bf1cac06f89be8fbb3b4c9478ebc8f77208c41a889285fb0aec17e43af8c2a1b1a148c7bb232e0a3a0d2c05f0e561cb490381e3250a3bb206fc7290e5a0c4c3ee81a50fbe3bbc1488eeb04f6017c06f9225011e01e4395872d062a246c5bb80d70846107477a8ef7011a03b41d7828f1dda1f3412a8875037a48e2148c0df244a023c0a082908fbf1ca4397872b0e5a02448f0831300620c7412a923504e627723eec1a50dce1b6c394872b0e5a1f743ef812706260ba414d82a903de311434988f918791f7e0d287dd0daa1b6c39591d505360aa49088c451dda1f7c11081ef0e423bec61e85e7188d1f7e394872b1dd609fc621859d0cce1a4c79c47dd8e521cac3968c4905360c4a3ecc5d30bae09862138696834b069413045238d3a1a4a130c72b0e5a283a0d2c2570daa1b9c36d87290e5a1f743ef888b0f82484448d81a5024e4a3c47b82e905b60c4c130852324e63cea130c0910e5a05bc0b981ef0e520c4c12b921111ee4a3c09386d50dc61cbc39592210442087c15482a7031e16543498097017a1f645af826103b2398c3338e6884c33b5c1308eff1d1201740c9808b046e038c90f47d98e521cac65e8e6b03b2099a0d2c7290e562aac12b92111dda08dc5a7891b0fba1f8c3f788951dd2096412e8eef1d4e488404780f31dce069476982fb00ba1f6441887b7240e3bac10f8e85247e3d823ecd2211dce3b4c02e82fb01e6023c37386db0f1e1e8c935814d00a602bc0b982f30346038c742821f05d10bce381851b0e7106969088eed0e521cb418982e3062a3bac02f92070f6e1ebc41888830f461f6404782f705e6471416a81951d7e151402981a502e602ba3eec2fd05fe0aec3ee8b5f1d0a2d44753825d1dd12d4602680ef22e91f76394872d16be0c4c02d831516a20c6c77380e305e61f74418876b00de00fc7744b5184ae3bbc12d8ea70daa1b9c395831d0ec22d425afc6d50dce1cac9478b5185b627e247cc6670179148e2918eb091ef1ca4396828506260c7491a8bf08ec303c49204523a46a0c72126c7290e5610743588696845f484414286e70dc61b6c394872f0e561cb406f822f017a002413e8c2b16ca2d445ac8b5f11f2) (q (ReplayFast.packedGroup 6 0x16c7968283040a056c065897319b905864058429017a109420d86e30db61ca4397872b02c21dc47a686c3001201e479885db0b5a08045e58bcd0cca2f3a3b8c80b0836058421480bd0802022402d92211e1606443b88e6905c63d047708773850249ba3b8c1611016106c9108f0b032210a405e84210802022402d8f31050616b4102815b2402070c7a04161901610a40b08009101610a420d872f02c21b0c05e877105020e3c2108425080202240aa805b0dc61b6c394872b0e5a176c3b9862f0eaa032c0af8ccf19de199c676477380b63d2c797815704024a223aac77910ea1fdc3ba8883101e0e3c02d8729064a4b7c1b485ad09163ca429d86a3248105864058429017a1dc41408421080202240aa805b0eaa058491082e305f649bc76f416182c2202c21480bd0ee20e3c44441618eaa202c21087290e5a05740b087730626488417183151e12276476f4773880202244058429017a1dc4140805b02be032c3bc88750fee1dd4441880f071e1ca419292df06d2122c29d85430882199c97b4755901610a405e877105020e3c2108425080202240aa805b00d61b8c36d85db0ee6339c7978157040a1d52673c80b085202f4444c72b0e5a18bc6624773901610a405e877105021004044805b02be057406587750ef2220c43a879b0f6645cc9784771901610a43b88009101610a420d872f0ee21b0c1c780bd0842109420080d302aa1b8c36d872b0e5a176c3b9825104ae22240af8ccf19a316b46788f28999f1cb46758ce691131e34044805b11123d2c79782010d4616aa3c6c27d05063ca23b9c05b00d63cec79382010b5a4a5a3b8c80b0842100406880d300b61ca439687711cd23cfc192831324420b8c18a8f0324ea3b6408589d9028e05cc0bb8ec50f0e1e3475780531106216c058880f0ff20f647614771901610a405e8421084a106c20080d30112016c37186db0bb61dc46688ccf0ee6457c793922105064acc93a92a08ee71dcc91081911d51333e397809707be0fec6674cd18e521cac3968f3f02ae094467583130546339a667c7290e561cb4666cccf19a219b46664771901610a405e840101a20354069808900b6057c0ae93070ee21dcc8af8f2724420a0c90f8f028ee7202c21480bd0842100475787731d594c1e4058429017a10842008f3f1e5e1dce141815a8ee300ec19283df013a1dcc3b88875110a1fdc4088ec2a60b106c2128f64a607019c06b4f118e523adc8ae8ea899cb0d8437186db0e521cac3968f2b0bb64c0c8ae8f091e223c043178ce4a6073dbc7be862f25dd3c163948f0522ba3d32980c72925fa4574781915f1d514bf675b915f1e813cae37186db0e521cac79552ef86c21b8c36d872b0e5a4bf479852e98e521cbc395842d0812219c799cf330d2d4b8e04a872b07ae0ca401483d30e5e4bb497780d6a5af01dc5f781a8a5731ffc7704f7187260e3c7b885511edd49062a184409e671a6c2de86c69e571a5c34d86b30bad3c6e20d84291ef93b0e02d8729071e0da4920843a813f30f404f48898112016c06583251e361d2c79447a79e661544798474b81261ddc442874b0eea220c3d387630112016c395872d04a2095412b801f006206f4789803f041a005c0ee807302120b3c1c983891d863ccc4448f2a9e370c94049805b01961de443a87f70e521cac39685ad25be0dc42458541083609547a681bd25ad056e049808900b6032c405872b0e5a457c128825504ae009c0de815b1e3a3c6c7b14f1d8e5210942a0853d01ae128408080fd0ac13c6e3bb88850e961dd4441876f0112016c78d8eb3007e4ba20adc08900b6032c3bb88850e961dd4441876f1e3a00fc95c8f2f1d5a0c940ad52b980b616b40fd92009e3b1ddc442874b0eea220c3b7808900b63c7475583250076056e0ad809aa567016c39483250b5a0dc496f848b1e82106c2a052b1a5623d8c79e840325723d92958c3610816101479f92b91edd3d6e394872f0e561a5c34d85bb23de1b1a405c6e30db61cac3968f5b09e63e24971919d1ed24ac495992ff0322057c78692211ea2002403c880b1e6a176c2d68b7ca5ff3e2414084130112016c065877910ea1e2c97f8f3505c64ab297fc2810826022402d81c3258616b497f9200a567036c07392b299e31ca4397872b0e5a10b435186c319e219b467652b19eb613cc7c4872b25c646747b484131e864bec95892e2a5ff08047a852fd8bb633962d68ce4a587022402d92211e1a064496152fb8112016c394872b0e5a024c0a092111e6a09541898257050606f418a8f2103f6078c3db87af1062220c3be87c901960a3c0c88f5124423c32974d2e901360ed40adc15b002d4be65b08ee0a5ef1ca439592f58cc6364a979d2ed24423c2a978c7290e5a0c4c910831503423c02976c0950e564bb2977c0f307fd4bb620b8101259b4b341eb4b3d8e5619943338ceb02ba2cf2975c7b30506081466e52b1812a1cac39680d901ca036c07392b104aa009c06b84171e9a457c75b52e98076027a969c0e301ca4b4c78452e580b608149034f5b8e5613cc9718095233a108c1e983d71ed20f6418f83291eb60e249728f7925cf0254211872b07ae00a439492bda57a1a5a972c40501ce1ca439586970d361a742ce843d22da4b82971c4f309ea3dca8ccc201052e466490352df8806016c19292dea5c3) (ReplayFast.packedGroup 6 0xfa620087290a7a055c0aa8f771eca0eec8ac915d0aa2062c7ab83e91ece0e7c57d4cd188021ca43958f2b0d2e467435a8f79081a3dba667c1010f4d2f3e394872b0b3a168c34986b31ef52df6332880f0881202e44288068f4f024c06b43d3812a0f4a152c72b080e100c8fa415b80b6032c3ba88830ec601cc002920082b30a9406b41579016055c06c80e301ca036c0738f051e2248840478f0b083622220abc80b0e521cac396815b0f4e055c00483130d3616f493c831c82af1e9c0ac815710161ca40ad853d0a820554396922116fa0404981808f1152062c0ae889a96fb3d9425085608f4f05640ab880b0e5214445be8bcf199e45743d3866100f23cb47a4820124c60c744d64ccf81121cac7988f4d1eca4ae4100919d032e3dbc2079251242e3d025e7c15710161ca40ad854102aa1b9c36d92210eaa040448d82e901ae12cc0478f071d66062c0bb889a96fb05640ab880b0e52056c29e8541017a2df45e68f311e9a09ec1e64bcd8e521cb4921831296fb1ca43958f2b2442128434b86b50ac105660ab815b02b21ff4004815b10161ca42a0853d02ae05643fe80bd081239a4216848b011248841718cc515db15842508f3d1dba0a043e747fd885a1ca4397872b0e5a48e434b869b0b7a0c4c3638f6b05520e9c10e89ae82b310b40ab880b02b6056405e875500f21dc43d3c23f23ad1dc6216872f0d861b8c36d87290e563cb47a485db04021a8c3b847558e5214f42a086e70db648842b084a305d10566216815702b6202c394872f0e5605643aa86970d361b1c2ee85bb24f609ec79647559016056c0ac842d02ae0f3602d87290e5e1cac39683130d2e1a6c18a869d0d8e16742ee85bb24f63cb4100927282b310b4394853d0a823cac25092210ac1055e0ad815902ae0f34004466b81961dd43bc888310ea1d8c3fb8071000e0da21e6c36110161ca429e85410db61cbc39586e50d2e1a6c2de86c70aa24b1425f4157879a05641b0815b1016022402d86e30db61ca4396866b017a176c20981570f1a1fdc43a8779019606440af8f0500f21d548ae8f010b5a08045be47558db60d8437185db0e5e3cc436185ad199d19ae1e6815906c2202c394815b0a7a1cac3fe87a7081619ac1c48f71012a0f5c194869725a23d62335c15b02b20f3440587290a82122c1b087fd00b61b8c36d87290e561cb434b869b0d3a16742eb86b11e623d34335831304020db418a87548ffb1b8c36d87290e561a5c34d85d70d623cc413d8f4c8f4f0f340ac836110161ca40ad85410916016c37186db0e561cb418986970d360c5434e859d0bae1ac43358f311e9a0dc410087558ffa0a5c3f287d08cd70c7c1928bd71edd0f360ac880b0e52056c29e85430a82122c02d838f079a1dbc00443cd871e10140ac880b0e52056c29e85430a82122c044805b0cd602f43c687a702be032c3aa83cc8f4f1b6c1b086e30bb633445e6466b871e016c3b7415986c2202c394815b0a7a1504044805b0db61b940ac92e30cd648843d380bd1eee2f2c1408cc501962f3c5768f6e979f18bc5e74cc582aa0b8c17d4bcf864a019c245805b0eea1ddc3bc8883110a21d43b188070fee0efc1b4837107b20e541c4859d1e4607cc00f802d006a4c0c08085611eb213741ac4bcb9cd21ca429e85410db61b947a08aed8aa20b8c25f47a78e521cac39686970d6a1acc7bd8313072a22c496a466b82b2202c394815b0a7a4b8c73485430a82122c044805b080a0e3c3b780bd0cd63cfc91082811e120b8c0c887cf1dbd19ae02d815b10161ca42a0848b0a7a150c0ac838f0ede02f420280890e561cb419283690fe61fdc4418875101e1de4220843b07be0edc33580cb02be3312335ce690e521cac140866b1d5e26043b9c0f326051dbe20287290e561a5c34d869d0b3a2f2a0acc36102b6202c044805b1e5602f42098773179e055c3fb88750ef2032c0c8815924424bcc784415986c2056c79580bd082602243b98bcf00b6202c0ab87f710ea1de4065815902be06443f988830ede0554394872b0e5a0ec46729301012e00ec04e83b725de2bb48ae818a82af104c1b087290a82122c29e805b0f4e0c7c1928bd702ae3dc41b74bd78e562f4604a83d6979f0a041418f271e62024c08088899236035a3d3c4130e521504245853d00b60da41b883930b5a1e9a3b9c36102b63cac05e841310161ca429e85430a82122c044805b071e22241e687730b5a2f3c140922101960644780477380b6056c40587290a82122c29e854306c23cac05e838f11120f3420986db0dc6176c044836f179a1fcc0af815d1106032c3cd8772979f0d84395872d02ae16b404a83d71e4e00d412a4bcd882633ac5e5c36f22da11021e6c41306c21cac3ba8779110621d440787f708760da41b783d9063e0f340ab4889871e0d840ad8f2b017a104c36d86e30bb6202c394853d0a861504245808900b60c941b487f30fee220c43a879b101e1de4220843b076e05840af815d01961dce14192f082c31a74394872b0e5a33bc3338cce82b7202c37186db0e521cbc395841b084a10a405e8161260a056c7a486c3001201e43518f2d0bb608043b8cbcd17a219b45eb415b901610940b08429017a1004044805b24423c1c0c8815b1cd20b8c79e87731db9056e405842502c248847838191085202f421084010112))) (q (ReplayFast.packedGroup 6 0x3dea576c7ff05c648843b78e6902ae022402d8aed017a2df43398c49083610847a08f6f05022dda339c3610db61b9428884c30ce52df63ff82e30ede39a40ab808900b63b8476c92ed05023b7c5bbc0cb1d5a202c3bb467381121ca4395810b0926382470786730eb52bb61b080890db61cac3728429083a1ff42ae84c31e823b84670810b0926382411e875a8ffb10a420e8f788edf1ffc3b78787a44233123b7cb77085a1ffc73480890e524884171876f0f0e1ff405e8b7d0a8214f42458aec96fb022402d8f4319ce0a0493447878ede1ffc394872d05c60c4c18a922116ee10b473481570e5614445ea855d017a48e434b8f0725aa152c4ae476f8e522ddc0ab808900b61cac1c78787179e1dbc05e92ff050214f406585430eea220c6b78b7d1ae91dbe396872906261cac34b876f0d664b541548f8719a308744824bcf871e1e1c1b087ff0e521cb41718313062a48845bb842d1cd2055c36d872b0dca14445ea855d098602f4670869725aa0a8c4b1823b123d1dbe1c7805b0e52150429e848b0a861dba5bbc7ff1cd2022402d87290e5a48841898cc5062a0b8c5bb8cd1017a2f545e7828101961de443a878b19ce1094752cb611db9339e02d92ac97ab022402d8bd50502032c3ba8779110621d43cd878b16c23a925eac05b19ce3b645ea879e99a3016c21484271ed23b74783854b16c21b5636a81a896ef1ffc394872d05c60c4c18a9221198a39a40ab808900b60e3c66880bd16ee312421087870502032c3ba87770ef2220c44288750f36201c3fb878b029e122c29d85431d5a06a47844ead864a4a9a0a7c36900260c940a78ede8f0f1ffc1719221198a39a402d8ed916c21e1c441876300ee084478a4c49a5fe3d0a5bbc38f06c2055c044805b0db61b942888c4909860a0406587750ef2220c43a879b0fee2ddc2498ea599ca3b525bbc7290e562dda668c38f0ffe0b8c9108cc500b610a46688ee316c21e1c441876300ee08447904cd18dca1ffc39482e30db60d8421484c3085a48842ae8cc51cd2055c044805b0e56312466880cb19c208f4677ce451c56146c7044ce18e521cb46708cdb0a36335a668c4230ffe0b8c9108cc500b61de443a878b19a23b7c0858f1899a31de443a87f70eee2214403877511061d8c1c787ff0e521cb4171831301a2034c03381570112016c395832525be0da41de859d09260f641ef869325463a9415180b298931b9436d8361098610b42ae8f031db2152c2498e02979f3d0c2128f3c96ef38241b7866d1c1d1ffe37386db05d22ddc20082a50eaa3cac11f8cd08eab02f48ed8413081e1ffc9768f77047e3dca152c401085a10143aa82a496ef246c0ab872b16ee31245e78f3102024bb444980d71e5e02f404989630c5e3c9a5e7cc4916ee1ca448d86db0dce0ba491081570dc62f3c05e8cef0322337478585410966040478385db01ae16b44af4cef82ae2ddc5e78eff01792f3e396872906261cac5e74c4996ee1cb439483132442055c395842d0eaa15746248f011e6a152c7188e2b12ba4b5434b8e2d0cca02f2624d22119ba1cb4394831302ae1cac67780bd179f1a5c96a82a9040a24125bbd22118922ddc0c88cdd08363c2a5bbcc4916ee02f40448bcf1d923cc420c8f2c99e3016c7624bcf98922ddc05e80d30e5a1ca4189922102ae05543958bcf1e623c049768f2f064a33c41408f2722be09447898ead03160a6c108817715792f3e5bb8bcf01793126069891b24423124782819119ba3c747834f05989210b45bb80bd0db61b9c396872906260ba418a922102ae022402d872b1dfe3cb4780823f0aba3cd42a58e311c5606a4339921c9dff0224764c05b0506032c3ba8779110621d43b187b31d8b0814037800503c533be141808900b6032c3bc88750f663aac394872d06260c5467792c31d874bec7a14eaba442016c10281e3037e3bfa677c08900b60a0c065877511061e6c6724c4996ee02f4910805b071e312406281911e0216b41028b6f03d1312636d8b770dc60d842ed838f017a1cb43948313062a48840ab8bcf1e0233bc2108f2f064a33c41408f2722be3ab40bb8c4899e348847808b77017a0344069891b02ae022402d80cb243e1ddc0bb88851d5a201c8af92a71e4d33be780842d0e521cac2ae8f350a9638c4715866d1c512f3e044805b050616b41028e6e96ef034c394872d062648840ab808902aa016c3958429083a109c66e8b771e623c2c7b28205179e39bc13f92fd1e82025c0bb825103160a6c55e4b77a44210a466e841d0aba109c069872d0e520c4c0ab872b16ee3da47968f070a96081466d8e2b17620a6c1288c2d04763cf266ec19903223c325bbc41d244210a42ae815716ee3cd4780854b14f52dde1c7841d0852246c910805b19ba3c345bb820502ee01dc75c876322be220c7a187af19d709fc9034cdd883a4884214855d0846034c39687290626055c0448cdd04fe33bc6758f09247a152c764820505362ec2675c32519d64b7a677c7290e561cb42ce85a30d261acc15182511e8933ae396872906260c54910815701121fcc3fa8883110a1d8c3cd8807077a0f7c673915f24d63aaa673cf0319cb152c0d44cdd871e016c06587750ef2220c43a880f0fee1ecc66e92e1002a07aa66ec66124421ca4395859d0b461a4c787869d2435224e394872b1125) (q (ReplayFast.packedGroup 6 0x1ca420086970d36031c0ab80890e5e1cb47a685230d8e3cc430a820123362de411d8bb6828310041e6874b02824b9c79f840d179a3d0a1f4c28d23b6053c3958f7d1ef2104c20783e9233a3dba3b3cc4d1ea91d2e20092bb1eb64ac21e6cf4d23de3cea146c67102ae0f3414680bd001201e43b3874b042e1dbe02d806b0dc61b6c394872b0e5a2de45de8bb70cda08ec3178665176a2b648ce85da8e9719c414680090ece01e405e83cd029e055c044815500b61b8c36d87290e5605043a591ef1e4e08045de8bb70cda2ed42ed836124be497492a8e6e8e97053c1e681410ce20a340048767017a022402d841b0e96032c0cc8ec28e971ca43968313062a053c1e68141083219c414680090ece02f43bc88750ede09443a58f2c84a3016c10082508edf4bac793428d879a053c338815700d61ca4395872d06260a3413c876f0efa1074126869b0f0e019c0f7831d24b6241407f80d68f0f1cac3948671029e1cb41e6828d04f21dbc3be841d0d2e1a741268313062a022402d8bcd1e6e3cd410d819923f51df60448f3105c6148c7708aed0ffa042c0cb929c8edf0f3414682790e521cb41898315029e022402d872b0402481c3db87af1062220c3be87c901960a5c0cc869d0ffa1a5a146c3cd029e19c402d8141083a093497391ef1e8a0a3491c82e317963cf41ca876e851b0f34338814f028210748f7824d1e8a086c394872b0d3616749738f3f0112055402d86e30db63c9c5e685d7051a39bc92e8eca82831ca43968313062a016c3958f410126050490882551e62095c0de820104f648ba3b8cd3d0f191d2e20b874b064a3cba1e6c14f0ce2055c3958f4d079a3d5400480791e521ddc7a48771083247bc79d862f040a2eda3bbc0091e5201e47aa86e30db60d842d685db176a07ec78b43cd829e19c47a6808900b61ca4395841d049a3d4c8f7869b1e7616741e692b51e522f34104827f23da3d421e6d2e71e961074394872b0d3616741268f5300b60e54192836b0fe6220c10e876300ed053e338842d029e100406484050812100c43392e907991dc63958c26829f10b433881570e5e1ffc36180091e7201e43c3814f0ce21ffc0048f3900f21dc43b3842d0e5e1b0c044815500b63ca43bb80cb0332495c11f8f508eef016c395872d0eee1de44428875100e1ecc40a8f3b0126095478b81bd03f6078a40ac72b233a3d2c0ab80890c5e0f0472084351add1ffe0a7842d0ce202240aa87f70ffe39a429182e30852109c7658edd25923cf23ffc6710fee1ffc1e6828d04f63d6c79647ff8112016c21484271e5a3da4100827b0332485c065924b1e791fde7a484271eb648e41e687ff1e751e4e2d8886d1089053e216867102ae1b8c36d87290e5e1cac1b0814f0d86002479c85db0f261e3479485ad17da38e23c9c6a30f19053e0a7838f06c210b433881570a4620545c68217040a3ca2291c7290e5e1cac799414f8ce2148c0a780088ce71104282843c829f148c214814f05c62f9a0a7c4230852148c734838f06c219c40ab805b0db61ca4395872d0dca0c4c18a82e309861dbc0a782790f26382411e8cd6829f0e3c338808900b6032c3bc88750fee1e2c0a787930ce649fc77146738ce64aaa3c9cf5109263b6a3b7c3611e863cfc76c83250f26124c3c8916906d1148e1c78361085a19c40ab86e30db61cbc29186c30bb61d9c05e878d0d461dba3c6c7290e563924720866d1c751dbe02d8f291e2e1dbc2d681fb16dd1e1e351821717711d9e3c68f388a470e3c338805b0e521cac39684290a4603140cc8f351ea20c4c100831504a24b747a1425181a61cac396825504a206f412b922e8a4710a4338808900b6148c79a8f51040209ec065924b0f0d148e338852304661d9c14687ff84fe3ca23b3c5230e521cb41898315084619c4044805b01961de443a87b30ede19cc9728f2e8ce7022402d80cb0ef221d43fb8777110a201c3ba8883101e0e3c0ab87290e560c9496f83c306d21674245869325021a7411d84410a863382291c72d0e520c4c18a842301a60e3c338808900b61cac339825504a200c412b87870ffe09ec7978f13007e083403987630ece220c43a87f30f9a4b7c14c859d0a451ffe06a867100b63ca47a58f17064a00fc0fd80730ec6220c3f983690916124c0a98eda8f0f1cac069872d071e1ca418983150ce6094412b842300b6032c3bc88750fee1ecc3b7928123fe167410092df1e5d1dbe0698f291e2e07ec7a7467380b61ca43958f3b1e4e09ec10080cb02b64b3c3ba467182ae1ca439582850ffe019c33984010ede2df495a80bd081e1e1c08080d712d619c44b14b7d8ede10041b0840b0f0e4bb44498f768f0f4b8c7b7476f88021014204840310ce48e49718f628ce71ffc3c3876f0ffe39a4033828502ae02240aa805b0e521cac396867324420c4c18a82e316fa4ad405e8bcf0502032c3bc88750f162f5408092ed01ae023c4b1818b0c5e239c78481771d692f3e7a08f031db2040408580d713b2023c0bb8eae96fb022402d8b7d179e0a04065877910ea1e2c5ea84191d492f5602d92f8979f2bb47be84191ed92df67a084191e792bb620e84271ec919ce3b787ff1cd2055c044872906c20b8c5768b77017a2df40858673189215045e5848b05021d6a5bbc72d0e520c4c395869711261acc96a82a919a2) (ReplayFast.packedGroup 6 0x69620d80d682e307d403e4161844a01f20a3c54b1c5505065aa8a0e81bf05846764083807a3a1c0758e9680f70144112808280db035c00d807a80d71f64349403d8e521cb401e806b06260c54171806d01be488417d8147084219c206fc06d034a01aa036c06b0e521cb41898e6900da037c18e9235244a05045f8822e828301ac06f800900da024403391f10e5a1ca4189831d035a035c21482e3007a3b6c0cd8f5081bf01b403587290e5a0b8c18983151cd248843388171028e10a405e406d80d61ca41718e69007a0bec76587872442148a035c3b902820254035803d016e031403687290e561cb47758eef01be3bb41898255062a00d412883d681bf01ac0368eef1dd608043958141233a3bcc1d8803d018e02dc06280df00b61b8c36d8239017a01e42ed85a50ea62d748db922516de0eec1c78ef6847300f405b80c50e521cac396842306261a5c18a869d0ef905061dc814082e300f403680df24ea18bc93b41478e5a02440b8810523e205cc093803d028e27640cd8f0c828f3b540ca8ee2828301ac01e80b7018a01b402d87290e561cb47758eef04020504049921104aa095c18981bd24890506100806d1dea00f405b80c50e521cac39687871dda0c4c18a877d24121a743db86970d2620c420e84270b3a1fec77b92df1de501ae01e80c7016e031403686e70db61ca4910806b05d2049c7758ee7032a3be411f8ef3013e02f43c387bd0b5a1d9c245838f0ede150204fc4291e5500f601e8147013e05040d2c7fd0011050601e8147013e1ca439682e306260c547348095244205048f88171100e19c40b9810508461ddc14080bc828300f40a3809f25da4884394872d05c60c4c73480670e56467404a806d01be016c7798b4f1dda3b4c77b8b7d071e06940658281047a3bf40a091af0d2d069602d87750ef2220c43a87630f16494c038414781c6039c15292f30fe5027e1dc803d00d61cac8ce806d00b61b8c36d8eeb1de63bbc100827b0d2202f403c85db082616b4941890b242d01ae395919d012a01b402d86e70db64bb417481271dd63bcc77b8205071e01dc3b188830f5e069413f82831dda4aec77e403d80da037c394872d013e39a4189831505c600f43a592d3054a02448f881710fe605cc082922102ae1ddc31780bc807b027c394872d05c60c4c734806b028e02448f8928f02e61d54004831d246a06b491283e9007a23dc117403d817e01b406f8ec71e763ac43fb8f4d007a08e41c78c448eab1cb40a3809102e204148f88173251e1ca4189831500da037c91086710eee063c140823d047202f450489c902ae10a405682a30aba28145088b571415051e3968729062601b406f872b0f0e3bb413c823d04723bbc910815702821a5c96a82a31239050677b8ee71da61b6c39686e50852109c77c84c30aba3364779406b813e1ca4396831300ce016c3aa809123e205c40828807063a06b406b840100d6032c045808d028101ae02d87750ef2220c43a87630f16051c171806d00b601ac3ee8edb23e648ca403c72d012205c408291f102e61ca41718313062a39a4033805b244219c43bb80d10802022c90f80cb100e3b523aac09f05c639a40368ef50f0e2d3c76987551dde49fc200840b24723bca3aac7290e5a0c4c18a806d00b648840ab8ee71dee100c06587750ef2220c43a879b0f1606a40a685430a962d9204fc6e70db6027c78f82a581ca038c0368b5f1dcd027e37386db054a3c7c05f806d1dea3bac13d827f05063bbc7768efd22be48440ab8ee91d4e095c77b803f24d60f7c04f42a5854a0ee609391d6854b0a940368eef1dea3bac1dc840d08063be45e68ef6877308040368ef5011a016c06592170ef2492477642a580da037c02d86e70db60ba40938ef51dd6023440a80cb08020a941dc8b770ea920563ba8779110621d43b187b319e1148e214915d0a45201e02d8eba8fff1a8c21e47fd80ce1ca43958423257a148a348c72b233a01b402d872908464aec5eb8033065247847788eef1de63bac5a78eed00820e24072820100e61d8c44187750f5e032c8db84050b3a168c77b86910d623bea3f9c0e301ca248496d47bd86c23ddc036805b1dfa3bac77a85ad064a0dc477487fb037e07ec41887b703c919c639686708f0f01b495447779db22764781476f81a601b406f872b0e5a106c78d84211dee3dbc0b8862f006209547a0476780da016c8af8ee91d4e07ec9524671812247c40b88025022219c406b474b80da038c06d80e71e163adc91a8ef68ce303cc07e818e879b488c3b14157883a224a0a0c06d0e561cb477a8f3f1f0a05c2036c72b02ae050406c80e501ce0f3496d8f4d011e0eec96983e9017a01e43bb8f49083247bc79d862f00da2eda1f4c41d11110f360a080e701b6038c05d80b7017203640ab808900b648849798f0b1e123aa4047915f1236035c7818419083a3c1c05e8ead101221d43c587b31d563c041718b611da901b60368d6e851b16b471c414fa44e1fd20a0c1570ce20a3420080c9028202f400480790ece0fa4209882d23de3d1c100876e82830a34200814f0ce2055c03587290e561cb4189869b0d2e0c5434e8141079a0934973878700ce07bc18e80ff22ba035c3a5925b12091e1e0648bcd0e961df43de8f348efb016c8cc474b9e9610347a843cd8ce2053c14681410e56))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0f241e980be07a20a4c05d0291052e02e814a829b01740a643bd811a0ef21e0c08d07810276043809c8487022c12143c3811a0f0a423c87d108d208643e8820907721f441d47c3910e1f0a3a7c8750e9d209643a88248f0b21d43c2483591064a2a3a3c8830e8d201644188568fdf220c402410d8fde04323f6c7ef0fd91f5e3f787d68f8f1fbc3e34823906a208a40dc8351035200e41a880290ab21a442a484990d22122400c869100120f6434883c8eaf222c3ab484f9116213a421c88b10851f963f2885e909b1f9442648338fca20ca40bc7e5102d20c6418885c909720c442547ad90621eb2417c85b105d1f6e42d87da8f43216c3d047f1910a1fc23d4c8850f511b4643986d0905321c4368478190de1b423abc86b0da1143e414850e821b1e0408640178eae005a3a7c74f002d1d1e3a38016847f038c02d823e91bf0c3412a489380be33aa444c10b00ba48da433c0ef009a48aa416c70b23a1205604991a6901b01a48ab480781f645822aac0ff0aa90f3e04a83ce8167023c05945958de616521e8c09507a10f5604a83d48c871cac32141f380ce07ca12ac09304a9092e049824a849f024c12747fd81264552129c09304a51d163948744890b1bd424246478e56191a1bdc06906f5020603180808163023c05840af811e02ba05ac08f0169054e03281528b271bcc2c9459b8de6166a2cbc6f30b2d1666379859889131bd424444838dea120a243c6f5090d191639586448c931cac32446418e56190216dc6f705b51c8637887208e4b1bc439247f78122451a0b6c09102d905ae048816a86fb01a41be437f80d20dfa1bcc06906f101ae1d8806a8edf024c3b747f38dee46223eec32f23091f6602891768f7b00f474f47b7807a3a6a3d9c03d1d311ebe01e8e968f1b00f474a478b807a3a4a3c3c03d1d211dfe01e8e8e8efb00f4746477b807a3a2a3bcc03d1d111dd601e8e868eab00f47414691807a3a02291c03d1cfd0fa601e8e84870300f474e4141830a0502148c29104810a9632c8730847f398c03741718a9e0e9496b41578af600da0a3c64f0e610506078808f0162453c05740df81be05dc0ba900a81bf40b40bc9064819701a41c0409f840203943c1406b8dce1b6c78f806a80fb037c507406b8e521cb448d8313028e03e4035809324221dbc14d807c80d7051c39687290db61b9c17483131236488437181410316032c507806b047e027c2ed80bd01be0aa40ab40df8e521cac15280df0e521cac0ae8b49167a2d1206fc72b0e5a037a0abca0f031603e439592711d8213d4594406b941e48840c580f90e5a1ca4189891b0e5601ac93881571d8223ba035c6e30db61ca439581f50552089403585d3017a05c427b82a59c8a1e343338e3882e33cd47a18eb91e423e1c13f825d0b42310a0abd221141e33740c580f91236023439592711d822ca447684f71e6a3c347a18eb904fe037490f41418db61b9c174891b054a03e4026872d0e52491c18940cb8db61b9c174891b24421b8c397818b019608fc04f85db017a05043178f271e063abc79e81770b5a23ac5938239076e0fec58740cba442062c0a380f90e5a1ca4189891b0e5e032c7738ef91dda0504753815707f63bdc2ae854b07be332c585823b1d82303414d9270819748840c5814701f21cb4394831312361cac06580d302e23c3478184f70c5e239c79c8ec10d2e0aa49384171831603e4396817109ee239c49f81771d823abc938823b0536247a0b8c0d30e521cac7a183e90ef63ae2065d22119ba051c07c891b011a035c20081711e023c347818ea900be09fc27b862f1e72055c21386911e163c1c06583df064a1dfc1de828d8fca20320b8c1470e5a1ca436d831312361b8c0b8828d0552089403585d3017a1e343328522851b246c0a380f92442062c397872d051a49c47608ae9047609d4569428d9e4e3abc0bb8abd03f23c520b8c0f901ae10049108cdd0e5a1ca4189808d09ee0edc79a8f4307d23ae402f827f02ae05dc06e929f258e00e40b841478e5a1ca4189891b244200f47428e871d16051c049915f24223a240c58e7f0ef20a6c15182a103f205dc06b8ac9157a2b145cd866508523a7a0a3c03d1d16017c74292211d0e064439687290626246c0468e8d04fe1dd43bc808f01e61d5406b80bd0802051c11c8f1d01063a4c065897322e5051e05e803d1d16488437186db0e562e6c0a382511d26176c1464147807a3a6c743872b1d2e15740a34779a44200f47438e850e5e1cac0c58e7f0ef205dc5cd88ef04723a5c1fd83df16211dd601e8e8d1d0a3a1c0c887290e561dd4317808f01a63a7c0c58e7f0ef71a5c0bb82a311c2237a3bcc03d1d0e283c395818b1cfe05dc5944775807a3a2c746827f0c5e1d5474f43b981d202341dc854f23061dd21f4c3e91e851dde04882388edf1cac39682548ecf03e4915406b8e521cac0354755811a017c01e872b0e5a055c74b80830806032c3bc88750f661d540f581bd038609547464755807a1ca4395859d0d261a6c35984271d3a168c749475397c230cc1768bf88e9b1ca439585bd232d1d2e201840f1ef91a463488f0b01c23aa2348c0eb01ba3ada2d2c05122b5148e3318e3e87d318bc7c443d78bd246821ddc77b01950ee6201874c854b03bc739407d803e01f2128c101047b106406b42398202) (q (ReplayFast.packedGroup 6 0x16128d3c7290e561a4c05e51a58df61c7a8cdc18b0312014c05951998e3212e28cbc6651e0b159c7828630a31704bc0c751898cc615ac318518583aa0a1c1334bb9812a024c5dc51838b0218928b9c65b0e61458641d8864a2bf07542c55157886a1a9a8aac7090e413bfe159831c89c3138477f514b88ca14cc38884bca28f140445e509fa2921cda826c09501262d84047802f0036193c8264c278c96309a832c6610e6d417e3758fe6a03b195480e504d86ba0ff281cc50d0a02254a817c83d0fa93dce047809305463dca816c62f0d513e2604780911f11409e26e8ee0927324e40e981d9121124e647e81d51271407604a808f08920fea7f4c5670b0d3f9611d8f7181263dc47f2817702f2417a7f2cf71011e024c8018175204d3e260d8818a9f0b17d42c34f7d8cc2159c7bdc23b0c653de644d88a7024a22da7bbc08f24513dce32b82729ee3023c0498091203a427c0bd904c9d27102c7494c27812a024c6134f6f811e02440c54f6d82f240ba7b5c1c503e53da63298730975b01540594b8b975a2e741a08b8a8397072c0e686ee9ecf1bbc0e683089ecb154c29f474780be06fc3a34f63881e0c942d683709ec30234206883483bb07ec0df81dc9eb7151c2964f59860e05aa7abc7010e6d0fae1f587309eab03f406b4f51884e0dfa7a7c6bd083211527a6c5f70be236226c1c5e70bda17846c1433388d612c419986ee8b13159c2c44f4b8f4e035c04883089e930f7c1ed90069e8f1aa47a1c75d10fd3a1e7438368802f0a3400b4f41884e1d1279fc0ff01e2403279ec62f05b13cee0cb810b02c53ce68ce84c10c9e190a79bc10702163fea79ac11d23bd3cce2bb8f318e2e1bba797c0d10e861a5a796c0a504e53cae13c81c104b20902794c4130b3e0daa793c0d11e4707cc00f922a9e431a8c14b4f1f894210941bf4f07883e3c1a78ec19324d2053278dc30704953c6613680f301653c5e8a587389e2b02b40c74f13863a08e42b04f118aca161a787c843106d11ce2b284728c3317e438f41438e1a186209ec143003a04f2786c6650e6d3c2e37485929e13192c3984f07865e0dea782c5851e0720ec429435f8ca61b1a1abc35700420d7a780c0f501650fb602a83ed06520d6277fc70b23793be639587309def0afc16d4ef1869e121a777c56f0d353ba638c84c29dcf16543798ee38dc61cc2770c46509093b7e42787c09dbb0d3c2cc4edb8dee1cc231ac6650c693b662b786409dab15cc01b4ed385520c72408c7f110213b2e37982a49d930cec2c24ec78266121a762c5730ae200da761ceb90ab93aee34380d71d72113c2ae4eb9835e035a75bc13505b53ad6151831c8c3318643904eb18de61cc2757c2a30d853ab609a91c09d5721ec4294ea98836113c06b4ea78ace18da752c6510e613a7e02f87fb2526484c94c800d03c93a76046840f10693a6e04780f101ad3a668d280d7011e062a74bc0550161169e1e985a717a13a5607380db01ca40e2749c325072a3a461b583cd00e53a3e07f81a49d1b01742498871231e0522745c5750c813a26020838906d63a1e1e68070809b013405846b58d6a107434a4e858cba0ff2741c69f0b3e19da740c2af056a1acc1164e7f971a0aca03dc0f900f539ce1d1871d0c152d863268b6085b309640e082d89cdf1d8c0394e638da61cc20abc57d02ad17262e185c90ddd34f6259815299e31c4c3a24ced86660cc43774ceba2d20da2673c41906f53386232848299bb1a1c3a24cd9837e25ac9354cd7884e0dea5afcb5f03cd334615e8fe6998b1ae43984c3d80760e6c1f28071187a0272626c76d102e1102624c64f0c8d311600d922a988715bc2c94c278cfe19125f8c27f0386022c91d4bef8d660aca5f6c06501ad1aee35d873097cf09b43984bd786262f561628308979f195c13a4bcd971a02ca5e5c13b0286044c7f34bbd8d321a5c5dcc5750c8d2ede07c9174976b1a0406b4b9b8916054a5c6c6550e612df603287aa96f316741bd4b7783ca00541b54b4988522d225b7c32706f12d9617382df0ddd2d562128b5496c315bc3234b5fa5220dba5aec91903d12d5e325864696ab12cc1bf41a397de068a5a7c42506f12d263a18698968b12cc1bc4b3d8832114a35bc6b70e612bb619384a106f12b661938358958b20d4957876322d22b12564c3a500ed2b16039800706d1283e37887309413124c0a44a05906a4b624ecc48b0a7127263a1854092e72584039496b8ec648b40f1492186420daa414c42701ad0b6613c82d90481208e4118828923f0c9c1ad4291811609640e08290923b1c8c037432d865a0cac377490b80de1c8c44449058e2214cc3a248f789fe0592476c0ff08a523ae61788928283014c0a048e1a5220daa0b8c05b02e10a4613c82909117017c900488780be39ba442c0692315220e027917490fb01845b7487583263d82439c407243521c6206920c90df01a48ec486b8bba3f920b0c06902c10946034825090d3064c92c485f832648fa42ec40525c1216e01e8b9a90af0e947f4407380b601ca037c05b00dd01d602d807480e3016c038407780b601da0b1c08902c5078e02f81e28483022c1204165811205920b3c08902cd0db6030836c86d701841b5409b810e026a1dfc08d077d0da6030836886e301841b8436f80c20dba0f3c05f03cd07ae02f81ea83cb) (ReplayFast.packedGroup 6 0x43c174535b88da054477453598cda47a29abc0ed14094d5617582ed17a54d4e1768d14a6a311242d352c1812a0a8c9a78bd100520ca49a892c107fd4d46151934f012a029406b534f888a4d3621186c2a41348243d3534b85de26fa9a4c2a104ed37d63318df4a68f0d9c2d84d8f8cca17c48f14c9fa34a1c7c37f8c9e9b0f361c6c75345898a46f29a1c66523d14d061768d22a67f21544488736a67b0d4c2cc5337a66e345299dc28504ed34de1768d369e3b017478e53398b46478a99bc2ed1bf14cd675591daa66717cc8eb5331838a0952995c125033e419a98bc255006205aa263c4d309aa131c6b352fb89a6131c51952d790f61c7a963d067210a152c84452bb89a6135463941a381c6068a925c0e7249505c60738170a4bf0e2498b52358e024b1a918c0e724bd476610287829e4303b47904f5b880e3d6a7a7c0e924613a360cd8e8c9d07104c741409f84f6027a441c0fb1105092632882488213042496b4f4d833248d277ec6f523b1077601f81dc9deb17847a64c3d82023d3a070c0e1187921ce075887290e301844384ef388064bea2e1c7110b853bb62ef8f1082c303e40b04eeb81121cac0468ef5233a3bcc0458eed1cd23bac95d8efd0dc61b6c9954ed98c9a3b62976c5b925d94a7626f929c902b18ec40a532f8652121a996c5ad24b54cae2d685db11992bb62128aeca653076413253278c1e1c827c2c1d71f094c96142831ca6471bfc38f53218e061cd28aac61722a917962f281d51e2119ae3358001001e3a1a98fce9103cd4c7637585d6a63715bc3268594a633039492d53178642010410280750ec6488c916836b019207a298ac6ed05d14c4e07a80b4a623108c31e8694a4b73a4492d530f837e07e40f150a788521d0c29e502589fa40924f2c2ed13c94096285850916113db68128f6d214d4c3638286ff0e0639da985c99325eb13f42848a489327296c28089929ccf17cc2f485fd1ccd36366c392f51b19361e33386651b0d2e6638b856d0ba117ae2f585e70bfe2e4a2f5cb990bd6362a88ec5e7147521ae88e886aa58b285c17689e890af44747f788571fe54476962911c9b0b1c6425982e897130d141a18b889b07177c2f985f11b1536066c28d831b01477625591dca613162c8b086a8a60f236c8f488d6a60b032406381e301df24640a6404d81de0132980c6ef065a4bfe2bc8036a3c71bec8f18734a5fb0c9c40652fb86460f6c1de52f98b76335a97bceb90a62054a678c1c5049d2b5e08f91de959703dc040434781c601ba025c04b0732160c1a34ac199e20c4a55ac4210a792ace5598ab51596075c56b4ab583a607545734ab395662b040ec8ab4a5e70abc32b82b6a5e303f4977c2af257a0ada124c24904e14bb636e86d70dc61ba411092eba39e07ca974c7a90f611f2e02a80ae8093082c02487cb051d4b9e0289174a5cb03e493152e3810201fc068802106f1494e2d69252a57306fc95c52e182e63d6296ec5510a714b6e0c980e90eb54b668c78370a04b05ec0ba90249413066c50452d7808605e409452d58b264b4e3748486a5a313bc967c4ed08ca121a965cf430d4d4b2632c86208347068c037443f8eb210fa963c6670b6122063338f56875722041d552c587260e3c1ca912ca587070c445497b84fe25ea66cc1fb19b11f2e3d487caa57b195c39852b983ee497295ad2cb0ef901ae035878ca23b44741d283a72245447688d83a922394ace3fc9293231a4a640058148a56315b42ca488190062202851c62b0c5215b42cc502b819e1ae4315865b056517662b285848bab176436e85d4a043064c7fc46cf8d9e428c0bc902a8d9f05ec0ba90208d971b3c36584969de311947784fb98df61cd27cec65d015a0ffa7c8c5ad0cf51f3e0cb87ce9f1f3e3c7ce8f8d02ee3e6a7c7cf8f1f2205e47dc4f8f82f605d47c752ad83b2162a955c59106b5207e8a8881ea55315944114e91802a001474852a78e0e1c82952c45d23854a8e03492a320df0e3c1cd906ea54701a40318fa39f4a0e0c7d152a1918210e4469529f8e1a49ea744c3211d114a76385929780d2019423284bea51f06dc833528b83d624640a45289918213ec45d52838e1a1c82940c8cb115e0d9c45c5279861e49e293dc06700ca0af41745279914a227417588aaa4ef0c3c0dd52758ada175a939c06724e6085c10890c0a4e7019c0318fd504163f12411c7051046470a938c1bf24d31fec90981e6a4c70894040525f8ed21fe41c78369000e01c292ec27b1115496e43e81e4a4b3129c0a9525786420e141b45255837e494e14181e4a4a3120c09f524b887625ce4b98812a493014403f5247a30e0dea922c5750c91490e4d1898f05da263291fc0d1037548f634585750ba148ee0e2826b049e192c159523981a21d0c34d523786520f3a91ac4f702cd48ce0cb922f82160522914c05d03361f8a90fc0f1030202ba90dc113003e0b0409c521786aa1662903c1b3240d48360c5818f0222477a8a5c4230c720cdc1e845c38a66241439484dd2296156416f84650dea12e424191650b861bba904c44b1d85481e225855ca40327d44cd812514bd226644c88b5024a22928fdc06502a600ac06b51f580ce07cc01680d6a3e745442c251ef8e5a1cc28f6c6830e1e1d128edc6fd0e3d476623287190ddd475e1a191d18ace16128dbc3410bee))) (q (ReplayFast.packedGroup 6 0x1c7a579c1d916b12bc657884fb15e551561628efca8a707c42ed5451866e513e37a944d8caa47ba708c5211c21512e30d859aa89315cc2ca54438ca615b43068592a7db13148e392c4a7cb1c54377535381a2105c0da855ca66f0cec0918486a413482458a8505166d482628685071b812cc607492b8961b2cc4282850716192cc66dc850d16613b7e38b9300962f2c5c6e1850d16712c5e2828507162d32366468c7d0a1a2b92646c5050a0e2b7a429d35319210cde19b865527ca214c64683370caa376c90493371dbe13ec6f2533790a6323499b520990a632346fc8853191a324419b920926a50cde4298c8d07aa0cdc19a9443191a214c9f68c90a8874b046fc4c8da88619549f28c8ca88f0aa411454459bb213fc6cf52038cda4fa49018f56a88732349d4c3d5066a0cdc960536f89fe369a960c6f10e5a0b1438686eea41319549604c8d86163232757c46118292c6e32b8eae96332c6427d850116352c666ea8507163132364298a1b10a632345334da589fe3692646c2ed19193ac66ef84fb1bd13236188885324123ac4646520990a6325464b936f27aa32241d894430caa15742ac84c5266a323c9d485a7241202b42808ae0a75319544298c5908461afc30a93a8a66b4fa42f09334a887214ca1fcc89287313fc63b536f90a64dbaa1bc4fd1c8550ce32a8a0e90a70c444294eb18ca63ac2591c50b1645214e429865525e950a627e85091b59214e9f2850b10a650a49ea84fd194e390c594920f270d50ae27d8b28a853214c903c4fd0a0638aa591c4fd0a062c8a429d3e510a53b7e9ea920f240d214e758943327aa142c4298edf243d4f5620b94289dbf0ec49ea855d0ab2482426280d108464d3435f942b09fa50dc6198e35165a3b7c0d8866d055e185471e54378bba469443c915105da50e40d89436a873481c578543799f24fd4696542b89fa392ca218b2ea7ab13f428490250aba36d40d8943ea6a313f42848db6a43f13f44f85209a73202545e885a7004203c48f7921f015e1b649048308970b13f4a1b4853a866142c1d8942b26a24f542248559170a198421185a7015a13f45928b2d0ace18c4429883b27ea2bea5c2c4c51d5e1b0c35f829f0bba13f4a1c91a510f245441768d2d170a159c0eb8586a7ab0f4c20b84231d5e13f4284943f28694d46a1594330a1613f42848ca319562b8c63d80ad08924d441ff855908460cec26286bf0bba4f548e8542ba866142ca1584fd0a12392c5978db708921574a21c1b12745510633687010e6950fe1768d08a8670c2ca19543d8bee31aaa1bc50918f550cea1994372877140c27e8e2ea87334cc1758bbaa86f140c27e82ed1a5550d62848db4a86713f42818ca0a86313f428485031b5550be27e85031c6150b627e8e4aa85713f4656542988920f4a903c449240e157418d934ea40f2f440109351240e02baa13c50d180d50961a08c68a847142458a542190961feaa0fd2b92001507626284b8959f142c567541b8a361cd2781d0db0d72433276fc56703b218c47818edea8333aac318541790fe21242d8541586c216c2a09c56b0cda4d1a76ac59b0b2a0d4c76a54118a0e322aa07c4d918d1503630d86c6a8170b14a04c71705d1501e2818b36a80b140c5724edf8ace16242c3833b0bba0ffc35f86c7012e198414286311dbe099aa01c2a90d855006224855ca7ff46bc18e53fd85da2fca9f5c70d27d54fee2248558a7f3112435f53f78556035a9fac5f723ad4fce0cf89f2a7e31c1c3a2461f8c3e4a9a9f7c50d1b394fb6176830b1a292bd61768af4973318345cc53eb8c3e1c829f4c56b0cda18c29f3d0650d7d4f9637891eea7c70cdc1948598a7c30d642cc4b05a7c24f8c582850516354f8e283850d1b354f8628485030a162c2a9efcb1d0a1a36929eed02f05ad4f6e2f091daa7b30a7c13853d78b0a4f568a991a4a7a71bfc69453d1866e15fa99bd33719214f3e2779198a79b08c40268276a79715b43068594a69b105c9a64d0d85da34329e4c72d058a3cca9e3c66d1ead4f16211869aa787105c22b47098e12176a9c4c0d127114aa615d846125514f0638a85daa77f1b0c14f8626a77b1bd48ca53bb8dea47ba9dcc095228a120c2428329025e00da893ce431cf2387c73d8d91224e39c29dbd1891d564e129dac5f10bee31c29d9cbd1082e0ffa997c095006e04e4997535589b228e26a0d3551a81381628d8e049d8f0d4476353b190a620ec8e853af814a0ffa9d6c1b124194eae0198021027d449e3339126a7530bc45b453a785da286a9d2c2ed14514e8e1768d34a74317cc67c539f85da289a9ccc02927314e762358036a737213c430539981aa2f42758c72d1d614e5e0ac86c289731c5425c539585da344a9c9c70b09714e460fc85b2a71f1b6c398538d8e1e176a9c5c1cd0b294e2612a803517a14dbe9b78c88a70f0bb469753858bce476a69fc2ed1a7d4e0e2fe871ea703199c2f391e8a6ff045c0b6537d8be21aa29bdc4230d2d4de630e859aa6ef218c353537588721a9a9b9c29b04ed449e2909126a6e31c043338734a6df13ec6454f858ace3e129b6c4c5237d37c66f88df6a24f0d9c8934df18cce37c29b5c6650cda36229b4c6650cda394a9b3c6650cda37ca9b2c12513494d8e01b82cd10d711b4377485790d6215a9b0ce6319b94d7e2908e12a6bb) (q (ReplayFast.packedGroup 6 0x76438185210cca1cd444691511fd217cc67d4895994230b47168e3128ca076414586650d57159c446889122a21f0c428875d0b12099c31888950d5551967018e2d28ca38c2a3acc2d09fa3062a37c0a9031d4b3604a92cca6d34da4a588e5e8a9b0c2c2a64def8a0637ba579c1d715e54dd62818dfa9007200c41f529d8cce43c2524c4df1dc11c2e39a88391fd1153627d8a4928ea1cb4a19854d09f62a0a2a6c4fb13aa4dd42a694850a062a0438583110de2296c23284df28de3b84097929d02660cec1a494550e4a1774a7794baa9bf13ec2818a5aa6eb53d42a684fb1a5e1994a6f946f19f20cec2f9937529df45848e853758be64dd2a6fc5031a2515362a69475a7aa4e8627d8a7ca61317cc9844895812e0cec1d894de8a9b15343f6c4fb13a91536a7a872d28664e8427d8a8309f629aca78828b09f61c0c54086650e6a224444a875d0fda1aac2a683189c17145428d8e0aa7431cb4a19947529de140c27d8d131a5e53dc4469151057e31740ec93a11fd153de68e8d2f0e06199439a54f5862253b2a79c4fb0a06305aa78c5150a3629aaa77c4fb1a6151d628a9474a9db13ec543533fa67e18ce2b38632a9d7054c17454e983b20994a73d4e51fd13d9e3968f6728c153963e388409b97140c6e54dd78a06375aa71c50309f63552a70c1d51351536e28194da9baf13ec6eb4dd989f63762a6fc42d07f1537607b818ea9b713ec6444e339c6630c4720858b29b320ec3f454d780d220a2a6ac5e31e21534e196835a88df1cb4a308309006211baa68cced019511be01a846f0395533e25e84bf084a14f2a66c1890316014c09f54c5a98a28c2264c4c9146d532e14486a8a99311ac37754c787620cec1fb44c9899229b2a62c4cd14b1322e64584fd1941530e6ee828b182d53066ea94bf80aa0632a5ec4fb0a063782a5dc28b22861aa421c8d8ca9730a2c35454b785d62ea2a5ac84310c1370e6f585091b8552ce2848dbea963198c72a54af85d62ec2a56c86122921ceaa2fc86310c221448a4945ea957140c2828c76a953322c2848c7ca94f10841e84f43a8da3d0c9c254a590fe21242d954a38ada165aa18c6532795503e329859a9b3350c46cc4dd58312063407880b29b37007c01a83589b33366c28284fb1b31366e6cd84ff1ba93cc6379856d1e614aee26a84d7146d32d62b9859889a74aec6398cb509a6325295dd4a32576503aa51cc6d09ae322aa50d2c51481527e17682ef135952765488a4109a6299a70bc2eb1385372e27d8ddc9aaf17f44e044c79aae131ca438a669aaf355ca4e8e169aaf372c6f484d11aad527626584d71ac5526e048802d28c1385e6be84c91c2d526626c89e8997b32f428a8ca6a92f32ac2678c98a92b04bc24354938ad6198c31942bf857e3adaa48c51b0a2a3262a47c4fb18d5523621a92caa91727cc26789ee96e303cc1594b6796e217f42ff8b6696e32dc43018c7098df17f463754898a0a13ec63d5487899e13645195485819a06ec7b75483859600dc0b4c16928c10b3651b84d114d90b2e16582cd006d5206048808f031951fe2b981ce9a1f34cc27f8d0ea7674ecc1fe547d867200daa3dcfb914f53da63798f68a8e30ca41e8526f80ba49ba9ead47127aa4ee2a3cc28b1a3951de38b81ef0ada18442e954758a363472a38d47114f551ce616828b1c061c0c39b88910eba1aac21a8d6aa8e34f547dc53218a424c827dcc4ff149518d6332887910ee21448a4863509e23ee2a37c46509be120aa36c6670bce1a9aa35c5d70ba651a62138378a8cf13fc60654658cca1c0c39b545f8cca18c436487368fd30a2c3e287e904ce025c0c7819d0631516ea2e945aa7ab1bcc9ea545d8a0613ec6ed545ba40e3792a2ac72d006e0b2c980544fa1aa124c84a539386ce48d2997d393265d4ea69d4944f1c55514619483d487a711941e9544f89fe36f2a15ca8d09f62a029eac65923dd02be02980aea753141427d8db0a733141ca1553938a0e1414588532f9b7a143459943378e5a5152186c337061a513c9d44e058a2a38126d6c50509f636b25ebc1d903ae2d6a1e9c4df27250c3619b86f50e5a4e6418693d50aba513c1e983d5006a00cc01083350652516c997848702fe1cc432b824f28c22f5c3708cdc861b0c34a288dc1a8ba13fc27d8dc0a8bb38bc2828db48d9b1b3416b53ed8e2e15e437753619c6a13ec72653538a42145470b4b37973238bc2808b36973313ec2838b2c861b0cdc396945d28a20f4c1ea8417006a0cd41948b9919ba1b8418693e90aba4d4c243817f28c2195c9b053e9a66a4ee627d8a498a0a292299acc7d09fe32825ccc30b28a20f541948335006a0f4c20b83370dea1cb4a2f945d28a20f5419a8021006a4e6419b86f507622e6457293b9098a27fc99a93c913ed2e6619b919d28ba51441e9842307aa0cd419483b11b6e328c2418b9928ca4fa475593eca8a71ba436f9452a8cb32c427d8ca4a8c717dc9625461849e0c22651cca309f632ba572d46115ca1404650546189f6141c571545d86165172a2dd20f265d36dea2d84fb0a0a36daa2ec31128a20f541948335006a0f4c20b83370dea1cb4a2e945f8aba4d4c243817f0e62195c1278bd6a8bb51441768d0aa8b7370c27f8e309a17516c68584ff1a55516e27d85051a11516667c94578bee13642c38b59a2a6) (ReplayFast.packedGroup 6 0x18d631a8a650be20a2c5348b9f8cca3d1c8d246359a26345c68d87e70be21bec33291a51a161aa412c8634835f0b140d743f38e620fcc2ae4b85970a50fa4adc01b027e52023f4c4fd194d0ebe3319346835f06bc1d787e91b490ebe0d787e906160eba2c4d15126ed0ebe53394370622299c179872d12b6112432a8edb061a13f404b8d331866392c65581d91ae60d0c2c48837108245243e393c7230a099c71e8bbb050a0eba4adca6727620c445338fe712b3256427e8a671c9632ac72381d9051619946b983432611256627e8d32904f17cc14586650fce1aa240cc4fd17f11fae81d90d88fd3138417944978fce1a9a199c6ef097e0ccc2db8ce6835f0c440d78da50616125a3e0d42518ed125e24b87c109fa13fc6d047c19b6214246ed44978e5a283c32f8fe70f82125c27e8d11190e4fac1758ba6892f125c27e85210e06118427f8739180e31dc6a381d929051f063968a0f0cbe1f049f583571a5a14245c28c0b1a122e7c6a48af3050e17ec78147c19a2632249f594b684cb099424bc4fd26dd09969a88de0835f0c440d7830b04ca11bea1b8df884cb526c179872d08de125c32a8edb061a1cb432a8edb0892028c3e0826509fa3742132c7c10e0613f404b8c1f12b2099464a47c1812e30cc4b48e0d19561c0c132c1d904ca06042ae8541085245fc36185dd050a3fa4365d4e504cd09960ec830904660994a7487c10bba45249f3449788de125c27e85279a6630cc7068e4705161c0c3328fe719560764a3344979ba2307c68c8dfd0e06377c290945903b23f9c64a446fa85a3802186c65508920fec18684210b4d06be18581ae88bf4c9435441af8e5a50cc29384fd035e34546fd8c1b1bee3734290846108be11bc0ec8fe7192111be2f98dcd0e06306c1458739111a223c448915110421d742c5849707061ab222fc4fd1ab506be27e872d286606bc22f8c1d1b9e1c0c29084611aba11bca4181d91fce324a237cdcf0e061ce222fc56709fa199423785f30fce1aa435387e908be305438185210e6a2234447915110da20848e883830d951fa627c828b1a211f9e33294ad09e2517a27cc5f30cca1c0c29084610e6a52b444694830d52214484f446f89fa33d46a98bff0e061484a2c81d91fce31a20d7c2f30e5a50cc378949b1a3630846e9895b1bfe0a2c2308d5f0be606bc386846f0a9a05542ae85111d763fa441b884122a2209c3e3886309f240b489e4319a9b23fa20d7c72d05e650cc6ff85f31a363084145895b0de2526c0ce81af0e1a11bc15a854d03020c643f387eb22a221443ae8fe92286474419d83f907624674753825d070640da293c72d2866149c7048c311a5e376c720845d1ade0d0c2f987e9024611e440c883d255a3f9c65347e9986238cc0ec82db194d149e3f482f30e5a50cc2938a830cca28d499985f3106e45448a488630d521cdc38194791845149e396943307b2150c0b9850f1b92344c6ee87ef298619946aa85f30d52218ca56945f22a2149c8e8833d07791fa639694331c1e391461a8de11a6a392422e8d7506864ccc41f883b103611e409187e903b20b6c6564ebb83b23f9c64b4eb781a215026d2ceb709fa369275bd4351bbd3abe1d68eec9a5b0d141a18d4899473aec3a2445f88be3aba2a6c44b0886035a179c2f327aa2a2418582c50a9a0bcc9ea84fb29be34b475b82ed19451536179854d27aa4d82179c2c505e54f760ec93dd0b1131d663a91b7190950f635285aa85e70c2ca48943d05da0bcc510549185e6153454854898e2a1bbc97fc57725fd520e446888f22a220847f494bb0b115166332828b0d561cd2a1ed43d05e627caa2bd1490a421ce2a1eceb71fce0bcc64547bb8692121a24cc7bb09310bce27d82f28f4b205c3d253a385da2fda9cac2ed062228b269dc1d51a750bce18582f2926731ec8db8c6a8c3350f48d2887922a24fd463542f3a9ce52c42a682f3126627c430c87530df61cb477e856303b2515c1768cf88c3352c4a73861913e124cea7394b1272a536a179d4b10a9a1d4c17981d91266539c37d82ed1a5e159ca2c53958a064e52499c2f329ce186618893a285e7539ca58949b0a9a1cb4a7a873329f21bd44999497194e524464c948905e63b1c30c887722925104652914d9e664fb4a414619a87a327a179c6fb0c32223c179461988b621ec410861927b612645b58ca5028a4532a7cd4b129b553de2818bdca9eb52c41888caca9df0c4455854e789f6153454254bb870e125aa58ceb729bd52be1768caca8e70bb464b54678d561cdaa32c65507fd4ec627e8c329a6f34dc6575335a9ce44f284fc2590c653ee65ee82ed17e937ae9d886329a7717e46854d3986ba0fda68fc2ed17b9342e38f91531fd1328627e8a1e98bf0ad407980fd0315225627e8e2690c3427c430454d912a15349ea8a88912b153444a8a8c9873519c6164895912a15344168c2594f613f452e4895861622525fdd42f1bd522562a688951f7222542a683110fe64cd46db8d0b1b562fec71693eb295d2fee2a6866528e522562a687f30622159c396943317f622545498c5f1942309461c870308c2148439c888d22a221b41688fe90be63002650ca8f03b20a2c33286ab0e76326e2908a6c98bf2f8c64d8cb30a420a2c33294ad0d5217cc6364169806205a25fdcbfb1a7634ac68f8c5f1a72)))) (q (q (ReplayFast.packedGroup 6 0x1344635445b97ea116c37d846f03b23fa441b91491e1a34042688d2488df316c2688c5488b734142688d2885170bcc0bf84c507e61bd4162949b05160c6681384650e323d9c94b898685170a2c4938aac851711bc22d8311058a0a2c49385270632076455888270cca359c355932088df05fc262846f237e350a237c17f07e611bc22d82f3098a1bd418882c50cca11d481384650e3246fc099929717f2340c30c85f30d26188487a447582fe11bc332845b06220b14493852717f2340c69385f30e061484385446f898a0c448df8d4488b70afc1f9c17f08b60fcc237871908b611d4a1b934502fd11d638c817f098a46f46fc445b82fe1fa423a845b13a111d642984d7062228fc2f88ca1051611d427e91d1150e4544332886326f9214e18887f31266214c5d38d1690a725fc2f88c591a36076437d8fe9106e452478647e988de1c640bf84c50fd2214c9d887192689214e8de8c1e8fd31fa40bf87f308de1c64188934512b11fa60bf846f0e3213148de8a6688df05fc3f98931124e11bc42984cb26821fa2498c17f0fe60c44498895b1f72132c9d18bde92b7256c27e84cb19320bb468e495b9266256c5d3897f8fce51ca4adc56718b2346c68b8d1103b21bec2f886650a42161c41c873492672ffc689493182fe0c44162893126da149c27e8c1e9263249c18887f3058a24c427e85268fcf0a2c33287e726f924c62938e01192a34646fe8dd103b21c0c2909458924f4db40bf45a787f6169c1e28ada8def13f46b8445b89ae27321f9ca6309ae28f2186c02b12b506be0d784fd1462134452c41af835e135c2658d60835f37242688d5483072a1427e8a6682ff0c2c16283f3124e05fc0d7830d03061bdc4bf845a924f05fc0d782f3061a060c37b84dd07e6116e37a944d28c6116c9c384ff1a19116e5f48877229221e48a885671fd207645b486fb0e724ff48db8c0b0a4230221f9c73302fe4e540c1417f835e1bd4186944d03061bdc188845b12fe0fcc4998c9f10f221dc8a89149124e05fc244833b23a2260a493c2f328c2009c49885590a22471449349338bee24ca4bfc6f505e65134396897e92671bd4a268bfc88b70bcc26e8bfd130617dc64f887710f245442b38c75126646dc22d8c7897fb31ac27f8c6697d3469438f82ed27a50c365fe818306222fa41868be9273e060a4c3c17f130d0c3617689cb061a28b25fec18317d20bb45fac5f70be234025f4c1830dee27e49da831113fe4d0c4fd4b69982646dc602497fa04e119409984830e32534a0c1c1af0dea060ca26897f1299260e63f84ff194d249e65684ff19090fce179855b0ac2111c2a0418383060c4437b81af0dea0bcc396897f058a526c0b48983204e119438c8efd0266120c7b39297065a51542bf817f0d26072c4c383d507e6311c65d8e791cf639c40ec929c87e72fd41f98926930f15342b04983930606bc32f93ba930725fc5548311058a25fc2938a2b14822ab4558882713c125fe8df8183835e1bd417984e3030651344a6ca8509fe29524a1c7011c35249e65584ff1905060e16281828df331040ec8cb88c33526c396914c87e72da40ec84ff18650c666328cbf17d231cc65588271981060e0b4949b035e0bcc27184dd06221bdc37a872d0e62197c18c8ec707e60c2430c854d0306121c1a483eb07ea3b7c0c7869306fa154c2158eb88c33261c4c1896912fe250c49388271299060e26e848102fe060c2ae928707f10fce76382f309c61bd4396823319e20c1c12791a91ece317c9f691750df2089c1f944f987ea06321f9c3f31a8232ea1f9cab1267e19943368e7486331cb417981af0dea1cc432f816909c60c4426e86f70dbe119c23e815309f2063c1f980a90a2215048ee91870852514c17481ed0632311c65d8e7b1c3e0764381861886330c644fe81d913c113e618882f3035e137427186df0dd22ff40b4815308f619a42a9818107f246749bd82e91822449c17981af09c61b7c374847b07f246741748c1107620c4426e852709f253ba608c1ef0c5617425fec169061233c4a754bf998ca07645fe4bf5a196439c31790f097a715642b085351d712da660881d919052a06193837c9263111c2278f4a8c63159c318481988464b3237bc2bf035d186639c888d22a218646238bd30bca39c230cc6191fd2365431ac5e31ce9116e38194568633116c18c86191cea365471087052906510230ccd830cca3fa441c873a89f3480c6208e1b1cea13e46c54319989e39f46a28d830631149e2938e4a835f0c2c0d7430d83b21bec68541af858a06bc53184fd150106be18684fd103206bc31a8311061a1bdca5782ed0c3120661868819035e18d4188830d0dee13f462e8d3503b21bec5fc8d0a8def1bdca2692f4861b0c4431a81af1fce2fd468f81af17fe0c341769438861b06bc5ff82ed05e60c3405180a9289a1b5c36984490caa06bc64b89310df634ec5b48c1527b6469464785dd0d7e1a147a54c158caa21dc8a493c7191e07bc30a94570bae321c8ce83751a712fd67f38d1b18b22fd437d81d91a1617dc67a4bff85da32225fcc5f719f12e9e1768c928c6b06bc31a831109fa2e9c54184fd150217c427e8bf9268630d25fcc5f109fa0a2c5cf8a86974f34d46978d310cca17c48f4463594c6159c1888635182e307461085f11b1e19948d284f12831) (q (ReplayFast.packedGroup 6 0xc72060c19302f6010c06081a88dab064c36a91cc9d77022c13c825923fd3a9e13c82969d0f03ec0404e858ca2283a737c0f9056d391608b81529c83107c19780ca9c67168492a87b9109a181a67fc5a319fe0daa717ce9f06d6388600780151115386e50e819f1329370e3298dc29a8319346a04da78ada369a70bc6a71de618c2707cb51044d382632b82709c03100c21e45d78aee0dd42eb4dfd8e56193c5074df98cca16247f44df7886a0d046f0c6a722c216126efc2a90c2a37760f782289bb722347864dd3a28a120a6e8d34d0d0219026e7c8491121373621a946c87570eac38f4dc9a29222026e1c2a90c361b026d3c6110b29363e3308b1a9b170aa4a18861b0d8e1b042ca841d1ddd20e644088391dd9362630e92829ae303b420391fe9a3b215468e445f8cca1bec78688910eba117a6b3c27b26311ffe07687fe9abf12c425581ca9ab7016c95b48fb8126023c13788fa9aab17048b14d5387b6012a0d2c0fb00c606926a2c40b064a0da20e6d1e704960734320445381f615442294d438c7a1a5a6a0c56f0c8534ee07280729a73104c0df88e09a6b18b434a4d338b5a4ce2698c51116d134be03380651a5b1bac36e82e89a530aec3ab4747807e1d1c7374d278686513a691c49310d1347e4288d1d8c6608cc1384d1b8cae0a8c3604d198cb64b4c2cc4d1784fa3c8260ac64b182934560568e849a27194ca254b238e523da258ccb231631344632e933c9a1b196c9bc4d098cb23b72682c65b2891340e087815299ff084c9384cf580ba4aca665d29103d123862d688e124a533261cd804100e132fe3da876900de00140f24869a4620e3c8c688690026000c74347cf81121f3a65ec2a101ad32ee32d91ee997347b4341860d04721b02656c05706b1329e07f87aa8d0f1a1c06b4c9d84aa09d264dc9ed05de26ca64cc0a12691325e0688696992b190c3fe85da9927023c04a83fc99233c1c67383f6991f45d41184c8782a212fc5ff84bc990b1c5c0f78c8382a20ba263fc9a917b524ce32983532895020e499808298f315b463a49338de6194c30d893298ef0bb44534c758e2e07bca354c738ae20d342c94c6b83623b4a634c4fd0a12254a633c65306aa512a62fc8c509b222c262ec1ed039d3166913876492871bec4a14c4b8b961bba623c1b1031d30d638b85d6986306b418e47f38fe60c4a614c46923bd308e9c582549843015c09f497fa6a625fc7174c058e32532215fd30d057d125e24b8475980a527c23a4c138a0626ca041c0830ca61bcc8f78312825b063c0c5812d1825307e11d82fe84c708ec13140c1818204a260ec77f1812148a60dc34d08ce121a60bcc1719b613fc6654c1789f614146644c158cfa190a435c71510d5304e048803692b325646e14c0fa3be062a56dc09515b52fee3bf8c130ef12dd606882ae8107020c32986f30e622dd437986530e622fec0d680810a4648843bf8c09a42208bc12d877c97f71bcc5bfc16f0e612dd6151922482df05bc0c54adb865200da3a5c3ed13fd134e9f183d4887f0524005883485f70a8c13b40838106194c3798c0f0e61020e32986f323de2b6c32986f301061cc437185991dba015417d81b1087d0bee56d86f30ca6020c398872b0dc616542ee88670ef24f2c37284d3063606145bf8691090a0b542628b7505f62dca269cadb0de6194c39886e30b32015476e843f9d6a4afc05943ed85de271217dd1e9234a21dc8a491c505f62fec4f942fba6960bbc33689bc8107194c9e58adb10ce1a7437987310e561b8c3bc85990b2a01541f6878d257e0234269854303623ad418e8c090166479c359806b0f5e020c1ec877d0f7a1d2c0f982e3050230ac3aa82fb00ba10fa269c3ed0db61b9443384ef0f66131c26982d50d22061418e806b05c6533a609c72b23ce4ad2608c62f04810cd619a83ce92874c344a14c0988923c02602d49f13cd2ffe212837a97fb339c66b86c497f732f428a866d19492fe638b89a90ddd0b36a4382cc97ef52f45fd4bf585d22fce08d86ee97b71c644354ba7a0be1652161c24b0c8d0b0616082c3006d2b6e32986f315b52da637d8f17234926a616389a895b747543984a2d81a21a6a4d4c2c9006d114e20d8452930f28c426a8a3693071ecc398497f8a3638324adc06b0e61256628185051b4d24ce771859492631c6423682c90ddd249e8a28037025e1212429c0ad07f5209e5168ab105da27fa3f4d175044d1f9e4f8852113dd1c2e21a91388d5753c464d8a7a8cd74beca624619950e144c53c45eb80c219aa293c05706b204fc15e832c892f27f470b8a2a88eb0bc44d4446f82260454377445b85d628b21f9c5eb172e36242f78d9486331bcc77c43099d72035c050920c857f1bf470e428b8de605fa0c0c45707fd05fe3288ef882d30c2c0bf84c505e60b14a4d816905161954224944d0ac2156436985a703020c24a308cf1004e4bdc174428b82fe13141f983190516116c15f89f905da348c2688cfe88b705fc262828b237e2aa2145c17f098a0fcc18c831105160afc22d846f08ea13441768bde88eb0bb45ed446f97ee13445f9428b8ace05fc26283f306320c44162828b237e30a46018527189e312c38185f30a42199424b8735072e47cc44643198dea0b14a4d831905e5116e22d846f05da32742688c7088df0bb44ff87e71932) (ReplayFast.packedGroup 6 0x31fe14e8276982b028413b4c09850a34725acc5db05ba1bba4a5c23b266923de25087dc88df11bc01b48e18dea0ba45fa8efd02a520962808a7a8fef072c127479d8cb64ac23c2c2ed14411d2632d85948e730d3c241467598fe00da26dc6830c1a194c65c86be893310a47aa43af8bd20eba24ac49521ca102486f4495880a104c87743ef81ca086c3528ea6834f152c0d343ed8e06126439c43e384d60ac21efd3f509ae2d621dad02709ba0ece02b8482875710a434b4363855607cc199c57518290b062ef86670e02468211bc67d1d1508d60498ca68357168c71741a388264cb20bec41906fd05d630d931a825704ac10c8213040e4302095c12b03f2082c87b412ba1a607fc863412986821612089c11302f205d48144113a03e05ec85040dd81ba4022084d00f20ae05dc83340dda0c605dc82840c1a00e40048048413037e0c841c288e0813b18bc4a5409b807e3c82043c21b00ed010e01f8070807b021c0ce804302fa037476e8097062a150c0d5879f0f3a499c3a48109007a026c060809d02261dfc9128c08822703048e5410b840232fa04ec4810ac2040437a855b0836042c22a83d9013a000c39887b31d7a1d543c5848f0291042e2b086bd02161ecc3c583910701042e2b086bd05523b6c39389a3046e2622060c19d008612042b0855b08361bd43978f4a8137067402184810ac2156c20d80970dea030201ec19d008612042b0855b083611fc04b86f500d20c9c8c89165007a3e24094818a807b1bd404d803d064e067402184810ac2156c20d919108fe459402b80dd02fa0c542a181ab0f3a1d2401d809d07b20d6c2b686ef08de01a409c889b0581026e0be809b1f12226a04dc19d008612042ad856125fa122c8b28327083646440348109062a150c0be80dd03561e743a4879f104a499c043847f1dba025c37a84710252062c09584db01360414089810b03260522085c7550dde0ccc2b68fb70bee266a04dc19d012e062c97e832700d2015c06e80370216064c04d410b864e01a402b803722ca106c8c8875524364c0204dc48b0292000c085809b1e2e357c7de825d1f7504ae7d98fbf032648ba094c057022251548ef410982fa067402184810ac2156c20d80970dea2644060c12f031647847a54087833a010c76e84810ac2021c24085610ab6106c37a8f4a810f4564171806b0639010e06e8edd02fa025c6238087008611c42a18315018204ac81381ab0f3e1e140948109020a054c0b68fb0825711c42a1831501ba021c0218097188e05f40d5879f12c21e14037812b05de268c0b1c4e3237d021e0ce8edd204e05f411a856109c60eac043819d0aba15845768097188e1a4401d81a301ba0c542a181a70f3a1d240b1809a834706440c98ef91c8a3c048224163833a15742b08aed098a0cec2a181a3132a268c30186ff02c621e48a8915f13360d8c2c89087071e41f21b1cedb046f0bbc4c641638c0646949c183ec810f3b740be9027033a08d42b083ab0aba150c04383631f31021e7d48aed1f4a101403080dd010e0c54722916b1df20c2c01881050322069c3ce879b244e1d2441a8163046e0ecc04d423784ae08dc771436381ba3b740be819d046a0c542a18193034e1e743a48363013a0ece0228f9e86c73ea41b1855c8757025c623899086c70f641ef8fa705bf108491b423582fa025c62389911dba025c623902702fa150c37a82351c8a1fdc26284e30aa20b7c7a383ef1f323e847d642df9c8a4bf4216833b1f4a410483d803b0326068c4ca89a30c0612541d54235a04e4bf406e8edd012e311c0be8087062a150c37a8f9b0322069c3cf879d0f36489c3a482df1f4a00ec04e809b046a41ec8ac8fb920ed08d612b83d900b606442a8841b205a121482083351e76042c83b899705f20ed41d9874f106a06f411a824b20d50b7e18a80dd02fa150c37a8edd204e3e6c0c881a70f3a202c04b8c4705be0d8c2a8902d1f550d8e7d6915908223e9c19284f707c60ef216fc31501ba05f42a186f51dba409c7cd8191034e1e743a492270d22025c623803b013a0d8c8ac867511ee0b7c81b8153020a059247bd0471f72410a33ac191021623da1b1c0dd02fa0c542a181a70f3a1d2401d809d07b2026c1c987a310623b743488097188e409c37a85510836121435d8541066a068c4ca899720da1ccc3a1908105120d8c1b383b70cea42327d5cfab1f32123c4ca503b87260e548455037a06e0e547d684f71f4d40de84784f7210540b68138551090a11a40a94fe78b7a07ca7dcc4f7132d3e6e97e8691012e311c7cd905107260e5482b905b0aa2416416f903f1f43124c4ca42df80ca054c17182df05ce00ac00e803317ea15342c6835a9e8f06540c9904687df391401d92fd01ba0c547d08fb903521e7c4b083ef1fce0e547a34fe7a11e124c83e4fa19c8a4bf418a8fa11f7341041ca904907df2f640b691ef003a00cc1f792aa9f4303740d4879f24ce05327b3c1cb04953d2e35d831c8fef1fdc2424f479f4a41f410e806e9e4308340374f17a3e20fa235dc73107de1aec08084549e07105ca384f01871e410276fc01d1dbd3be68289055071e3e6a1f6c31d061e0fb48e089fe87db0fb41548aae9ddf1a443984ee384963e82148c27d23fa345a083d0051ffe0a4480140c1820e030276fc03306b53b760ce92e701f2))) (q (ReplayFast.packedGroup 6 0x3b43528440a0733e9c80a86a51f5603b481c842908464044805848d11d245b46a25039804640de07b902d80c6035a814c7d9200e0c847d390130a3a2b2a7d5c38f07063e347d0c7d9200d14767d08fab1f190b7e1c7841310ba4b7c1b78a052016147416f9010a047167c8038583070e3ca4a108606a03f087403a501b86360c2c7fe8ad703263cdc8e650178112221a7f2c08b2585222e0ca819320223fe420d8551094614e20d0ccbf0f4247640d08ff902e6222c045808920063fec08b8f58911720d44458763000a0d1a7edc08b011a400c80584170f4d3f660fb8ffe9f8f03b414182011f7f0e3c0d14f0387ce3c0a5dec41b00c603ec3d3874322fa025401190130d622ef422a864f0d2d3ef620584052016403404a81a49f770f9c8034fb984f6017c44587e30b5606f40e1883104ae400c33b8f1b049618b418194609f6f09647ff4fb38cee0f6431683d082b70234201815a813f027c7fc4859833a20160c981911ff23fec0c7937e87d73a8c750873085bf10141f58859100a4a4c407836b0ffe0c841ec82df200d0fae13e86a301da101433b867b0c5a1ccc1f5836b2526204c220854315693e961718ff887d73a8c750831f0642529c1f59006940b003c13e86a301da101403092af140a205c7d24fa78432167c1c686a301da10147d9836b25263e9a7d9c6a301da0e342028fb31f4f204c7d34fb3802a1a8c13e80ed1f660a4c12b859f071a101461781e520023ffc12c900319e218b47418805101e3e9a7d9c59f071a09f435180ed080a1f343e487d12526201440b8f2906de3a0c33d87ff08820c7c192851b0c5a0f6480594a720213ec68028fab81da07d41c786a3080a3ffc01f80730eda205c7d3c7ff1f4b14142204fa184fa1a8c0fa80ed044640047ff85ad1a7249541c18c2f200e1f343ec8f97852e0c5c7fe4f71a2b63e327b6c1f91ffd3806011869f0d42403412890049b3f16b4190841306e1337632d90a2814302840c74c9381ae1a1c66e841b0d85323e15586c701f608c263bd49d130f261c95d84d914b931a6252849d0ddd25ce25584b1239d259607181a084bb259412e82592035259680b825b21251b3e3678a6892bb12dc37749478b9a3d421f2ca5513d60bb450c43e19e9241ca1edc3db20fe0f8480643db87ca0f6c805494181ce25cc47449378c4e1afa49ac193091e0532497c4050a9e0e2c220492d80420dea487c53519b923f6102807691d30f6c70048e78da61b6417448e580a248aa471cf6b04e922b645690c7043a3f12456c21104263f62367d36513fd067e2818507157504ee4dc89ad033e262209ac50b0a1a367a096c2ed11f9037e23293e48047008c09686cf12ca17f44a34023804604b406f8c8e804747040968c69011e02442808023031623c2011c50101be31a43678023011e00bc015801b005a17f409d892d026a238a454c659192505ee0478091030e23c44a08f70825b31a406f812c82133db4084412d8046023c017801b005a05ec456812d11ce13fc27d88a8915b24d449784fb203a24da454c8e5203a23a20bdc5070a0240e480e895c81bf31dc1678c690d9e00ac00d88a9115a05cc09c80df02f6195464988c90bee22c2484c90f16c224220bdc6cf012622f445983b711a22d847d040df812a023c04880df1f2e42940bd9022915b31a404780910316226a454c2cf0056006c09f88ad18ee31a4367809311523e8646483330bc2233a456c2cf18d2006c015813f18ee1b3c5b088a9811e02440c388ad1d6a0c2c44d88d111463f944544f97812a023c04880df20a531de2ee8c690d9e23542fe85e718ee023c048818b059e006c015813911c62d847b888ad0616234446788a90ada08ec3a488a299270d3c6494c8f8d9e24ec2fe892c98d331a436788d50bfa22c263bc8d50d9e17c446449558cb64dca4a9cc7712aa13ec4a94c7789fe14144ae4c6999a21b3c6348956925f24d427f892e915b0bb44564bcf811e024c5e74c699f2e31a436785dd18ee033400d8c8e9f2f31a436782a918ef227c2fc88c898d317746348b230636194c5b080d30d8250c434d4c6999a21b3c4abcc7711592546634895709fe254209dc13b025a04fa7cac09501264912115c1ef0455258e06984e309be14e249fc93f0476258a367c5dd2506236206ec6cf01b93e4e7ca8fa11f2609647cb4fa184b609747e44f9f81a6126c29f4f9b811e024c1374f998dc24c722c1cfff0b06401a622c0cd188923fe949836a829f21c40a78f4c91f7243c47d823b11fd2506492897d047625027cacf951f8e097c7ed4bd58122024c5ea4ed58cb23b527a5c6590b2538c632b8a0e963b0d3c9698d0887bf17dc1ef4aeba80e2c72574caeb19b6141c5744aeb8a0213ec5754b2f965e141c7184d2b87fe0fec19d83b1232d2bc657885070a0234aa5b0c093012a2d827a3c65b242d3cee13a8f2181e602c2715c5731a112cce9cc8b330a0238aa65dc6f3197537de2f98df69e03176c3ee86409df3152c0ca81a89bd3141c6f44caf83de188261bc6f10dea13aa5ebc1bf03f6079a5dfcb6d195e07545f141d397ae30dc0e98bbe9dc707545ee4edd85de26ba76dc2ef13713af617789ba9abf135c4f44d1d8362156a1d6c3ad0b090fc61f88e9699731a1c48246ab8a6e337230cc6ab0c322a4a148c0ed05210c0615d823b0601) (q (ReplayFast.packedGroup 6 0x400c0a5878f0f22493c8b48cd720124d6c8be8b492472036434e83630c72401480588051a8a3ff47d58f3ea0d70b740e2830704aa18ec5ed91dea0bf2f2482dc2e3029a3fe275fc4b320212b5e2038ebe89630c1c56b8ea31d420b741728ced0dde171c5ff43b9860e2b5c03484250f4e03647518ea10772401407c8f8d096227668ec900089631ff414e8f6b0e2e0b742e386ee87730c1c56b84250f4e3a8c75083b920161f749c484b123be18fc8dc43b993b20c1c56b84250f4e036402e8ea31d42023420192af051a0ee48078aed0942401c7a4837906460efc01a90598c5a09521dcc05d060e024c1dc81731eb24c5c00e80330aea2fe24ecc05d1e0e2ffc78f900b0066403c7ac8173077103be245828301de276248cc013002a052448c81e4a0af1fe43fd918d2426052400881e4887f204c4079267087d41562e08f2706f5414e1c7931f0b3a168c34c86b32025414603180f901ad412617188891ff1411e1c78393201a1544807416b82e605aa2a2c54503510f361ca821d06d60f3403b41078c5a041a667c27b04fe401466790029e47026c7ff4805862e3a9a28ec36b0b3a168c800821f1e45114e3ec90070aa614748048ea301ee114c806806322ee006c7ff872720261fd48be901488a7114c8b7943325a1147678f84a125c64554276419d80c2100c04680eb033a0e0c1c59039200e403c808807b200a3f9c3f89299106a4a4c28e47f1832606447fc8ffb094639120cec0eb033a0184201808d25ca40147f387f1100a4a62821c2e320011fc6201832525260dac2ce8d45091603ac030808d1fce1fc480881950a96124c41a83bb1ff2203c41788732086391434e86a301a23fec80a869909ee1ccc29547f19fce30bc3f881931ff20b8c80089d9a61e3ffa3f8cfff1fce0184046840301d620d43e4832525260dac2ce831704160a4414b904720291476201808d0f923ffc8289009064a1fc47fe90490a3a150c9248081200e03441c189d91a891fc67d587f0a0a33c7c2ce85c1283d41267ff8403011a203c3e483250a3a49248038f49070610ea28ecfe703ea088c28e9001202a0c5c95c82970b3a411e34e8b48a07302341c690130706401c03d90051fce3eac7fe80eb080a01840ca8835207203449734fe784f209ec13e9003200240540e282231fcd40e67d58ffd0a960654192808d0706401c1c6901300f6401402880eb080a01843e4807f03ea088c28e8fff200240540df831704f6497414b83bb0b3a0d9c34e8699105e1ccc29641f783ee06fc13d840500c203b4068842908464044805808d20723ff40ca854b106a203c821838325ce401a822c3170351410e202843b25ce3d2281cc4051f5640e43fd921303c540e619287f1206f0dac2d1901296b73eac80280ed041a00fc0398763245a2d6c800902984f606fc0f14b5b9f564014076820d007e01cc3b688170ed6493c3b1922316b616746a990151f7b10a42119011201635146b2c4931f49354e802820d01da09f47d886a31ed60a4c12c900296b7100407692df2016108c80a86a305bf0b7c22049359d423a8c00f80350392071c49a81c501a203dc07d80f9200a09bc0e2900304b2403c8068ffd0a9e00d47518ea106f20dec4b985c10abe404c1078b5a926b31a41bc80d124550e461058d65200224d47de80b9018a032413c827d029a400c80a918d0ed2026c7c68391201a0e2c6a2836f2016167431e84230d360c44998493580ce1fe48b4918d0eda48cc49a814b029a3fec7fe8003016e066c048806f20223e3407b8d53034a45f4809848d20193ef66b290011f7a3e34072839301361d8c5e4814b029a004c06383689f7b3ef4202838b01da0da40078f1d1ffa354c02590129f7b40341c88e7388223ef48084391a4ae401c8f5822320260e446a291592015359613d81bf261e4c143da87b9245a46348b48763246624d40a5814d1ff63ff40098003016e066c048836900de40447d58f8d034a40326a9c7f5202a03dc2de82231e451fd667f87f5200933fe1128aca8feb03dc97390070fea3ffc5af9001044602025afc1f71b3e16b43fd921324a9204697290048feb03dc24588111ff21fd49738321200d2046249881120224b9420d9005205240323fac0f702a600748ad922b201a147411290048fe30c942058d4506d61fc480a85ad2002088c56547f189161fc440887f51ff12046245848f0926403c80885530a711fd607b91fa8fe3122c214901109263fe40a9801d22ed1c9e1908fab0046123425d900501da1a9481b8423201623a44088d528b2f039c03944bb8fb2401c19085dd01ee3eac2028fff0b06084c67f9001043e48ac00f81f3294626ea246c7d9200e0c8480a869f091a3ffa025c0f700c61c9c8038321207240147ff804b202a1a7c246c2132045012e2c18fff200e0c841b084c50bba008c7d584050932404424683690fea1fc46a9804b20160f64211914b17da165c25d8d648e4f008c07b806300a22d7c192900b0e4e108c06b472780a213142ee8361202a3e9c2cf90050e3a01fc393821f0baa2a8a5afcfab16be40542cf8f290d3e1fec4258e732083084c7ff4b5f81ee3eac2028b5f06d2122c247848d1ff2404421491fa96bf008c07b806301ae4a4c40980f71f5610142149011091a151c81f900524563ffc0fa821f2002168c0df8b5ea07f) (ReplayFast.packedGroup 6 0xd40168027050240540e0917d2022124c80485cd0c0b109c06541c18502405413c9005038220122a2c0230a3a400c06480b90bba04049818251083a105c80490152016167c1928545079a3e322a2c1c50a2d147613c8281200a4054080841d2605145e07c821f03e648ac8098051294601442c18fff043e084c4dd44bb84223ffa246c0fd17d9114e202803f074e165c3b6881701ce114c80a869f0ce5114e01f83a70b2e1d8c9118fbc82cb059428683bc8723039c77c410383ea10b411182210b7a3e348028e951ffe00fc1c89009071e165c3b1876924c2488c3d0810316b610a47fe9011032a0c5c6724103a00a1a543168f2b20064c448058d451f4a122c802806700da124c80790110f4e14e42a98102872300fc2de842d084e458c1c890070c5a0e6c2cb876324c21fbc79590032622402c1ed840306460efa1c8c4270d290abe80383212045079e10f8223200a3e9c80940f783ce012c7fe819300c603ec07b9001055e1ed43dc918d0fca0534245849320222ef42a8841b22de14fc80a8ccf0d3a1ccc7c842af837e03ec031925311264054801841d0f4d03de0258ffd032603dc10f8223200a404c0748317004606948088493029a499c3cf854481ef03ec0258ffd032631148f5922b034a401c00f9011064207cc249859d01ed079e0258ffd032607d410981f9041631148099001200a01ec07c922b200e39cc00f832103e61674076900d034a404424980f7a5b20532076d2ed05ca3a8c75082dd0dde01ec80383211ce603e40258ffd188a064c031819d0706402c1b587f9231a053480d84931cde0abc808842102b1012e246804a80db123c1c8404b80da404c8008acb03ea145c025900f0fb2114c80880ed2012421c8bb9003004200e47ff85830386335ca34859d094e25ec7fc87b10f52077c12c9093200903b6025900f08a640443ec90070a2e40040369013004603dc03185a3070e0c84208836b2526204c0f38ff917da329c211900d201612ec80280ed0d4a23a20f3d001159607d403690130b46012c80787d9200e0e1c1908453202210441b587fb24261fe48c681e700222822025c06d2026145c025900d0046018c653404b8a2e01b4809802301ee018c02588292011145e3ec806d2026400480a8acb03ea401c28e8605201e0e7428b4605a02a1474803806d202640042d08acb03ea3ffc2c1851724aa0e643dc900d109a155c302871b25a11476803806d202640042d08acb03ea03dc34e869f0d4240348028fff0b0649543dc9169109a182480784530aae4044403841520120e1c190851c8c130e7438e86088a2f3ffc2c18e3280db145c03690088d7f00848ba406d8fea40542469001159608947ff900500da10740fb900c891b03dc6a7922b1a9e03dc03182231ffe404c01186bf01ae4024246841d201a1c9c7d0448d891a46048064d4f80c6006c0288fff200e353c0fa821f0446401480986bf20120c84393900d194e405435090229a9f007c0f98d4f202617042de90090fea40526a7c01f03e601448038fff0bba1afc2c18213294640241c38b908d7f018c07b802301ae10648068427202a1a7c20f900b0bba1afc36287d9200e0fe47a483991a9d1afe03180f70046035c21384190bba0c6c10f92f30d7e39ba5aecb5d0299145e28b806ca127018c28881451d463a84972901300463d5418d866925e2403410f84bb2012109ca058ac0a11f3c1c8055087884e420e07b8cff80c61e9a036c0f700c601b228bc5172002088c2e08f268a2f107c20c84250802018c07b9081202a145c67f90048a2f0a0c7ff81bf00be402c0469011201a07fc07686a30fb2401c7a481e30f621ee4617880b102e4a64779851722f5420697c8427005e035a83fc0230b461684804882920293eee7dd8454a0fb1504808507b801600349454ebf81164ae47ff48758d464d5a303d1751f190f460c98fa48383022c2e6900900c216f480980d901a203340e08f8d01f603dc828900d1ffa401420286a504f2096410785ab052606543e89011102e1fc4497900e838307042e690090b7a404c2ce80d901a200fc1ca821500e63a4c3b187650ed6402c93086070f52493c802827904b23cac0ef82930c5a160c3528329201a0f9c1e84607820240343038405081240242e690148c0f03f47fe8101201a2f24911859d0116181c804885d002621d406282e3239a3fe25f9c11917e521d643a8fa48c0f03f47fe8101201a0364068803f00b6022c2e685c1202a404c14083a710ea20d42cb8ff9032a3afc2ce87630ed648b44259077200217342e09015202608541d3869f0c0e2dbc2c15077838209fc0fd81e4a0d704048068403080a101c204900b2012404480a832f096651a217ac2f500e5201607c8f8d007e03f47fe8101201a03640c98805200241dc201840520d6402c80481f31c8207d4245806f0e46053283bc0d901f23e3407e8ffd100a40040c9803f01a23a8c750907b201241dc0f981f500de1d8c5e4814d05ba0b9424594d0a0f703f47fe80f91f1a064c045805b0202403406c80d1071e21a42498043091640443b1876d106a205c140901516921d0c34e92410a7d41de01a80d106f541ae7518ea108061014203900b201240444b98e40900b064c13f91d886c73a8c750811d17b6041401980310122122c0338ea31d4217140f981f520d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30e188869a817f02e40828033004a00ac0189001050609ec13f9015200a400c05f80d720a23e3406182f9060e3fec295824f02b23ffc797901117a2402c9358c591e9914ae800827f2006030c18380330056009400e82cb017e0a0c80a80311d463a8431d852b202227242369363096a0482295d00104fe400c14190150c7a402c31680c3060e3fec17c827b200a00ac05f80251eaa3ff4667900d0192031408280330a9613dc7a68799051a20cc1e18529064a122ca3490088187400413d9005005602fc8288f8d004a3d547fe80d7199e403413f90030506405406480b9006600c47518ea104aa092c31d82a106260b245ed874318d21a24808811b0c0a3fe46919008817f00948008ccf201a09fc801827b200a0a0c80a80b9020a00c47518ea10852404429580bf24320c4c12a82c91ffa0c5431d854b17ea0b9c36a8ff8817f0a0c80a84232016109c8048325085240440128ccf201a09fc801827b200a032406180bf020a0be41838ffb09ee3d343ca879925260a3477990071ffe06fc3a7803f1f1a01ec81c90368a570a0c80a84232016109c8048325085240440128ccf201a09fc80180c9018a030c05f810500621ccc346825505f20c1c7ff8ffb037e13dc7a687950f321d3c419803f0a563e342a5909e999f0a0c80a841d199d147628e827f200131a639f863b0ddd1d6624585470a96403c7fe84a7009640247c6838f1a89149621181c98c722f420e3d0e51d463a844b99011038e0724634900f038a00d400f837b202a400c140808b01ce034420f900b0c9218bc2928f8d044648aa292c5470812016c1d28d79120a36346c98d6f088214943ac50e5806a0df20adc5a1050608240f287b9102e1f940ad50df80ba017c8218ff8a1b31024209840f201a4024805809504a1432e343830f056d08fe7fe80d9200a064c10b8317062205ac8e6918d0ed23c8a0b5c193020a000c79b816b047d004e01f81f501ce08848098023074e436403993030ec603f4155829d24462f241718ff921be004c86588050d32400c18887fca1bf3ff40c991cca1b3109c2299008a19716742e6885d2011431e0738ea31d423324803832d00e20e3c1d383a52012404c80792ed0b8231a41be4d3b840234ea0b0c42720a2006c0118161202524be01190128183039c8009009037e494c3dc881700963ff4060892f0d461a7c802807b202542960809262a143012c7c69001040a40042ce804b1f1a0e4c2098bbd188b49547ff4bbd8f7248b48b4876306d6001c03a4751871e039c20980610502022c3a8819b033206547fc8ffb1ffa2d54048848d177a07d40d190010442304680984531ffd2ef67518ea125e11d461c780e708260184140808b106a1d8c3a84b55862a039c18d8ffd032a48741c84b538482108480592df22d21db41c7894581ce1d460218ffe89570a04608424181ce16742558f8d071e1d4480082211ed647d40f982b31ffe400c2148421037a095c01f901520160a0431782410f7e258410880728ea316742d686bf96924052255c04b044a3ff4622819d201610848284385866240240258ffd083603ec1c2900f0fe2154422b84ab0d7a3ffc802820b00963ff435e900501d21ac480a827d08263ffc34e80fb00c2018c3d39003011609642d544aba026018c20d84aa870b106c1c2901300c612ae07d851e870b03ec20d8063070a40141128c4501ad0e167ff80fb08360cc4804838523d607d41119001177a012c7fe81bf00c6494c61787cd087f3e441dcc7a720050e161989009200e0e141428fff01f6106c031820b07721e9c111900304de09645a943b981822ef2198c3b9004210fc809915b004205848028fe700963ff4074832f201602341939007066200cc750900d07f20f6c20184ab201e153c1cb843b128a203c41a819303223fe47fd8b552792477a255cfe700963ff40748f1f0fe216ec2e0901520021a8c02f8835062e07fc3a8443f87720cbc1939007087e40341fc83db073228ba21fc3b901f61afa1dcc42500963ff45ff837909161284259900f1ff20ee480085cd0b824054809802316ba10fc255900c887f102421f4b5d84fa4292255d013004603ec981443f83260174073854f0d3e0e8c21f8440877310941bc84b31ff212ac2458bff1d463a84850900d16ba039c1dc90130b76221480a82830f9e3fec79ac3051e690ee65ae90a1201a10940258ffd004607f41dc827b214b414480243b997fe16742128379091612cc7fc819301ce3f943e7900307723fea5aed0a1201a012c7fe842506f212cc7fc819309162ffc2ce80c90812405497c901316ba07f60fe8ffea14310941bc84b301de2ef65de901481df012c7fe8ff9032603ba7d0d2f92025039e07380eb1f41427e0258ffca127081492d50878822402420a840d20474054805832f25f1406e0e582549f7b03a40728fa19ffa012c7c64f9184f209647a74f1d81ca026a77cd00722ca402274ac4ed201d39be2e081f29c6700fc7ff4219843240126a7c4bb1f1933968c7814c909b404447b900a9053124c1b74807882a088c10f9013200a09f435080e9062e48a492782968feb33d478e808b001e400c1b8859d1ed51f665ed83788e4f2dbc803467380d2147e01180d682b70a0c1048401084a106420f867b2022403480583a701ce056c28f84408c1307148018fff0916) (q (ReplayFast.packedGroup 6 0x93c80481c9202a103c0b2802b004a01b406b80d905c6400408b8ffb002600cc065859d051a41f2127c1c9202a0b8c80085ad07a907260b2802b004a01b406b80d905c6400402f81171ff6022408d8119002600cc7518ea1039218b425a900b0a3a0b9c1f186ef0c76400c0a881c311261ec46178c3f10164a64121815f049d14767508ea30232046c0e484b5201616742e483d5201112d631c82e70ddd07260e4806d023604640198ea31d421a6c2ce85c920120f545e8900a87ab0594015802500da035c06c82e32002045c7fd80130816405c0c88ffd00963cfc7d5925b1f190a360448199110d07260b2802b004a01b406b80d905c6400402f81171ff6022408d81190026041401980311d463a84399873f0e861bbc80881990392402c20684f707761f8c9578797105e484c1468f4d0a5e0be4245824f04aa224c801424f8c5a15d41e18605064a40220b2c02b00da0b8c8008fd9200a4144074406d85c640047b6806c81d308147c6406d85c64004074806d2006100402f81171ff60224009816520121094808819924990596127900d05c64004074806d2006100402f81171ff60224009810507aa405421484232022402c0cc84f7064a0eec9578797051a05921eac1c30802045c7fd8013003a494c2d687b91fca45a40cc851d20220c94210900a849f03a40369003080203441719001022e3fec009802b08322df420d9009202a40442d681991fc903a61719001022e3fec07383cd201a405420c841b082e4024808900b0b5a13dc0748f8d01ca038c8028ffd063619a48078393214235b2074cffb01ce403420b900b0836404427b8419202a012c7fe80e9200a093c85285d4849f4004073900d083240242d68a7e80db10041719001022e3fec009806d033206448088ffd0852109420d804b202a40248068f8d0b5a3eac849406d88020344171900100be045c7fd8089002600747518ea107761f8c94c92af0f2e484c4189293051a01b480a84b5083e108420b9009202240342d6851d002a0c84929900703ea3f64802824f0c5a3a0c33b90130d3a01ec15b8b551f19093e0198031049e453c1ea451d81a2217430344b5822e3fec044801308020b8c800805f07761e5c957828d00da405494c929301a2041400e8031201612d412a82f91e9a4044212841b201240342d692df0c0d12d6805901508020224009805f255e0a3494c92930fc620c43168ed9096a13dc80884250836402480685ad064a19dc1b58435077d12d62008033003a0f0c1e0832307b20d6c803406d8802041401884270852108c8049011201613dc7a6832500d908261018209200a41447c643e39d463a841f1901108221034804900b0c0a14944ae43e39d463a8428e9009080a40341f1840b20150f8e1f1844d089e529c8a5867f0dde12d429f451d896618121f1c6950d3218e439e86ee879b009401580d901ce03de06b841d2019030e08c811700661054204841320224034804919f101902fe2e385cf0ddd01b61e182f920b1010e10f80fb200a4034352838d147d004e02190150f2a402406180bf019204140158ea31d420b24009859d0b7a1714344868b0a56404c5ed811b1ff215048088a091d1a1e4480591690c7a20a4801838d0a3a4032009c2c9008640543ca9009018618b405f80c9017200cc00e8025005600c47518ea103e607d4009900504f2400c31d863d05c60b94377900b1ff2451408f83251ff603b47c682231ffe4c6c824806d0f12403c40580f706ba0efc7a4900c81db38cc4854013843e08847ff8f8d2026004c2a2900c80871e5480480c3017e032405c80310cc20a0413e9003200a010c805832501da07cc10f82211f1a404c2cf83cc81db3a2c0f7864b0ca20f8c185824a8087030c14090030c7e09f480286610f2a402405f80c9018a02e408280311d463a8416482e305ca1bbc7fc811f1ff624742ce81ef0ba2010c7c690a501da4032021ce89239a401c8c691590ed240347ff838f008524760f981f5043e3ffc7c687d9807e242a3cac0c3017e3a8c750879520161e643ec90148f3300cc2e6863905921e623ecc7952016107c0618281200618fc0198ea31d420b243ec4795818602fc06280b9020a00c41d882c905c61e547fc8c4b202a0a0413e9003200a092c3288fff0c823a2c97681f30a2e07d47c6803f123a4732625cff900661734302846d06c604823cccbdb0c091e5617c80bf018a04141718ff90f2a3e348e68789244e1e642138425202a40441408f4d200627261838ffa8f3302fc019802b16ba40542e6837a8f2b02fc17182c9006600ac3ca900d0a3a10648018307024211b41bc4795818a02fc1718ff9020a47348c6876905ca0b240198795202a173466b4795817e09f48028e33218d030e05f80c3202a0a04801827d200a33c413583ea8e9f1e540a440c3820a030c20e84270852108c80690092022402c165874f1ff2124c5048795a31e35123a7c2e3017d0b2e1c790391f19030e05f80c9017200cc00e8025005600c47518ea101ae030c12a900304f240148288f8d029e16742de85c50b9a404c8048bf905c60f3410e811f1ff2001c4858ffa829f1a5415581f2818700ac01280bf006600747518ea10596053c061852b8b8a312a0a7c03305f202fc082811b023e11b47fc8bd11ff6402c061859d0b9a40240a789c92021) (ReplayFast.packedGroup 6 0x1b47fc80130392064c7fe804b05190d8e002900900e240042d6811b20220f340f5806d1ff2004c012802b1fb207240c98ffd00963a3c7c68fc7201907ae08d9011079a0014804806d1ff2123c807848b00e2400408d90110026009401581eb03263ff402583e31f1a4054747900d1f5608140d141eb80da3fe42458013020a12340389001000a40240368ff900ba004c2d68363253230bc0f54363800a402403890010b5a198408d901100660094015808b011a2334801900b08422f4406b8eb70c7e4e320a5c07f1f1901c608d901102423fec0368ff9004a00ac03890150852035c3a183631d6d01c603883d5023640441e68005201201b47fc8105087a3e34434838f1ffa12d42ce836f0ff246340a544b5887a3e340029009004a00ac01881f303ea3ec41108c111ea901c61ea811b20220f340368ff9002604140388f8d00963ff40c9843d091b40541738ee4887b04847fd811f000a4024019801d004a00ac0188ea31d42079c0f98bf90b72404c28b8fa7200901c6002900900da3fe4247900f09160f5408d9011079a004c08280711dca064c7fe8553087a034429d811b2022154c93b443d89160014804806d1ff2123c80783e3202a04847fd811f023a009401580311d463a847aa8f65200a3ec43a08fa703e61bbc2dc901287c710a43a18f6480e30014804838f02364044019808d0002402c0388421079e1db429c83d9102e150c21d43d5823640441e68005201201b47fc802500564034747841b1ffa035c0c980fb1f1a0f54245848f25ba403a1eac005201201b47fc8013020a1d6c2f5808d0712402c8ac9006879b009401580d901ce035c20d900c82370f54800806d1ff2066c0029009092604847fd811f023a004c0828ea31d42046c3ad808b011a400c8058307266218fc17286ee8237001480480311f7a0f3408d9005202a167c2ce9013044207ca1eac00520120f5480a85ad00da3fe40cd84930026041408d907b0eb50f560368ff9033600148048493002604141e6875b05cf00c4045808d2006402c173863d04a90eee2d68fd903910b9e09089c8849f066c8ec41c99d3e38841b841218392093c80a8121200201b47fc8197002600ac1e682e720a247647c642e7849e40540368ff9032e0224002900900ba004c200842308521074957900b202240348b4832509260b2c1b441c9a00a04848008005201201b47fc80250056072420084051ce6035c79f8f8d10be3ff20e4d0051f7a0722127c0052012048480085ad02360014804841300da3fe40cb8013011201743f19213024240042d681eb83d605260df8ffe82430014804806d1ff20414012802b0062052409080d901ce3ef4806900526061eac11c81f3082e405480882212016404c2cf8e8c824302240368ff9032e004c02e815502420eec8c6810523990486002900900da3fe4012802b0802104c2088405202a40448068ca70472035c16480fb02423e34236823f1d6d05260aa8005201201b4012802b02920b24090846d03921004209841101ae405480887431d6d07260368ff9032e022400981051dc905262ce811b800a40240368ff9020a009401580d901ce035c806841b082e4044746900a822f1064806410b8d3a1a8c35f40bf8082039c4a0843d20160f642604005800a1094808806d1ff210040cd8419201a039c0828013083e402c0468ee4800b0074002900d1ee2045c802803306f211b4245837b00da3fe4082811b094240440cd8149231a3ef42ce806d1ff2004c7518ea10216400405f85cd023a40547fd84150f9d046e08b90051f7a00cc1bd859d06f2004c807811b231a1da408590010b82404c1d48086822f0014806802b04a10016019837b0b3a0de400980e703924044250900f06623e34127811b074a40143c7918d022e484c3b4900100e200140f5424f80660de40e490110942403c009811b0f1e463490983a50ed204640b290008393039c019837b0b3a0de4236848b00da3fe400981051d463a840cd84070eb6022483d8ffb2002047405f41199f7a332404390071aaa404a08bc02b00623a8c75081192606094486c8117201905961008d3b029f00140f1411b80da3fe4082848b029504660368ff900260414019802500563a8c75080d704a2414406c80fd201a3e347fe8193239a3b948c6808900021da47fd8071023a047c1d388852025045e2019015201617343cc814e8187109420f901109ee402a036c1171ff600cc03682e72012030c0cc8b452021030e015802500da035c0618ffd1e7e072480a848d200a1a8c204816501b20b8c80081171ff6022408d8fb88187072480a80c30231046e173900900da00cc5bc4119822e3fec0c8806d05ce40240198b7905c6400402f81171ff60224009802b004a01b406b80d90fc620c41739009049e402c0e4901502ca046c08c80331d463a847f2900317a218b431f86770dde380425b90130b7e032a173c1c9202a0594015802500da035c06c82e32002045c7fd8089002616b420982e71ffa0644443424f839240540b2802b004a01b406b80d905c6400408b8ffb0026103c12790090b5a0b9c7fe8191202d0b9e06c804b1e7e0a367d581a31f19093e036803306f2093c39981c9202a103c015802500da035c06c82e32002017c08b8ffb01120464009848b233e40440cc84f7077620bc297424f82a2))) (q (ReplayFast.packedGroup 6 0x7d4254849f1d76072c80143cf80963ff40ce900b087a401c194840500c212347f380e7096a003c5028835202a203c211843b07b20f3a246c04b1ffa00142a5854f091912d60258ffd062e001420284b525262e6c1b444b581ce1e7c0d4443d880a3f9c00283830642054c7ff848b06d21fec909930f20850a3620283831241079e0f3804b1ffa0674805840525ca0204924807f07d640140689007003e00843fd929304fa1a8c1c181f31062204c3ff859d1f650856804804b1ffa0a3480085ad1ffe495461787cd04290a360f3828d0f9a4a4c1f5c405249201fc803801f07060c840f9859d06d50a36025828c8597012c7fe8405084610a48059011033a40e42a5903f202507de80490011ffe06fc0fb90151f8e494c7c68c2f00961f34146cffd042b0c5c68b41f784f60a14211900b08524044165808d01ce10040fb8f8d007e2d6c6ad81c7832a3ff20a5d0150846402c214901105960c94046806101ce10040e2900304f2046494c92931aca0da2085d0050d4a3ef4213841f202a402c08581c51ffe400c1078f3c8217107c805808d084a404421390151f7a00140f981f50232042c7c6804b1ffa201c7d2410b874e042a08cc19b1f49042e02d808d04fa100443a8d5b1e9200e4193918680e702fc808840701ce3ffc01f810b084e107c80a900b0232404c1d382150d3e01cc4a087630eda401c5e48817064e11042a3900f06fa122c2538ff90336053208cc221038e39ba05fc425017e042e21e8499029624ba05fcf1f201e0e942128ea31d42401414680cb091612cc4b98ff902321d8c3b68bc9102e07cc0fa814d018e0fac0859013017e3554803428d806a0a340fa81f2851b0c9c8038041065e402c78f900f074a1094073828d00e5126621e930282d7400c802827901160f447de82e31ff249fc18b8f2308021d8c3b48bc90f4247340a681a902d6122c2a18519062214fc808448fa00a0c5c10b83d11f7a00141718ff923f2493c24790031e461d8c3b48bc90f4222244b292e11ff5123e7c88ffe887b3ffc21e901304423dac80188051f4910f621e8fa4891b403c8b59010887b0364080900d074e3ffc10a80770ec62f24402888920063fec7b581c5053a3c6a1f5c5dd098a1c74172872514810f562478fa4879b09ec4b08c2f02c90d8e1938fbd207e110480986a325f24052173d00700820e94100810b1282423a146c76d102e1d8c3f7840322c6401c7a4804112820c8c3ff83bf0d3a34d480a423f87260e7c77c40ef81de40020f5c56f0b31068e01f827d1f7a068c03990010ec6019c9308f2b0771041e2de91f481770a3480290130d62107421680bb1e7e03ec7c68107200209ec7de8cd91ffd041e2de8699047e3e9205dd0050d62107408382e701ae024c80181eb200216f434c869522e202ea173d00f00c601a47c69009072622ba0f5c1ff201e3ef4449922d05ce1d8c18b8ffd009607aa173c1ff04f63ef461787cd1f6e0a3a0f5cf8d00ee0e7c1c990072012068619392f8820f1ac420e845708aa40142a8855720223ff48438195062e041c80081a10b3a0b9c34a81eb01ad0b9e0318065013f027c7c64107a00a3ef403385bd23ea1e9c34a81f5020d068618b8fbd00be09ec0ff8ebf0342400c67f8f8c851b404c358841d1d463a84080828d0b3a42942de85bb1f1a4004804845508ae0b9c80785510aae40447fe908701c63a2419ac6bb200d0b9e102839324be401c1f3900b08160c941b591690eda38cc03a428da026107408086b50d623a8c750814708a907ae5b0904d09c618820a5c22123e902ee5b08620817300145cd40b780463ef480280e7201a09448048395017602e47fc80b70926404411c8067043a40042d18bbd03d102de7fc80231f7a4014073900d04a240241ca80bb016e02e40a590110472106c03390010412168c48c905706d5052e7fc80231f7a4014073900d04a240241ca80bb0296047c41480670b4640020a5c3950ff245a48c6876d1412000c80f412186363ff208fc0d901ce40340118fbd200a1eac80a825101ae402420b80c9064a402a08ec31b2365046e3288276820b477c7fd40e982a63fe2064c3951e5101b608087aa80273e3405d80c7019201b40098071800a00b400d802f012a008c8059013081640242dd924680db019c4ec40139f1a004c80090a71f1a051420085510a9a3aa48078b490b9a172c2de90092076102c2478a3320160cd425f40138176031c06491d8800b3a8c750802b004a00cc002900902423fec08e811f0026100420984110816101480a9011201640345e883cf0c721bbc39e854d1569004e0908ffb00da3fe40098105004a00ac08d901103d603a480a82e70852035c038900d1e7e1ddc7fe92db200901c608d901101d2405417383cd03d601b47fc8013020a01c47fe81930eb501c6002900900e240047d5802b004a03a480a811b20221264802814b00963e346b385a3202616745a486af07d5052e074901500e2400408d9011004a00ac0fa814b1ffa012c24c8f8d040240120a5c11b20220f340f58005201201b47fc801d10d2052a074c11b20220f340f581211ff60014804806d1ff200740128363200a1ddc806828d03ea03a47fe88690ece3e32074c28d00e2400402580e8851b046c808802502423fec1b190050eee4034002900900e240042d683cd03d6) (q (ReplayFast.packedGroup 6 0x45b4439419da002030402e90150016404c01180630406035c20e81f7201903de06090090016404c0b090010b46017480a802300c6017c80286a501ed017e060900900ba4054021800b2026008c0258ffd00c601b421e900d01ae402c0738405071a10a4192901106d6152c949881300be10ea0b0c04300963ff47b581f307a2400c00f8fff2456022c060900900c2002c80980d901f203ec802900d04f2096410784052879030602180c1033a3ffc0b081a520010586005901300ba40540b090051ffe083c0d48813185e40a20d4c19d0016404c02e901502c2401406080fb201a1a947de842703520dea0cec00b2026017480a8161200a16742e6900104f6080c0ce87cd185e05240f241a9864e0cbc803900b073223a20cec05d202a0584802800b20261734800820304f6030407d900d0d4a0672060c05d202a109c0059013004640b202ecfff0016404c02e859f20121684800859d008603040d2c93503e503060059013008601742ce859f20121684060900081df096414940c1a4563c9c496405d81824034005901300ba402402180e9a3d6401c1c3804323d6002c8098fff0b06084c5c894a31725030602e90090016404c7d3900501f21a7c02188e51ffe084c157405d8086002c809805d01a2106420f900d20160304472900707f23d24a51858307323532060c05d0016404c060804303fa3c9c80040c180963ff42129011083240342a58043018215745e040c1883e402c20c900d01a2010c005901311ca160c1fc8f4929462e8a02fc8e51e910176005901300ba086402e800b2026008c07c930303fa400202ec00b2026008c02e900100be401407c930280bf017480080c12022002c80986a1050a1984021802300963ff40d2900d0d8a0f4486f840900bd030600590130d420a1401186610086012c7fe8063082a065406b80fb21be4034362805f92220c5c148405d8016404c0118b5d00ba4014350819d0f9a30bc622405d8016404c01190508087002c80980230086401402e80e7201a094402190050016404c0119051201207d402190051ffe087c800800b2026008c031805d01ce403403690150b4249543dc9169000a105c20d900b20223d8c438848b01d1017602190051ffe087c80081bf01f207d400590130046018c828840100ba333c141900d202a058421e907f2012402c1c6832524d20daa02ec00b2026008c021900520a2100410f900103ea012c7fe806300ba40540368161085240348049011071a168c0ca8e2e80bb002c8098023008640148288401043e400402f8fff03ea012c7fe85a124aa30bc02e9299032a404420d87f1084a4034060900e80bb404c80085a10cc20234466900b083e1752021c00b2026008c0318043201a03ec11e8043201a03ec00590130046018c02e87ab202901768048043201a07d400590130d421694157404383ea012c7fe805d20020c5c0d58ff9032603bc021900881df002c80986a51f7a012c7fe80ef03521e7c3d19267249e3a9c14c900304ae071478d90491ff503be0258ffd0a9603ba021c05d2002012c7fe81ab1ff2064c18b8fbd0016404c0118063071a3e9c80a81e70a9640448be80431da6285a0f3c38d080a06a43d2903e8357410c02ec00b20261a940fa804b1ffa001413d805d1ff212340b69009033a1f4440b9259201e0e8c4398d3d202106767de804b1f2d05b613d8405071a168c81f8813252630bc5bb405d84f63ef40fa800b2026012c7fe819300ba4024202838d035501760258ffd032609ec02f800b20261a947de81f500ba05b480792850806101c426416d80ba012c7fe819304f6017c00590130d4a3ef41d18ad701df0cc4808405d811a402c0258ffd032609ec3ee8f070916167483d400b80963ff40ce8ff900ba064c077900d01ce05b40fa8225044640148008fff1fce0c5c98787b5185e484c8c687a10f9a473425a8297001610c43f1416d83ce40540b6900925f2008403f416d8096001410a80891ff6063c0b6421580963ff40ce8ff901de40340738385200a3f9c202819300ba4a649498215135e0fac7ec9000842b03bc80683832492401a0f3c385200a10fc80480ef201a079c8008fd9042910fe077900d08120e148028fe701ce012c7fe819d1ff2064c02e8317066240442a584b50f3620d400586d4870b03e404040ef9022177405d9015033a3fe40258ffd01f60e1480884151ffe064c02e80631f7a3f9c21f80ef044640049878c2f1fb64a62077c5dd017640540ce80fb24560084406905501dd10fe7f38fbd0bba02ec80a819d1ff2012c7fe8385202210540c9900922b6124c0288cf5200e367c80082230fe906762ee83cf0916067480680bb1ffe405421f900f094e4b9474385a520124014111900716be400221fc19d201a03ec1c2901109523ffc0258ffd00c615242608419214a401410584b50f46493c21f44c180963ff41e7819d201a0e1480885490bba02ec80a84150952122c804915b00a2401c92b87f90f4212d48529004896b3ef482244a980963ff40ca8385202106760258ffd10b20674408443d884641421e7c00502a506762468fe700963ff40ce9009062e3ff4073842d000a054c25384b32022157c20388c3117e47da0cec04b1ffa06748058005087a401c031805115b6101403080e71d463a8418b83cf0716403c92481531ffe) (ReplayFast.packedGroup 6 0x405408690010506045c08f82b31ffe07d401f81bf01f6079404e922d1ffa1d8c1a3411f864a0c847dd900a822f453c22a410d8072009c05d901500da404c033822123ea4c0c3d38f95012a400c805862f11a1041e1f3845481f734e47ff409d80163e341c984570aae403a013c06d2012012c8068027201602748018093260640040058f8d25be45a43b6838f01ce23f204ec233004e402c804800b1f1a40341c7806d0072404c07d900104424bb408393030c92027480a40fb8096002c7c692df0ff6484c021c20512f5009e804900d00163e341c780e700da0254981900101f6009c025800b1f1a0adc0fa80431ffd009e036809526064004804804b021a405406b8027022e400c31e88df1a85045e202800b1f1a0e3c073827f212503ee03680952606400480690090072404c0058f8d0d6603ec80a410d80163e3407dc283040a002c7c680e71f7d01b60058f8d097601b205cc00b1a9d01b6025900900163e3405c900d00da108c80592df22d21db4060ce33016d01b6200900900163e3402580b9201a039c1c7887d1d2200e40368ea31d42405492990010182402c21090110ea2400c91d8730818340240058f8d0172403401c90131d463a841d8842b198a2d4a05cc039009601b420080d501a6404c0058f8d01761af411c8417202a0acc808900b1c661af405c90011ffe495497480c081730c9405c83710ff2463408c905a8173124c05c40c184ae3a8c92a81bf0f62077c61f85810c5612ac507826b200501b606a80d32026002c7c681f504423ffc800803f00da405492a87b9245a45a43b180b7201a08e420b9011201621c47b180b981723fe205bc38f0b2d01b60058f8d01764034073838f0085012e01c901300163e340259001016e07d47ff803f022e40242d685af0b5201b480a80bb0d663a04806825701ce0e3c20282410182165c80887630eca488c91687ef0f520774168811f0846402c04683251a8a1d1c24884930f021b4442a810d112603ea08fc5ad202a16747518ea11d4a1a5208bc0392026167408b900d0d7a106461e916502fa115c78383fd09c24b2208bc00b1f1a00e480980b71ffe00fc0fa804b2002167407381170802109420f84272022402c80a8283023e401c193837d02920e9480784a7049e3fe20a4c08d01ce002c7c680051d463a842cb8d5b0ec6066c0cc92231ff23fec25b84af0eb2129c8ef8305090a492c37783d90b1a0d5a08fc42d07360f6c4a083230b2e198c3b187ef077d045e2ce805e80db00e40259001016e01b480682a9062a002c7c690131ffe00fc0fa838f0482165c80887690f420e4409040fb8c6613dc1e140f7a4b23fe205bc0b71d463a8497740e9874a151c6268596816f012c800859d0072404c05b86b30d7a405480682830b5a402486c800b1f1a016c02f8f07084a402c808808d16a902de159803900964004036900d04ae1674809800b1f1a18942c080b720120e3c7ff80c183f606fc01f859703be1eb43b540b780721674025900100da4034783805f084a02dc2139014816f40448058403011a002c7c6805b05062d5202fc06900be035a036c59d017640542d690090832094402fc02f06f5012e2ce8039202608847b5804b201a1af415982750cb61892025c59d0072404c1108f6b2006012c80a91f500be40240058f8d25da0e3c3a89011048210845ab900b0c5e002c7c68fff044208445ca404b844247d406980670d662fbc86588e30ca21a4a01cc00b1f1a008c01c859d2082012c800806709323ffc02f90090b3e405403680c080bf002c7c68073022d012e01c80230b42168c80a94d7201100e601c800b1f1a01a48048395129200e4034806700ca17747cc940880872f5c01f82f48073002c7c6821d0086405401180390096400201cc05f008640540119303080200e480480e9201a105c20d8545201640440058f8d011a0e5408c80b7252903a607380e91ffd00e62008005084a0dcc1bb901101ee00e40f8918681ef002c7c6802304a240341d3869f01ce165c3b5876d1096205c30584410e36150c2a38e9480bf008c0058f8d00be400424c8fff01ee03a4804825100e6403207bc00b1f1a02de17180b681d3002c7c6803f1d26402c20b80c188a6403202fc043202a008c025c0d70506008c0058f8d0802012c02e900904a2403434f814902b501761ca925a8097002c7c68ccb023d010e011800b1f1a01b480680d70846402c213900925be45a43b683a71289002e07b859d0096002c02f9004801703dc2ce80c12012010c005901300ba03a4806405d809603dc2ce80c12012017480a800b2026008c0318405071a035c21182cb2016204c19288fe809705848008fa502c24004005901301f2401407d900d018240241c6840501b203dc2ce806100963ff40318005032605b481f8813101e4a4c1b5828d06de003c1929007106a402c028860915b505b602e901501f640340258ffd0a86152c853901082c30304804800b202603ec806838d080a03e480280d901a203dc2ce802300963ff4104827b033a05b207bc0c12012002c809802300963ff40b090010b4603dc06880d901f203ec1049005201a05b413d8405071a067624690211c5d03de06090090016404c0b090010b46017480a802300963ff403180f7033a4014036843d201a035c8058405071a10a4192901106d6)))) (q (q (ReplayFast.packedGroup 6 0x3e3425384b3201e40441d285471e0e0f34805881308760d8c7a440118086403402f805d201201a40138039200209ec0058f8d04023ef403890030022401c020839b010e356a008c0712006017c02e900900d2009c01c900104f6002c7c68fbd00b60c9c0089299010f0234805841f0f4d0046038900300ba402403487a7185e010c806805f00ba40240058f8d004e00e480082011f7a109c20f901520161a8c046801106fa16747dc401180163e3402d80271f7a017c01c900104f60174804841f2016023476b9227040210948088f610f92010c8068427202a1a8c14b831500e2400c043873306260be418381e31ff600440618166810f122c0138039200209ec7de800b1f1a016c02f805d2012107c805808d255e1f9441982010086403421390150d4616ac12b8425202201c48018ea31d423d6c33c900f0c5a127425287f680e3017c01380392002002c7c682011f7a2fc2036c0410736165a021c04300ba402403484190a3e02ea021c05d20121064034800b1f1a009c01c900104021e9c801804311d62022021c05d20121064038859d06f60c7c021900b202a01a43d390030c5e01b4809805f1d463a841df83d90d6e1152039c1931ff901c6021900b202a0174804841900d201c43d390030c5e00e480081c300be009c13d800b1f1a0804002897b0f621ee461f880b0fca090c33b82f90d3a11541ec83c102be0412038c05d2012106402f8069004e00e4800827b00163e341008fbd00e23f941dc4071804e00e4800827b1f7a010c805808d00163e3402d805f00ba4024100859d22ca401c0208f2480db017480484190ce5010e02e9009065e106402f806900163e340138039200208047de87a720062034783859d008625ec75f9007245a01043b18d3b073e403c25388f71ff2066c808405f80da017c806406d80da404402e900900d210242019015201602548be405f80ba40240348071202a103c02f407180da404402e900900d201c48be406d80ba40240348407081a403402fd26d20150176002805d018e01b202ec0392002017c806807500163e34013820104f607a491687630f721f948b480731f7a017405d901524b60e4c807800500de001c44583711ffa122c0a98ff90336404420d85551eca1a74399867a80e70014036c06d173601ca03ac5ad00e901ce0368065010e102c039900a810f017c80680270072400413d800b1f1a08047de81c9077601d62d180bb202901ce02f926d201901b601380392002002c04f405f86c2009c01c900104f6002c7c682011f7a3f1c0fb838f080a405492d859d0b46404c02f90030126035c0328ff900da225c02d92991ab630bc0a7405f807240040058f8d004e080413d84051f7a0e3c92d85a3202616747e3901506c207dc0e1805f00da3fe45f68091012a3fec8058199064a40443a1869b079a18b43df88090486057c1e1406d9d463a840cd9011235a2d2202fc0392002070c045840500163e34013827b04023ef402d92148087041c1998f028073019c013800b1f1a00e4806926d2016017c80482170085017e01c900d00ce106406b802f0046404c2e08ce6808700e48068067004e010c808841b0f4e035c801802301764054317805f004602ec80a841b004e002c7c68457208e068c7ff405fa0063ef434e82d91ffd010e01c900d004e002c7c68043072a02ec80a811904fa3ef40058f8d00b63a743b18f228087102c0468039201a019c0138fbd00163e3402180bb202a09f408c8e331ab5010e19280271f7a002c7c6802301ae107480a80c922d21db4043403980ce009c142800b1f1a00e4809802304360e9c06b8043021640247d390150852108c808900b02323e94249874f1a8a000c8b4876d016d010e0058f8d20260e9c01386a5043610b414280432012173436281ef172d010e2ce840100163e341d380270d4a086c7de8fa7202a10a4211868b2022402c96f87fb2526493c409903f10e6150c7fe81bb062a0fbc14c900304ae33c201cc02700163e3401c9009008616742de901500be085c00580c11f19017e351840500163e341c78fbd0ec61db4911881705bd010e01c9009004e0a140058f8d1ffe00fc10680b70ed6493c6a9804303e6052c8fa40438072402401382851ffe002c7c6820d007e02dc3b5924f1aa640547de81030d3a012c0219002809709e4077404380ce009c142800b1f1a1e9c2478b5b1ff900e60138fbd00163e3400285c1017e3ffc808803f041a101c01c901504fa1a8c0748119201e3c1c805808d24fe03da01cc5c1084e017a013c00b1f1a401401c9013004e010c806804b20021704039404b80163e341028fff00864034802802700d2012c0058f8d00da1d8c916907724aa400c80a84270f4d01b60058f8d01ce49aa021d005004e01a402580392026002c7c68ea31d4202ec35e8419202a1e9c22b90030502027480081c3008607d40f28fff245a00fc3b183471ffa155c8078075073e0cd2021c0392026009c20c809d200201b403487a72006070c35e80bb202a012c158825700861ec461f84ab20163c1c2db8f388087002c0218f8c813b08842e091f480db00e480986bd004e10647508ea3022e02ec80a80690f4e400c140804b0566070c0058f8d03ea07947ff922d007e1d8c1a38120804f012c01c901300163e347518ea1201201b401380bb0d7a) (q (ReplayFast.packedGroup 6 0x7c09c41058aca1c1436841038e1e14d4347874481f703ec0818ba2808f015c9d5835c808b025c12e909104be425a01dc03b008a011c7e54103971603ec19f8b9081f72e245c540f7933a298409289f681df03c405a40ed8cca18ca074c21f03e5039e0c580530311032611d9492818f04549ce40c589a20d9ca0b91c6818703c402980b0818333b41be40bf92fe398205dc1d91071028610388ac800f001c73380a10bee17b473240a19cce028473640b9915a08140fc8fd2816f1b4c36d914e814316047338634813f00d4125409d8d96161a04dc46508ce31d2045c72b1e11021e32b82a30d8d01de1a8848680eb197413b40738066008409c4071812a108406b406f8a26388a036ce070a3638a202fce2d1c16392202ec2ef13f5016e37991728097177c2b28de080870aec0ec830104764ca40bc82d68083119439c40398cc617a435340278cb6166200ac29b0639004e575850b1bd1004601b91450f75003ea1d8eb0801b1974429400b8cb6369a003cd811dea360c6ca40058d261a6421186468007193c7454001801a400400180011ff20044002900303823ffa002c00d200202e40008ff900163e34003801101b200140e2800f01da3fea007cf5901423c6a006c0070006001413f9003001a3fec0c78f58801b00047fc80110172002c7c680d901d9001e008800b1f1a03f48028007041a3ffa003c003002203f4802827d202a09ec80080c500023fe40039009001a1d8c82f848b07aa124c80783e3202100360088f3f00163e3407e9005000e40241c780d900ed001e001827d202a09ec80080c500220364068800b1f1a3a8c75085cd05ba0b94a68848b1e46417c3b140038006003480480c700023fe400880d901a203340058f8d000e4004007840908064054805832f0f0608247d0400f80023fe4008800b1f1a403479f81011ffa217c8024007801a402406380011ff2004406c800b1f1a3ffc007900d1e7e04047fe9005041a026c003816b0ec63cdc5e4814d0916004c4a3901480270034804841509624042007c00d2012002c7c684070812404480a85cd017d00360008ff9001610142098411201a405400990108007002c7c684bb00023fe40138073004e00343b5924f0ec649840008ff9033640440cb8ffb001e400400a8003200a004479f8fff0072400c0e283071e36046c998403980220364795804b0c5a1a743518f2f2029009e0079001002a00047fc801101b2002c7c6805b24f900567518ea1011602248018ffb038a0c1c78d8ea52661003e7b68fff037e25ac7ff800b1f1a00fc7b6801101b201ba006c01100023fe40c98ffd1e7e066c80880d900163e346648077200e3eac1d2900915da403a001c0011ff2004407e8ffd0326040480680d901a2002c7c6805b106a3c943b18003008201dc3ad9007071e122c5b79008800f4734391809a8003009c003922d00220004080900d079e0364068800b1f1a3a8c750871905c6400400781f5054e0a74449801520060b140068283202a205418886ef20a612bc804400d85c64004003922d001e07d44499003002200041538015004e03f47fe80d900163e3402d81e3001a20d40c889c8801f0b8c800800b1f1a08140074027802241ac000400f85c64004003922d1126400c0078315002a0f3c008800101fa3ff41838ef7030e125c270813a802b0b8c80080071056004400080fd1ffa040480683cf091603640058f8d1ffe336483580c50506405418987430e6640442a5852c801f0b8c8008007245a224c80183cf0e32004400080fd1ffa0404806800b1f1a3a8c75089ad05420c2c1258f67037a127c0f1900f018a05c2003d0430ec6002c7c6820500220004080900d079e03640058f8d1592403c2539009071e01da000c3cf00024024253900f200a0b8c800827b00163e34100801101b2003c1d2900d000e08fc3d0859d197d003e1e78001201212cc80884a7201e002c7c6900505c6400400880d9079a1e7c4098007201a101c2a3843b08820d8c81f8f490d46408c8094007879e000480484b32022129c8079005002203fc7fe81950a9212d2000d00505c6400413d800b1f1a08041e7848b00021d8c911922d000e003c03a81e5002a0db2007c3cf091600043b19223000e4014171900104f6002c7c68201245a40342028369002a078a003c0010ec64014171900104f60f3c245800b1f1a0e3c1c9900d201e01d4251800f202100060058f8d200a0b8c8008201079e122c00880d900024044251900f072601da000c27b00163e341008011082200040ca8ffd1e7e3eac05b8165000e33ac3dc4001802203640058f8d00b6072403a900d071e2b1400080b6801f1044911801101b2002c7c6805b06de0dc41c7800f1e7e071c41a4011800a01748048011004e1094808819b1ff2054c008805d2012009c212901103363fe41bb805e804f01748048069004e00e4800800b1f1a08040218763245a224c1dc404380e2010c806805d2012002c7c6802700724004100806d0e4d01c6021900d00ba4024034800b1f1a009c01c900104023ef43d3900300e216744bd922d0ec6021c2538ac9201d021e02e900900d200447fc81971ff6024406b40718022010c806805d2012002c7c680270072400402f8ff903364044250900f22c60b9a02fc043201a017c02e9009007240040138fbd0016) (ReplayFast.packedGroup 6 0x114e17589ae887f15d464a443d946213f451a443b8de2453a202c4051fd1105632e80ad04e9104e3ae8c090d510a1e2f281d5050e10162028840882300644878ea9272d0ede1db8f04841b14342808d4882af1bd404541058dde035600c8156819f19641ff40698692120a033c31b25e101969c185fd2919018e080930280532fcc0a940258aea194432487fd0e110066106929f25120834270928908260834378891b019e009400c806300ce138c45780650aa204fc39088a5117200a445a843f08ba226416a82d3141e2cfc21e8c47050a025c13680b30566228432c915504ce231c46587c70209019e031820d01aa45c42a04063841a1c3403140658e1a0832031d289041a019c031802500321c848de84e3027e22bc45288b9116a00a40328069113a11047d682d51fa101a6106841300d2019c031822722aa187414d9281118e22840ec90e080cb0834452841300d2019c03280630822089c30e829b118e22840ec8d26882349e446d8521117500a6106891b005200641ae8591141d0ebe2b583ae841b083421d8412841b104c10684110362105437a88d708de246c06a84c5091e338435d85608823230446b846f08261044154828511a622bc95085fd09b21ab4432887b234a0c3c46d4415882a22d221dc30f1a5e114a20ac4fd1175083620a841300d2019c032830f041a34bc38c8453098a12fa20ac4150032009466881390826019c032830f041a34bc22984c5090a10ea229c41300ce104423782a900d2114c38b85db186a19842ee93068823104444e44918aca4f5a247c8af09a222e2246c1b7063911be208806700c6089c44e443f80d2018c951907920e60e247d44411882207d448d806700c60284815843e88a7235c46988db2702232a220c211040a431221fc73100ce0194473441188220814939443d8826246c0678019188e4af45e6443b9172132c45a4431a2a6176203ac0ad00e9105e32d8a0e8827104c93d87130fe51056479850112d1104e45288ab08260bb446b4413a53e1c340328067041a4a0c69792c106260ba415c88af22e2177494484e109c649e430e86171196231c45c88b508ba1c142b2834307591046031927303f207fe0ff8fc8881f198c353440d8aca177c2c2405780ae52fa021c837108219bc3e387d70085102e32c834f25a9074e0e98bbe88131a7c352910e880f1bd42638f80880b1f1c13143f1813200021f7c35d06b2196495843eb8a063762157ce5d09f6391a0cdc19b092633941574089811249ba1f1c8ef11e2199447a43d9a28a121a1eacc050ce90d1e108834681fb03f418d82b483d719440f543d18a0a0f3e286899887770eec68043cd955a0f0e51483c185da27ea1dfc44f0d850eee6ca82ed18e10ee69b48e5686030c0458985071b7d0ed6049917c8757384472743958a2a144c6b44393a70a3aaca49439180c6013c237438d83aa075c5f543878a1a142457c4371a7be142ca114125934204944fd436fa25e1a84883436d8202115a0b3c2cd148105960b3816486d7112436383fb01e60da61fd87cb07ed04a62f1856502510d8e123857d18b90cd639c86e91a110cce26684610a26208a198c247065f15f40e742c38e220c9c161837a86471a2474543218ed23c7218fc9a9006e15f477e4317853e503c15880f504ed0c1e4f28a12860b299c4d1812513f90606055835103010c06282850d16690bee8a48f5685f3199408642df85be288a17aca2913820bac4fd42e788921b1a172c5b905d10b7e4dd82eb13e90b6654d82d793ea0bb451142cb8dc21b6437386ed20350b0e29b8f40857f25fc72541618e0205820f3c11703cd053e2ef814e8563194ca0642af882220a214cc7032835037e37a80de852f194c6c542938c9637420b4c58102d1082636b82088523489460e428d8e860eaa141c08f0ee509f63958e8484e70a8c704426b8e2a175a12fc7331285087e38d821e81870614061425d8c9a310a12cc7110d5508de3258236849b11941da42358e5603fc40c824d12361eac0118f7501223bec394915d1f0e13dc39692211ea6023c397823504e608bc49f8f4481eb03d41f84251a20a149a127c2c917e9090e32582c28483194c9f0423f8e5a2fea11ec95711b1087e37d82be835f06bc0c1421d8cb64f6210dc2c727d9086632a934e842b35846ba851b1ad5084e3ee92fd07f5083e0788e96841b1b7c98a42098dba1bac37180c0840f04cc09792fe84071984a3b4201850a07f621686ac83f7200c8a041f78cae472a0f3c1ab05e507961538c3083c7195c17d41df8cce11620eec56d075617420e4c1f1039d071e32e91ca838b15b468441c3870606720e0c5210f6d06fe039835a835719748f741a9a5964e0a0d2c6f51719068e23380730f7506762b285e30b6105e605285a682e3196c14d827082db183c941416b8b0e40bc090416782ce39d43368e7882cf19943338e7082cb39dc73e86631cf505862b5866d0b65057ea18931b0d35056e30d8748829f15949b88dcf24690536332858923a1052e34c86408097199c02541498cd6132452e40478902011a022c04504ba406209dc0570902441409f412185760b5a08fd2eb05d1046e21086408233199c08641178c9e47ba08ac64d03d502e60ec91510fa61b342c340a1814202e2086c75f0e75042e099848128f9041e039857f2356))) (q (ReplayFast.packedGroup 6 0x4c6c2b081dd0ab91ad66ab89ae8cf719ec2fe8b8688173d2c20586dd0dd61b8c37486f31a06047a355cd3f196d1a0e2ff805c8c0b0d2c30241dd95da077233dcb810bfe3402226c56d06aa04da09ad3a713d903de1f6813501ed0b6e280850d1b5d04d62ee86530b2a1b8c8e540f78e360fb404186530bba04d418b83ed01ee1c6c0419431089a0b6a09ac71b07da020c07b85dd0d061aac33d81348d571bcc17382a323aa2e32341c71b07da020ca188683026b0e1c30185ed026a2b0a341c3ed01ee1c6c0419431089b1bcc2ee808b06d50b6e1c390250bda511215ec6f30e5615bc49840f787da194c07b844d02631774a248023057a459c2ca82db0ae204c4656444d87da03dc22686ab258a0fb433d80f7089a1aac34146af8e32321a355c653004617741548dc30d8e10744768518889b0fb433d86ab0d6a11342ee86b70dd21abc08784848d5f0fb432986ae8d6f194c2ca444d8ca6177463986f300461a7c90b851d08991ad62ee83ed0d56194c35286f30e361ac663b89828d5719ec38d84ef09da0fb432985dd0d560544357469f8dd61a7a357c0230bba166c2ca83550a8511369c7844c8d571bcc2cd859508f61b8c37586dd023d1a8617185968d1f4b14341c5ed0ce727dc1768a2481ef0fb42ee8653174e0fb432985dd0d5619ec347871b01061a0c35086af059a04f429d867301ee17b496246af8bba008c154844506bd1aae33d85ee8d4b49242cd45ef8d4a17bc3018a3a8d4b26bc2f689bc8d430d3c78587388d3f1b74226468f8e361a0c1f6808307da010458c4687804617742cd834b0a2d1a0e38d83ed0ca61774277834f0b261b8c32991ca8b071bcc4c140879a36160c043444d85d251240f94445889a111406b467ba8620fb21b5c5d30caa4f141b546798bba195401182590abe035c22686c68cef46ac4984249853e092233ac99b0a164fba2f0c01d01650fb61f685e1152a17b451c46738c3242222f0c5e10bee28ea1d5c3ab1c4d17e62848de2839b073432243ed87da33442fc466b8a0614245d0466995e62daa2fcc6470bee17e44d746479d7a27d231fc06b052118f60278486826f1bd42598544826304dc09846398dd2081c24245d589fa140c66d45d38caa4fe21adc24d06b50ece1d9848487db0fb42ee81ef288e0fb42e9863903de177415e87f30d0647b46c285d48953135c254463b849a13741adc35b19c1174e1f685d30c761fcc31c463b8bba0aa46ee45d383de1c5c2ee868323da15de2e985d50aee2d3a31cc71b294217dc16b45f18a1650121f6c3ed0be217dc51f46359c8a062218fc72b063d0fb654c85fd147104c60988036828b148423082e9028a0fb2319c50b09fa2c92316c68f01ad187e28285031b39182e27d8bb28c132bd45734607849e53aa302c51d07a9171e28e86ee8aa311ac2a844a583660a9c18e420d841a171c57d4387894a0e1a173c65505cd17ae26e8ce08b9f085428a85211ac503b611d80ec8b8b0a6c70793728b23164405685ae88271994209457d83623e242be8d1c8b4b1a2c06b44998d1648f420f8e8a850f0c3c18885c5087a12642f58a390c0a173c143845388a6285a1ecc2eb13d10a1e8df8ead2506137c30983d90b4a280c30486070a0e2b34580828715fd18265c78507156d0f66383867f0c96309c1ec93f08c0f30046bb82871af1181624c861f0b89114e22989e88bd710f42d585c48bcb0ab48dd45c5861e17122ebc72903ed173e394843d03ee12620bcc53502f11716a5085c5087a3ab44c845cd854e035a2e5c837109e18ca2e4c6ed11c1171e27f8af6893312642e2c5011469126624c89908b7f16fc28685071a9516fe57e850515ed0a7614e80d68b6b16f42da88e08b6f03440da45af890a11a42d445ad81aa19222d4d1df03191646242848908d2119c8ef85a889330c3c18884988a8f0adc13744ab8a3e12aa100c2011f39126650b8a3f087a164451c8a030a8e0aec2d782eb105a26bc51989cd22aa076451d849908c228d22d1c1d91399151e2a385ad0b4516be2d6843d0dea1ca48a78a370a0a28ba2d6c591087a16ae27191708b53015c1ad45a599f613ec67c45a3a91e31b22d0c22d176e08a22cfc27104ea03cc15b4597845a08a40288bb68b23151ca50409b8dd2026a2c4ccaf0461151e756843c8a7303cc05a4387870e351a1ecc53901a22dd42a3401980320f621dac01907690f5600c83d4863f006418f42078032081a2c1c019194d15f600c8f128abf00649fb410b8032042a038c01900e1031e00c80c68aaf0064761455580324bfa2a8c0192911153e00c8bb48a9b00648404549803249b2008c0190021151e00c8c928a8b00645fc454380323b1226dc01909b514de00c8dd28a5f006465c452d803232f2295c0190d0d149e00c89268a4b0064651451f8032153228ec01913510c2600c83088a3300649ff451780323b5227bc0190f4d132e00c8f5482b300640ac44c980323a6a260c0191d7112fe00c8e988977006475444b7803245f211cc019047112d600c91ae81af006406b4037803200da259c019228912c64288844868b0d1451744ab80322f4a08bc1ab022e05a2254c4fd0a123522252c50b0a122bda24ec0190e26328a24cc5650e0a3aba249c1d902d5123e32e919488df19548ca417980324074224865502b21b0c33f81790d0d) (q (ReplayFast.packedGroup 6 0x1432143a7a23244541d38fe0810f3dcc04347cf980608ec66347cb8f4e299a3e4c2170422081486045cf9f9a3f3c1c18fca872b0fe458242158b9e08541ca8d7e8f5336343d447bf89ce46fa3ddc2910e611ee608082b28f6b0e3c89844598cca1162266ca91099a29da351c65923950dbe1b79137221a1a8c89647b181a2464c77f406f8cca198c70e405f80de017a3d6c6eb06711eae28584fd132d12c61d784b101911ea69b58d968f4f142c27e8b2c8f4b10cc6e3405f9c2a397c290805e80df382c037805e8f270d9c3c947a3851a2d623d0cd871b251e7e565831c8abf157c15847998a86147477e45f991520d3c2fc47979b5214045834179889205e42ae45b78b6e36bc27d8dba8f2b0b6c587479193d613fc4f8476da84e2b4238ec76d0a1a1c723c7c78f15c613f4570478f8a1614046444789957a13f455d4631a2a221448e894c70c61143e5d0850d157d0ef628787ef07791e0e55f85011761155679985550a891e0680d84148eef18e419b40c58dfe031239ec73d0a12140c6de439389ae0e4a207c43910fe1d742074159979e056460a80d68d571aac6eb88948ee71424606476f97ba140c5f1407b90ce01ec13b476d95be13fc571476b819a0ad2062c56b01891d9e2b383ac8ecb0bcc66a47638ec6134452384ff14d51d8e51784ff14691d7e2f2898c8eb72c7c2808e028eb3291c2688a2e8ea3265426889908e9f27b426a89f28e8f15b406f4743a146166a3a0c08116a24a6ca6e473f826604bc2a14201840201d239ecda10a0a3792092c12514c91cee21c840e87bb46241ee840e8e734fcc4c646798cc6455a2f2c50113e1070e33c8b088073198c0e18038862f186c18b41a78caa1792075c0eb034d145e0988516868f1124a32403f807e0d1a181c65b289504c62b8813085970c0c165473388ce1eea2f6c72f0ede09d2085c47d021503162f680c48e4f510c66e4569a4223d9a0d3c195034d0ebe38283ae867b0cf42b485848e4710d48a1471d8a0231ea388c65d014a31fa384ca510a1a267a383c6e7239510262048b108def0d0c1a08a448dc32d4413b447f8dde0cb423f8cac8db3134450e46d5950613ec54746d3934a140454346d1a6ea396a365d14711351ad659784fb0a022ce2350c4fb117917561af86a1240e08ec2ea46a18d4208ec66984fb19a91aae6eb8de28d4351746f2468f94d2142c4d244098a0214346d8436f88120dba341c18504dd19ee5448507133518ce3198a5e8cd719ac5d58505173919e627d8b0a8c3f266c2868a4c8bff107434b43ab9c0a0eaa2fcc6e9292a150a036c06d0a2a4d7a2f8c61f0bf236e22d7c489175a16ba2f7d4ab2951179e51085031435136e28385051571067e26d819f175516de27f85051c51163e1a7940e862f195c18b455b8de6194c8ca808286b7409c039835a8a67165ca51452f8a5e2c4c27f8b2a8a5f14342808db287df15b41f7425d8046177412e43cf89b20f3c52544db8a16140c55f43ed84ee0eee5a8823081ef135c52f405199a203dc028830f0d1d0d7ea799474859f0ce428e425d86be035a098c34b1e95014607b813107da177438981ef00a20974a51413199a204c212ec56d24ea0c9ca3541318bfe03dc59183ec80a304c41f680f70e52014412e84650de6008c2ee855a84d717c4a088ae080a304c4028825d84d6334412e413187da0b3c13580f70ca619e4297813127d101461f682cf0bba0142167c5ef04d603dc1f6802309b633445b342c38dd6047a135c26b01ee0b0c18783ba85870b0c1f685e706aa008c07b8729069a147477e858f0bba19ec12cc259191e035a161c3ed0cf61ad413582cf01ee179c3418905061e14cc161831126b630842978695083a477c9ad85dd0d0e1a8477486e90e921574a6085b68a5f008c2ee82590a5e0d7e2af844f06bd1a0e13586ab0d051afe23686ae8d0f196434346ab81ee19ec33c8d988bcf0fb433d80f7061e09ac68983bb859e0bb41dd85e70bfa33f233dc5ef04d703dc39483ed0de6008c2ee826b08ca156e10d94a3089b0d3422643ef869e3d2a135c3ed0bba156c028c1ef04d6528c1f780510459180e37986592329156e1f6802301ee136c17682ef061e19ea12ec6d30bce31ba07bc6030d7e17f42f386ab0ab60fb42ee80f7069a31e451d40f787da03dc2ad86bf0bce17f43018a3b0bba097401187170ada07bca3b8c7524ea325c1b980d68d7f03dc35f80f707da1774365802304ba1aac3268c730e5651242268aa08d971b5407b86ca8d571aac36c85fd14611aae36c86d10dc217f42f386aa8da31b6436a86d08db31b642f680f7147d1b6636c86e101ee2a82370c3ed0bba09742ad856f0c061c5c0f79275064e31d236cc0f70daa1b6437085ed01ee1bda370c0f709fa38ea36ccdf30bda357236ac55b01ee0fb42ee871704c307bca3b826124e91b4e65b85ed18e11b3614d8b3e8c070fb407b855b0c061b34368c5fd22391b362ad83ed01ee180c365caa10d7f17b451f46bb9b962a3a35bc6b71bce14146d146b78a0652ca35ac5dd26351a0e34185e70bfa3564355c4fd1ad91a0e34185ed29c635ea341c3eb1ca50eee38d83bb0bda1aaa301c7190bba07bca3b927506ee369c32686968bff1a0c35a455b99a21adc30185ff01ee31c417786b68473156c11c85608d6f03dc35a41dda946) (ReplayFast.packedGroup 6 0x1c6c062865b05360a8c15087430c523a5c6828193918209d2062c30f0632064c024828500a21c6c403831919a24c2c462821f018a064e02482a919a2136c024831b2616012415682a90102194c29c86f3011b1cc437185230eea00f42cc404986320c5466886f3060215b4a188717117a0ddc12b865b001609c413b80271f36029c433832b19760d34998851d28a216bc228808d0186238412a877f0ef21dec34881bd122e09ec024408d8e2e1674470877f0ef21e343ba877b0f5e02340c98403166116be39881b10afa095409d8c2b03110cae6cd835906564f2412a4377863222f418088b9167e0bcca18856d0de61c6c3fd85af0e861cbc8f3831d039206b44a982f301ae14dc276846506ee2d941cf45af86021fec18c88bd11722cfc1798953089914de2d781330a6d1136924856d047e11348f381c88e9f1d3c33540df8e2e034464b85db06f24afc06f42458e5a091409b48cb8aba158426e8eb6917b0c3c6688319060250c402887fb0e9614bc38e934326951fee3088ddc8f3f157424d856083930b1c0e44301861e0c641808b3f00a24ea46db93590b6d0c0618c871b0602083e32d8277009a09c41859331044e22f432d8271041e1fec12a4301861e0c6402888cb0f3e22d443f875d06024cbc58b8665077e1a9a465c8b906323344462821f0f3e0312463c50d14ad0316062852e8f3f22e432982970f3e08fc8e544db991a0bbc26d48bb88ca3b841d988ba918b409c126846509ba22ee03986af027122e618c871b1176231445c8051061e1adc39e934312b12316187808291830c2c12a48bd8c52341412a48bb91722c1234fc69f0b2922e659f930a916b46948ed8aa48e9f0bbc2f744d59936135476d874e915f357c26b8edc80bb01744e0420f84ee083c18e48ada93227ca455cc390a0a13ec60548a5853601e2450c0270e7e34623cbc65b0ae6150c0538c9c8f2b19fc6a045bf8d8615842acc1b30a9d102614d800b0cb61bcc39891950e5608363498078818b08342ac84090f2a1e5c33180c48ab3143427f8065164e198c59443cf879e16fa20ec41d0852156218cc64d0631167e7b5859e913b09543f2447f8c524a6c1c0847e8cfb192c33e41058e5604120cdc3890335130e32884c2913308ec2e545478126023c0668546912f00b4017857e912b03bc9898560912715d478045cb8b963fa2346c68d01ad143e2828503180d136e26d850e91172e942868ac6899f26e426789b4910f13ec55e47898f1214042858ba8910b147c1fd487d9676141c72648759b8a141472646d186ce1b423fcc1ed0009192627d8a1e897b192428684ff165910ce56e85011865031e01b80c7021e12f21dfc4330ff10aae15583be895312a44c941138226226a04fc0d5013e00da439c33b0bb121c631085a090d729f4280899a90d31c4c39480d50dde23840f684b290bf1bf437f8a708b6715942d9485d8852052a387c6a7087f10b431840038c9e1c3c34480030fba10fa42cc9d50a02262a40bc64f102d215e27d8a84877f28b41df485589060ecc48f46438412190a429d0991f6a0e2484d424395522ab43328ab0839b3c1c0e6803504850d1651883451471213e2628ce102cd06d60da8560909b47442ec8a9e90974f0c1fe4835a3be375240acaa30cce2ac2368c5650b623c3c2c343b99016140c1dc9369102a1b42405c80b26ce37c2419d235101f373c44047ad8dda1eb22bdc57b013f027c40742438af6090a405cdff1bea37ea036c06d10151f9679d8270886f44ec21b45fd80a247a22fbc5f70fc9051e39581468bef17f42fb8a989063268c417c50115091a8635088c4905314042838daa839b335c78381cc90472a6c9aa8a88902f1cac8e548158cce3942002c24b0009192658a85011b69107e20f86488f571eac4c941df8e02077a409c165234d20460b29134901f0f24624480d9a163c4454f406d80da38fc2898e1c901701b472a48099696140472342bf878a0ce205fc97f017e0afc2898e248fdb1fb44eb4807a65e0c049048b9f162d201613782770ca2406a401c18506391ffe32780048597194416544c39772130a3dac39906d91d5689487b51fed12362468211040a430a246cfcf03f23f5a22ac0cd0919106e4c48501136d064e0c8819307d2049c3aa43a98d261e841f991368747106c22a439d95320d0c532439981a20aca1cbc85715b20e5c1cc83a9073a0e8c7ef47f79676140471a44c38e5615d42a84177896e1b0a089c0dd1f1e0e240898001098605dc82747a38c961b1a2a8c86b0aa200da38ad06f20e60e2483c43e19f463ea21edc3db07c241c2261d0610712418a1d3c72b0aea037a1d2c7f713850e7e38a87a309850e5e1cc83a5073e0e5c7f743a59fc60e9488b43a1938613644dc4399874e0e841cc839b1fe50e867f583a1225910de6ca8d51086e35f233ec67d087d1fee3298cb48ff328fc5178437146d1fde4df89c1268627123fac53b08661864895443388662a3c21a8a4a8c871f743214087810e3ad23f9c7dd1ea23b623f8ca370fdf13ec51a47e5955a17cc54d47e394ee2a142908ab0899b18949414167899a059a3ebc0cd05650b2e18e80c3059609ba3e9c9b90f5313ec4db47a18f521e82219c4330872294a3e8c30f0d2d133616684cc8b5b19449b9454988aa10742a480d30b59190e7a88648800b))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2a1a2c6f70689013614d84a5061601342c48226809b0a6c02691750b5a09bc00f825486b713741ad44038eda142456743dda2924dc216dc2db133906fe24283b3037e120a134c72b04d10f0601986be80cf488403341c98af20722034c46700d101f68f8807c874b0d3c20543a38cae10420cbc7170b69042e097810a804b00947454089832e02221bbc6f1080d057e30d815e84db09b4906430197ce4eb2078ceb5232603c427b42f38e5615d409b8e8b0796035a15ac6f502fd04ae7b58623025503be98980ef119602d2132c66722ad083e29c9313016a1b143d18a2c83bb334401381dd041e002c23a420f83ba009c668871b092e03e6a1886110ff607bc11680f9056907760138cd10e360ddc1ee81dd0ab60f9411e86730786228437e820f258a0914331826500c909169cf89f883bb0f741bb802719a2014438d849707ca08f433986fd074a077408a92c507860bcc161871f00ca21fc33188490eba091451342f387ba009c66881dd0e360f942f582f18a0a0bf20eec71b06ee0f740138cd1092e08f41d28051258a083c0ee826586020e8c16141dda58a0cec33986fd0e360f9438f887f100221243ae82f1048a07742018264848b0bb41e08245075e27e2178c6730dfa1c7c43c88510e3608f41f283a305e613fc3a993a90a0a305c0648e2c841f334401383dd258a0cec38d8377092e08f41d2867300a21cac1788269104e0b0c8d288772292083c44083c0841f4b1416191a510fe1d7440086730e360f94132820f08071c2c9d243a58ca6020c6338d130c3651243898259069a149c1d284ec87bb009c668871b026a0f3e28483e4877b1c640a8846d299d0e9648785250976157a1d1c34d06aa119426e86af07450c961ee856b276e16c419284f107790e8e1a691d50f31099662d826518a90dde0138cd106571c6c18cd2430a1a0f92180ccd1258a136417ec78513e50bc638987290de604542b78355069a147443484690ddd0b0e26886d905da27ba0eec1dd1a4a3484683867919ed09d689f82ed291504b613a82f1025909d649582ef1201014e029889c84d32d8408a82bd02dd070e41481c284cb318c62b870b18c1091653a89d30e46291a107cd251a42373468341dda68227e206fd48b05de133a062c6e90e7e121a059c6e90dc60b0a024d34b13f1009e1878049098a0c6438d80c50166020c06f81dd0cb60a6c3a18c7719760d541a68027011e09a4293803104c9077602484c5018a02cc38d808301be0c6402886f305e6479c4c38c5f059a213c38c8ee106aa0d34097851d0a4e05bc2a181c928fe1cbc2ca822108fd037e8d883011a3902ce06280df05421c6c151829b0cb61d0c74b83190de602cc398872d004d037e02480df079d05be1aa834d0f31039e54094510855037e05980c50092131418c8cd101be0aa40ee88bb0ec5037e02484c501be1ee418d856081bf0e146688539009213143798653286222ec3a891e50eb202642918730818b0124262831919a2031406f80e70cb609dc0b782cd10063b820b7c65b04e2024c4508cbb0de616ba073c049098a1c6c59f8c5f059a213c7708355069a04bc3cc823f249207948ba40df818a0c6438d80e70cb609c413b820f2562024c2b6943100161c9c7a3834d1d2e091428e933101bd039e0628049098a0c6466880e718be0b340b787fb117505be18584651176113424140e799a20124062831906161d8c813824d0bd6231409c802b0ff61132062c0490e3602cc59f8c76816712a4024c30f018a012418c871b0106039c0b784510166196c14d82a119761d0c4728355069a009c04782690a3a0994018852709da054413a8747077e1eba13ac6290d3d09963cb80370e92072431440278536196c3a182a111ca09d40138629184502ce38d80c5010605bc07380490632014417980b303ba22d443c88511b6e4ea42db8c170cda15ac7bd88aa83bb1c5c0ee411f803a04cc2d440b385e6020c3eb811f01e62eb4059801f02664b3c29b411f81060e643eb82f30de609949028c291e6a19c48ef8f3100620074019811f0a4e1c6427642658636062a0b7c0c50e36020c024816f08120a9c130c30b043f0ddc8ef85e1275905be024871b018a020c0d8831919a201443798385043e196c3988ee709a605bc3c6806b04d21d343be87bd0c5e0e9417789f8843f0314024871b01061ee466880510e960556698920e81cf1c6c062808300920a1418c8cd100a2039c32d829b0e864414195865b0de606c439891e12999039e38d80c501060c64073871702aa0776308826082ab1c6c06280830632012414280510656012438d80c501061ee41cc80e70e2e15b40d88561241e077418584eb09424eb4079828317de4f02073c71b018a020c18c8049050a334402880e7054e0cac7c4830b01ae0ddc0aa821f0a62483c20c935b23bd087e185871b0106087c38f887910fe1f843ae82fd04c90dde0d8919a85fb2da48f485111016483c284842d199a1ab417e8c8081cf1c6c062808306320124142805101ce0cae35b873d173e2562073c0490e3603140418629061606c477393ad1e3200748ef80e6804f196c13a80930ada009c3798f47069a091499884d312b506f62f68730818b0c3c0628049063250c46688051037a0a143a5852f0e3a2e7c9a5430182020e8a0dec61103de14ca062c0490632) (q (ReplayFast.packedGroup 6 0x534252830b01ae111c254829d0b89053614f865719a2014438d85810ce6159437e814d0892148c330871104ee01d40da8b51098a089c38f81e129490536668871b053e195c1f2827104ee2d4411385091cd2472c09a404d81e21c6c2c0862103de0534178829b167e1c6c2c0804c829b160438d862101e205346688051294208f41e181590cba1c440fe88270df6091c09a84d707be4694122887f0eba1eac100811107fe110c26042478df61c6c11e805109ba0934034851d074e10fc12241fd8c5a24120acccd10e3608f42c083e508ea142409a84dd08ca21543bb84b90a620c22078c1fd0536091c0ac827303c601d40784293945a02b40db415983fa091c32b830b053611d413985c502b239a439882930539091e0fe871b0b0218840f7824705960bc632e85c485971c6c2778c770595091e0a681fd0b021c6c31086f508ca091a124c1390e65091e18581ef05361714113872f0ca22d4410d825504dd07f666881fd030b061417e41fd85e2197466880510e361bd4a5082fd09b207f430a829f08de19cc41388b510fe212413b8b51044e07840b0824504920c4a112c51d190507f6668871b05e21974a5082fd09b201441e181fd104e469440b887f082609120feccd1029a0bc417e871b0b02188411e831103fa1bd423287290436197438c8ec70f02130c19183c90a3907f6283924282f314141f2414d82f20894366814d02f20cac38d824709d63344a5082c3047a08940a6817900a20f0c03a82850956209c2da8b9f10fe09143ae81fd07fd091e668871b29420b0c0a6865d00a21bd49de8827234a21e41238615053e022c33982450cda347a123ccd10e365284161805102f208940a6865d277a209c8d2887f0eba21e411e80ad0b0218841e1871703de0e8c12288930cc21a2c35384c1085a0fec123422582f20534056865d26e60b340bc814d044a1c6c27687b319a20bf40e381858a0604d20a6c179030a1b340c28cd10e360f940a6850902690536668871b29420d041618051029a18542eb86730922209a0a6ccd10e3652841a082c302f201442c0862107861c5c0f78435096e209c37d814d00ca09143308651112512de668871b047a0c440818308830b06146cc42938dae0a4a165c4510b020d5c1a283bf22290616178829b0e3613b40bc858105960c2c75a859103ee061491242cb82f20bc414d871b09da1604310871703de0c2c2c8812f29d60b2c2e242f18e36334417883e486570a7c03a4225844a01d20bcc58102f211d432e832b082307bc2e243478e2e1cac2ba813711c21bb41d9432b8cba0c3c66880510e3618841858f73088a500c3308f51065604f40d784eb23d21b3c7668ecf0e610cae32e94031ee60a6c18a81f504ae071c40b8bd9244a3bac516829d16a212dc9468f170f5e1edc3bf877b033214ca14ed33104e505e666880510e36528411e82c302f21c5c30a81ef0af20f0c195865d0ba60a7441385b510f221fc43b875d22920e8c1a382448747199438743478df61c5c8328892853b197418881030822095414e8f2d01ad05e6668871b29420b0c2c086210cae11d42e985230cc205e42fe882682f3195c38d823d00a21c4c4878179074613241228885068e0ec419d8f048ba733442d845bf8c3214ec8908d3321f516d65f48c9e8b632bc41768ae48af300c416381ed29d50ffe8268cd11f3a00341e384c1022302b478a81110315091e0348f6f0af2149c123841487f70ffc023818e876b193c1fd86411892028c1da45af90ba190222cc0ad0c9e4dca21fc6651e1a116421f888c8b5b18645b44595a9b6322a2c4c23b29d115e6099946e8ac30fe40c284868abf063c0c5812f23bd04460888c208ab31b6c731453781a2146229ac54b03a514ce13d8d708a5f1e3c17787888a4b193c15484490d8616fc33084c523d1148e22493bf0ba5136ea01893689a71e0c2838886899f133c27d85011669133e7168507165512ee25d84fb0a022b5225dcc2d0a0e2b4a17dcf1105f620da254cf731636156475a404380863fa213cc2791ae112862168df888ff1854043405380a6327223accd108db02c419544318862476a233c2c329411136389868d0e8a14d406b44198a1a490a208c7130d1207bc44943a38e2619fc61383a2881715d42a243a387461d121c1d46d070648d2204cc7d05de2e82203c5651076211c9c88f1086b7078c0788272816302c40dfc3d1038502c6668833f0162077438d804d061e06fc46389a4837f077430f8407261603bc1ad80b119a2102c0df81d900a2469443c91511e220b6c38b81ef0811102e4c5850d139d102602891a510f2454437d81d9255a02e468585870676048c3848563090e1cac2e441bf898a01440ee871b0ea21d648f281bf0132076436f86e50dd21bb481a8caf11c1101e668871c880715949c940b1861e3344058833e870f4544764433f8e3a0bbc4d8850d131102c6058805119a207746ef835b067e03bc30f871d070e1d8c8d282db10f215948a8858703b2273409489ce870f290c4f189a514ae2a9453c836703b20d0404c9031150240ca19fccd101620d6c15481dd0e3604f41ab84eb035e0e1c9009075149a297c19f8a38870f077438d835709d606bc2018387112a1bdc3f540b19ee609cc0f18eb503660c2c06b80b1088e007c58d854f04a90d6e66881dd06b6) (ReplayFast.packedGroup 6 0x4d40018ca082d308b4001819d0e36137412690270bd6048c097833b143e05a427f83e482d300e44e58069063e09140b489e714020aec9ee422d800608b46508134845b1c6c233800313ce00e44e58051045a287443c9322845b454438d849700a207641008f110dbe1bb4234867303de53aa100d15101724cdc9564003800604d4176921e800700e417689c7033a014438d8003204e170c2f5812f104e0cec100824523a227c43c8883702d245243378307183e13cc8e24201849a137418f80690f21000e38d846705da27bc37f8039138e0674028871b0e3e21e48a887e110a208044f8822d104e0c441838003048a159c11d863709ea0bfa001c31100720144001864f089a19cc2258873239108b6176805104571f9c5b4420185da1e420fbd15101724ab4091833b25a23b820cec2fd0c920bf4176818189f627c20acd28706d105062838ab281bf0d9c87140c7846e1f7433e409b89f619a201cccd100710136395840a807301340288039010e026c063805d01be2cfc2be8f89098a0c3c3a5852d26864e04024814d0ca21c5c24c412b809222bc9a140df8f56013401c80c7013601440fb82b500921bd4043805d277a1cc43a5838108be06cc04040c78072026c14d8b3f03ee00e414d8158813700e4095829b018e026c32e874e81373ddc01c812b0536031c26a804d010e0174142809b0e2e0144187874b173e012424c852c818f031c0268039010e04ac14d805d01360504397865d0ca201244a986f500a20c3c3a586fb2686376c26280df22a218e4770846523a224c4099833b24a1050601c812b05364ef43a5804d010e017414280510e360ad402485670cca2e7c9be884f070e218a063c1f716323ddc37a804d0072021c095829b00ba0a8404d871700a20c3c3a586fb0282119423a80810702086c0c080492686104c33284c511221cd477080690766144406341818e2e15d424c8181040105060268039010e04ac14d805d050a026c38b805101be46945cf887f00921d742ba937d0cc23a2c3ee85d0825704ac115814100ea1d3a0a0c22b00720c3c3a5804d010e017404d871700a21bd40ce872f0ca20c74024830b2686131406f8ee108ca0504402419d82561bd411580391f36013404d8051033a119413882771932029c4338381043623042d282f2833b08ac01c830f009a0672115c09b009a3772095cb19025607de32e84748257013401c809b02563e6c37a805103ee119423a827104ee02ac4338381043608042ba88c08403119437a8931049215120fbc04d0072026c095830f033b014406f871b0c3214ec2769132825708ac8bc831c8137013401c808700a2026c142829b00ba053437e812b09aa1c7c43f875d26fa199c187874a825700e404d829b029a1594026808700ba0a14028871b061e1d2c333937d10c621948a8887b0b0a22d419d884e8137026c01c804d010e014403a830f033a01740a6874b0dfa1d3c333812b0ca20c740249343267e131406f82330d063b82095c04d0072021c0ce830f0e96053402e871b0b0209c40959381074226ba0cec039009a080411886e10ca223045a8826e813700e4026808700a20c3c04d8285053601740a6874b0aca199c9be886310ca454443d8585116a0cec26280df19c2135204dcb19009a00e4043819d00ba11d40a686f5091e1d2c0fb809b270107de3a580df2701067623a865d02b309dc02683ba829b26f417789f68137131445d404f878a0dcc3d6404b8e320f04a67846b006d00e602680510e36125c01c804f009607bc962826b049a04d42cb83431eba3d7c8a781588097013c01c871b092e014433992c5029a0f0c025813509ae0d0c218404b8dfa1c6c2e185eb104e0cec33393810bb2012c41b838b10860672027c71b092e013417e824703de09ac116804f0a0604d404d807703ed09ae0f785a083ef091c38d8497009a4b1417e805103de07dc1e1843907ca11441a08597222d091e38d92c50ce60bf426c91c710f2454409483e50cba21fc3ae849700a216c4056824706560f0a123c43926761ab2100c1ed045100e638d8497009a014401c81ef258a0b0c100813509d60d0c2cb91188403013438d8497007207bc0fec09b036b165c116863d0b4100e60da86730aca4b1416180390e3608f424b804d00a2195c14f82e70d8e1b041f2844f0a560d049eb882680734b1416186730aca217c0da871b047a01441e1938510f221fc8a888490eba1034094833b070600e41f28827048a1974226851f275d06d638d8497009a014417e8275036a07bc0fb83c309da4b141bb8f83087244b48a7845083ef1c6c24b829f045106d60268051030a1c6c17e867304ea476c43c91510aca4b148db83e509da21fc3ae849700d20df48918367036a0f0c14f80750372386c85f41b58aca10e42c2912d0d5a0cec142823111061222096ce5109f638e208fc0a7023d0136668804d0e36125c0fb858103fa06d40968eb50366035c2238685163507de66881b5009a014438d8581025a125c75a830f0e96091c0fb8c9b09aa14248f486611636111410041f7861e0a8c028871b08ca189c1358b1b01fe07dc3718445167a00249e0426b8cc216ec8e9941d23d1091e3a580df0b590806281840883fb1c6c313412d9ee604b20dac04d0e36160431540f1833e0bbc135404d81e2013432b8615179e))) (q (ReplayFast.packedGroup 6 0x71c50589d706470aec19142cd8b020a1c21c872b09f64ee44f881c713aa0764a6a883b143e21948a14103801a4fac532800d27d6022c2d586d4811700349f5808b09c2455441681fd059a1aeca1781030686140c51b41fd87d62a2a045c00d0e1a4fac66881fd0e4245542ee808a85ff0bfc206408b8de208b4196808b07160d0418489e8871728cc1bb834308190d0618483771dda09f42d1408b8aca11c452189ff14f20d0c22e8705081a142434788370116045c6948a14865b15942388581147e0e7455789fb14ea1c0422e82c58a12294c32783ad057647bc508422d89fa29fa0fec00d0e1a4fac0da91bd0e42455427185dd1462298452c8a65061229a20dac00d029f45549f581070fe21b5430c82a1029e0b041b3843914d9041e54580a389f629fa045c5e314a6291c1848a56809b1c142f191d71e1e504a006c00303060e0c66880030b021bd40518719204e17ac0268aa9150a022c0da800d03f61cb41628337065a041c08b863a801b33442e1882700062a8c33685eb0676528446285e3076e37ac78283e504760ec4224800d13c106d623281ef0c2a06d2045c00319a2028c1c1804d150a2aa42e188270bd60cec126902709ba2ab40458aa3071610348cb883709e20f72045c00319a22ab4332856708ca1bd408794a1027237dc1f2838723aa086a026c6f501160e0c05185eb067633442e1882700062ab40268aa302070ddc206404d8006028c1c1824d08ca137437a804d00d22532051c0a30006040a0c7c5e30da1040e66886f5150a140427f9243022e0f92051c00319a229dc1c181fd0e2615e40518aa30206063c48780d7150a140427f924307ca08b424e418f95522a8c39481fb0dea2ab454284ff07ca453ca5084b113c1040e001810302ae2ab2081c44d01a233440018a850a0213fc230924307ca0e1c327851f098a47242ab94a106761444206881f2385028e001810301ae3344542850109fe490c1f284c10146063c0c5810f23bd07f60018cd114ee0e0c41381fd15460e3c554866d06822a1429084ff28820f9444684490caa52842f186308683000c6688aa3104e29dc1a08aac871f000c37a838f01162ab21c7ccd1104e000c1a0ca850a42053c1b394a083fb07bc1a0861503f90d060018cd106822aa42b387170af207bc53b88270e062ab4332838f07ca2a14290850108c21cd4921888d070e21b426282b902890e3e6688df729410d0638b857903de1bd4668872b0aea238412786ed150a140427f924307ca3b1c026809f06920f2468a430783b222620fdc307198504a61a081fb02510e2e55685df15450e1e034852706a204cc244438380060df642b8a90821f0b24087826e8087076402143779b9220da195c2bb0ecd0bfe17f883e86470764239431f90c252e216dc6b712b20b6c41c4309901e100a179c2f30e750b4e169875685ff206c23c42138fba084c1fe42f3a96a0eba178c4390a360b0216dc5ef03b2143c3b98c1884eb435486b838f0b9d099e21c8df8849319542228219145a136a10cc655088a035c10c8368845710dc72e87a51b29067666f8cab0b12390a024ce6109f6392a001c0490006334405cc71b047a3e2436540498d42000a01cc2850809000e6688039009202e400184c50afa1eaa01cc0490172000c01c819d013a1eaa0cec0490f56012400180b900721c6c2be81e50616035c10f80e18a3e483c29884ea8093000c05c804901c213142be822a81c3000c05c8049098a15f40ce87510a0229ac2688a34813b014459f830f0e96091c0aa40498172000c01c80510b02027413a81f704921d2c37d91a51a1621e443f804922a21f0c3ae858b04ea014411586f50e3605cc59f808b050a017435682670c560e140708fd28457106c177875e83ef0764a70409d80060c2c0fb8003017200e4028809d10b215f426e89d316d214844ea409d80a2469443c91510df61bd4187809d033a1d7c0ec82011e221b7c37286e90dda181c3fe81ef101a0b6c29287fe813b01442be809d09ba08aa0fbc0030616000c18780b9000600e44f189ff0da602760288b3f050a027404b93ac81733344001830f03ee261c0fb859503ee00e4028835f17ee469443c915101724ab423b82cd94b613ec52e41f780060c3c0fb829d059720944cc429d89f6141c4cb41f783ee0a7401c89d709b2273214ec1f7115a000c0ec84c500a20a7453d84ff149601a416684651dc20ecc091812f063e2a34185856702d6282a14ec4d90fdd07de0fb829d13e213ec4f9429d85de1f4a0fbc0390fda000c185829d054207dc02891a510f2214400186f505e6119476382f109f6314c16582ff19650b2e01c805126864e044fc82cb19610bc62328ec700a2469443c885100061bd462882f119520bfe154808b034a27e47be807885e300e4028934327020bc2179c2a100a216b2178c9f9194a0b2e2bd804c83ef01448d288790e3607dc2d642a1950e13ec549429da77251ea13ac9c705de269a137c1ef281109ae26982ef15c909261878002848f040406b8447056502760ec8267013a1f1436492d680073344001422d889e195405185a6833b1c64126902702720b240a882e903de23120b4c71b2486125c286850b07ca04d426e824d204e231403481390a3a3212001c1690e36000c9218501143d05a6176871b00061794921400382d2) (q (ReplayFast.packedGroup 6 0x7bc2c08049097a0c2c18788090a3e03940868079024e01dc37485c880ef1c5c2bc81ef0dea334403b8d0300e634b41c8822680ef01dc3f441278366232a086c1ef0e2e3344142831b0b9a08e42ae84c50a2210942bb85db0bba1bac045810d0cca387c0a28e4281cb07bc6688c970d2e10a4211841d0aba0da418d872f0452065c37682c9012e011c05783f8812f1ccc03b91868117313c73d8b4d1982010c6794049861e31ac59f830b0536479c9d685cd009a147c5a8920f051a10940248165000e18843aa91030f9e3642024c71703de176c37491a3040e0fd42434011801a0c3c00b800d19a200448aa93eb25061774024808b16661ad457284cf0cca040c21d830b09760c1c574408b801a005c0088049105a1c342bc91bf0dea079c045801988d211ec23e801881171bd40068011002e01240f3882d0e1a15e40f2853b250617749f591550d2607d42c08ec722ea0a84045822700f20b8c16e80d70dde03048d593d123be10ac216809701921b541608665025903267fa90f3213a42cc88880e50fb1025e03681df00bd022e0248ec7105a1c342bc92830bba46fc9f5915519a2160414282210b9a022c023812f1a0600dc69683c506720d8404b86d505f250aa04bc06d00be1594419408b905a1c34399851d05d20c6c31a4049905a14ec94185dd27d6455434993a91b6e06fc22885b70ace0794380866d01ae480c7ab83b1111e10ac42394148023005c00680030022080200cc019015216a2008cb3700220a6c03a4011966e012411684651d8e33441858011055219540d281e500f245d422290a710320a443bf878d0d8e1edc04b822f0bba13c40ce401186162cdc024822d08ca3b1c37a8cd10b020abc093869302ca001c3108f8b0cee21c487a81e103da1be40088701024616cc045884509f6214472c8ce3019230ea093c4650dea16040f782c5024e0e1c241821b00f208a485381a12331049e0f7830b08ca3b1c38c8cd10b02089437381e505d245d4114807905220544093916b0efe17749bd809710b60674117422583de334411242c583de119476386f519a20a9c8ba8261043608941c342618dc601ac8ce8260844b119476386f50436089402382070a8a0dd419c8261a6f64f02112c4651d8e1c643998225002108b6276897f02ce14ec7bf83870af21c5c0d28693102108060018dc0802f0034187801681a3193c06883c708860da20fec1e504c1076e0038621211507463278b3f2346173428f83c7076a483a0e5c51f0aba232c0ac418f83b20bea085c2b50616205c02640178006005c00640d583ca45d4416870d0af212cc668827d1bfa46fc1858227031e092c2e684870c8604bc06a80370796042a0c7c0471dbe20d20abc72b058e07b40e5832e811732ac71e8cdf18661594249404d83ca087a00bc01727d6055c0078a6718d61e9a00bccd1002e01340c1928304fa1774045818f09c237f416d418f83b6022c378818f03a1076e51885091bfa28ba0c7c27d031e14241a185d9106e210c6fe8a470806295a0c7ca6913da29640c789d081172984284808a83a329941968aa0809b45540c1401799a2005c0268069105a0df2034c4dd0afa2312026ccd1009a46fc27187f100d209f40e88a93151627cc53689d7031f1c0433381d9031d07460348505011637f452382f114ad022e6fe8a4e80d32a3c2828dfd14a5013655689fd15462ac415a80bb13c1005e395871703de45542ba88e1058e005c1be84dd129a01a41a3401783de33448aa89fd056a278439587170aea23843768581148217dc100888d002e1984449864f1299005e5588a770e061f8c39a400d801a005c270882d29be309200bc04d001a005c04585ab0b024a9c14386170bba45c4262831127d633440ed81fd0aca0b144f68a5914c6281c0e88a5a83fb08b453041db8b0227ec53a8a65154e2a84508839d0e0a117419541d188c20aec33187050f25045e42383ae802f003402692a722e2139c9f5808b0c2e160414385dd06221ca466886d5285606d408b8cd105e6005c4f941b594da13ec53540178e520bcc1a08016822f045c51240178cc6159c38282f3075e063c46188bf108a211c16881d103b64544428886d10ca213419e8463002e385a08bc9f70b6e28340e389db03b2252a026c08b001a1c340da91bd09c64fac8aa870d0e4217743788cd1009a040c40584fd0ee229fa081d3eb234d0136081804d03fa045c538838b14b1045e33285810e06045c184837713d23bb420681d9068a453c4e641178ace28ec53089f7266637dc285845d106e293c4ce8d29022e28320feca73153e0c2451e404d947e29d45328aa7009a2a82081caab14862abc5348aa502064cca083c70d0de21ba43768606820720dc1bb884315560ebc53c408b801a022c081882d09c2160495382870c2e177439593eb0de233442ca86bb0bce36648a7835f03b207f4a6a915110c6450c21c8c24820700342c0808b254e0a1c30b85dd22e213149f586f119a2040c083822d058b0d0c20684fd106e159453589f108ba1c1416982fe820f0d0c55089fb14ea159422e87050589040e006808b254e185c6688103020e16ac53089ed0b56296452d84610e0a4a9c2ee831104fa281c19189d0820f003404592a722e2139c30b85dd0e56334408382cd13e629ec1a0ca6d08c21c1427f8a4b0622) (ReplayFast.packedGroup 6 0xc3c093c09b024d05168df804f09cd04b638686f1006207cc127404f80b20c2c003804f063a040e15980f30abd013e02785812506001c8df862500b2008c185870d0de22b2c08e809780e207c42de85c10b7200245ac91cb0032197a027c5812506001c02c802306161bc402792e50732026c3bc91cb0cbe047473f84bf01e6462c8ef404f8616160494191bf0c4a20b4378831d035a2b2c8f380d70392026c3bc87310cbe006476381030066155404b9187008e013a019d1bf25061c3437882c905ca00ca093c9c1137227144d78127137d040e6818e4509f2121a04dc5810136074a02cc12d00b24a0c35c92e5000e1bc408181378ef21cc2096c12d163104362c08357068a0432096c12d000e01641cc858100464a0c972830b23ce20b431281c9061e040c3bc853f06da186401d80bb034616e41418bd1026e0d441fc412d80b204b40038399061620b4187853f029e2f640a2414f800e040a02cc0590639051630c8989135626dc0ae90aa828327744ef89e3139a049c4eb413ba1a2085c7e8403b8a76186401d4059804601648da9193061e1a6c0db81a7037d016602c8b18825b001c0cf4059800e2b2c02c807109a50166003858100460c2c8f392830c4a07248c991bf15961c3437885bd0b8216e4096872f0cbe068c5ac8137099211f423d8058825b001c56581030ef2472a081c5810282074a064d0cd042e3f2a05dc4411fa1008e39580230c96283a038c1030259008e011882d1bfa3662012c58106ae0d1413a843c80471bc48df872b004615d405d830b0e1a139c012810711c215a403881ad063a03cc79a818a80e315d42d280d7083e176a012c72b017646fc01186f10aea00cc1878dfd06164a0c00385bd0b820094038839905064c0c0d68c0e80e31144003831d035a01c430c80c9007504ce85a82051f8504b63e481ff1f89040e10581f904223f52064c1f70191036e24f8b648193269c0eb89c6817737f40df403b877e43aa019c031003a00cc498813709cd008e9419183000f000c00388d90e1a4fac00380d3019a023c017802b003600b40488cd10b02008c01d91bd22aa491c8ba84e3027e0d7405d869517aa0c4c56082870aa6483408940bb8b02006c017835d005603348ba8093209a1524458827d1146229c1a281d904e900ee011800717aa00ec30b92a7062500ee003802b19a2006c066802303763dbc09c803b27d6034c01785810d2a032401193eb000e00ac00d80cd03763dbc2c080d3012a023c017802d248e115c05d835d072903268b893f112c645bc5ff917501920a1a05dc00701a6053c29e83d28077008c8ea86f11d4a008c9f580070ed600ec0f78617045100ee0038023290a3344003802b003604e49f580d3019a00bc0168581248e45d422b803b050e02ec064c35d1ef2040a05dc007102e254a01dc0d3012a024c34c86450c9e06fa011d3eb000e034c066802f0056006c66881f50b0245548df837b22ea008c7c484e109c604e48fd835d1ef202ec18780d30d2a16040478001003600bc1ae8091007603241f1850b101503267d780db20ba412c4858fae8177033400d91750056024c8268549020622c2011c00722aa4fac069812d0d2a008c08789528047001c9f580d322aa04b434a830f019a115c6688023130a25c449e89791252253c4c084390cc607648774023800e4fac0699155025a1a542c0889719a204cc7b780bb0636001c00d8cd1061e03348ba91bf22aa1c349f586f10046023c0fa8291044e078417182dd0dde3e7c064893b12ee2494336818e8193008c0488665019204ec4b6851512bd04ee4078160817725f44ba8923017627e2099c007003633449f580d3025a0c2c066845700460254047802b027206dc0bd8133050a04ec33286a910c645448e883d106760fe40e1413b92de141c477413388aa001a096c30f000e4fac8aa8093012a034c34c86450c9e254a093c5f304cd010e5548043134500560d880151bfa07f2087c8a5087504361df90d6820b0b2464141038e2a0f82076cc7709de076a070c69301921e8442980e101cb0bdc905888881c342bc85683891f8100fe228803e8053054c8d5802881ab114417b83bf0fb6442487583211fd900fe17b83bf0fb642ec8758fed0ed200fa05fc70d22aa1bd42438133025e035416e8104816f3b7c5d6813b0b51022e1638362802f14ec05f84510456059c276912a80230a6c153831b2335003690281531a0611a4a608486800f00340018581002e001c008808b0f5601ae270830b0e1a4a0c8aa86f1167e079414d822125ca17349d6821f088602a49078421084a01ac398810707ea02dc69682cf05d102de378815323562d92045c003002236943e58b3f0afa03842e6401199a2003c378915527d64a0c2ee85951b322c64a2d81e7061e0ee4081843b0baa0d7c0ec85ca800f005c006801102c60c540fa80030b02012425e8077000e095c14d80b7094a071c18e857901ae01e491291f1046a2304214842316a23bac1f4885b0f5e1edc3be877f12ce066413c407799a201a4813824d021e04e2003c581009212f41878077000e0aa432a82ab0431001e03b858100920c2c1878cd102ca001c31088090116097c39b888d111e224442888470eba1aa4142822903c216cc7388c4101da33a203bc581009212f403b82a90c2a0b9a03bc7170af2)))) (q (q (ReplayFast.packedGroup 6 0x1bbc2bf91ab0692477c30c80e080870c3c29d87bf062a46fc6c4830b007a07940fa92830e361cac6fe80b7017e041c111861901a900f6001867a80730d2c1a9851c801346fc941858d0e1a1bc41aa847b069a171a003c69302ca444a001ccd10012000c46c8007000600244fe4007800e002400180390142270a01cc045007a001c00484970b0200e475a80870366035c2238b1b0d0a189a01cc045000e002424b803d0006011c0eb80390e56192c05d87cb167e06c439882ad096a1b5c123854f0236157201cc9e106162aa40218a1300722cfa05dc0450dea00f402381d70012000c32580bb23de048c8138003001229dc00385811482030c38b80c68187192c55181cd0c4e037a021c9e10616010a05dc6f513c2075c32591ef142604840b587d50aca20f4551915f0e2e08dc33e833b0bd61f72050c5fb1481010e0218a12807b00f40038009092e000c022857d1061018e5638501177500f601e80030012060a01ec003001227f40018009008e011452084dd155a17d400384970b02075c53b803d061e0ad4558813b155100f631589e10512434c1c283991fa60284141930300c640d40d990ed21720e6c01e90da808f001c0048003138501161c1800999a200240668007003648ac069808f005e00ac01680910e1a1bc42c080bb008e13848de872109c60de41ae813f116e030c02283430192184c0f9807100ce061c08940c9819a006c9158547056e026c49c80c88187011c38691bd00123e2427187aa808f002400d80470176001c066922b005a4a0c06191b503e601c435e80950b02006c017835d011e0fe44a840c3801202542c08047003600bc1ae808f019a034c22b83f9005604fc1868f7907b622ca023c0bb000e0024066801b245600ac016870d250620b4023861303e653ac03886e70d72472a023c00901a646fc0668581012a023c04884570d96062c0c6804708fa15844a940bb8012001c44f400980121c348de84e30e421bc400380c3020233443d580eb03622cfc75a92e50d721cc405d877881d704a427e80fa817702ec27e80ea8203334406180090e1a46f427187210de2001c08084fd02520c2c3d581b1167e02a49d692e504da1cc4056877903ae2e12080c0090e1a46f400380c309c603ec08080a91325030e004870d237a138c39086f1000e16043c4813319a204340a084fd01862cfc05d92e50d7204da099c00700121c348de84e30f1216040998cd1028304a427e89b28267030c054410d8e1a46f4271800713650406004870d237a138c39086f10b0203ec1858993167e4eb418092e5015a1de41ab81d70f821e1a07dc9ed05d6286a075c1d71dc5030e38691bd09c61c84378830b167e4eb418092e5015a03ec1ab878681530c2c59f8b7127590026668810d0012001c02c91bf061e0c2c26280a905463ad48da8e31244a040406193e91b32292407540a9800e4a0c2ee827d02662c640548a8f1b3216545fb945b0cba02b40eb84a11a5504ce003805904fa0c2c8df84df02662a3c0a092830bba09f406d93e92752075c1df8df91b6d05063ad8b3315ca1ad409dc7031bb645447c24133975e2db45e28bc717862dec38185671bb60aec4368461176104a64db89f105d6287a093c9b113d60bac50c410d80120a7406d93b880af015c4c441018546195c2228b1b02020a4c13b4101888a2c6c34084c903c503ae5458a0b146e29b430c92a914f503964e2845b13fd038e29d87b681b71bc4056865d08761f7c5bf40bb8cd22bcc0ea8be08013334400440a9975613f45d8409b93960bac4e340898112179c17585948113304c02c4009800e002402c80890c920bac0c040898012001c3d480599372288417589f280af263c175898c808b0f6450b402583e64d74a75402390961142004ccd1237e4a0c37880070b02008c185830f001246d4022831d0a32479c97286b90d661af4200804f105a009402b87790cee50cc8ef835701520d1485b8fcb21924374854909501c60a0404440258b02001c8df9283063a4b9435c86bd0de2013c41691b506160c54001809b0ef219dca1991df06ae03ec01290a9094e039484a404f89ce14ec8e587750f5e1de429a87b6808b002402c830f0046001c5658045105a013c02b8779286604742c08357068a0322054c057094e02a435e802481530b8c038405783aa075c3b7404f808a20b40038acb01361de4a19866a808b46fc9418007159646d418585810bba1c3437884e7008a013c3bc9433239600a435c80b300e207cc096801f239e11f441a404f8b02074c1c681d503ae2f944fc8bdf0e0219b4203888f0531011656591b50bba026c3bc9433137226d44de89af025226c2004c059061e008c18580070b024a0c2ee91bf062a1bc40278009063a0a1497283990d2e0acc08080450f7e189402b8779015200cc08691df097d02a63bc848b02e6128c25382e301b6125405d848d0266158c07581950a96161c3cd884110561f1c29484fd18321d941318de480af16040e981d503ae53da022c007024d00260278059061e008c18580070b024a0c8df86f115960514312859d023a053c8f38071039216f42e085b905c60b740048931073e0f548ef849b02a204ec0a0804508a20092022c0a900ae01147c980c9042e066c86741518b02074c1c681d5041608440eb8be10a2a3f720a7c0070046) (q (ReplayFast.packedGroup 6 0x33c0578b1c800f00340d98049061600ec00089e100c62ab41449219155a1bcc040862914821dfc30087310c9a001a01dc00d009200040a1830f015200ec0068163261500ee0068049028605b437980010cb200ec18e816325064b94014403b8cb2050c0b68163159600ea00aceb702b1000600a804901f2026400680491b12005400085c314ce180c1e74001809202fc30d809902ea00346c48015010623141b58000817f00340248d89002a02645568aa32942209c38080bf07ca02de21a80b70a2203442848a6681a313742f5846510de466205fc18300831374020400187ca2784921813d060a000204cc0491b1202640c140bb9c8205f454083f68133012400a800d02c602fca18861b0ca6163c05d8a772942278455183e506ce03440419243041e02647598f6881a3278430d865328921c4c48780e10622479c554825d03f608ec87e40bf802a012407c80bf001a01240b18603129902fe0068163002a29dca508827155a2784551930d0cce17a418f8015001a058c02480bf0192343a05fc82f248501260248003016b297c27e8a7c8093000c006816315350056006801500920c3c14b804d09c2031c4628da5009a031c462813d09c20c1418786f30cb202d40b286931da21cc205ac6f30cb247bc026830f0e3215bc15e80d10ff203540a582c7196a055c0e785cd044e0f9c841879e8093003400a8049009b2cfc0f2830b0b9a14c410f851f241d01262708003167601dc0754015801a012415480150562111c22780d68093003400a8d89018e0124187804d1b4a0c3c6c486f303a2204c152404d86163624085804c809300546c480490f9501ae2758305035e04f405140499b1212f4185830f018e362432c834f0346001465a8c9102ca1a4c129804916062d1c5a08aef164201ac56e40498a02383428081650d26068c6488e43086638f46b9806b19bd005600680b50afa012400a84ea816b003405a80be81d7142c6f640bf800618ca05ac00302c61fda000c09900022d0c29c8230813f027c4f040a382ca1a4c846404d809a05948d386a280d70d9c05f40058cb20d3c65a830b061e15bc0024015802a01aa024c1630216012204fca55027a0c1405a83f1134500363f880a3001a027c061cedb13e5027e00680a305fa03ec04f830f052d027e080800d8146003427d80e6801b0c3c051809f018603ac006808304d6028a04fc0a3013e0174061c0c301f6003404180fd0b62028a081c6530c3651244998131006d03f6061829701f7027c36a40e18f2a0c4412540c598ee13bc53381b9248604f49958a2a813f027c05182ef13e6027c05182ef0301028e00680e11521027e05189b9014603f417e830f01463094051947b014603f407d8101018e2a4c5458667059605cc37d846508e2014432c8335069e3bc476384c5196a031409788b51e86478c19b809f10f221fc217942b10a221243ae832481f703f405182fd061e028c07e8103018e003408684c701f64e0c43b881d0c3229740da92a51515043634e8103001a13b40b3833508a21fd2081c0a30203000c54440fd814600340018e4d01fa003c2328b371b823b1c32c834f0bf2166207ec0a3001a000c72684ed001e0cd46e040fb8dfe1bf470940eb8006191a051c7a9014613ec07080e7943e0bb44f840e1801a215a06fc5e905e503562bd803706a60452051c30f0186031c00680d529da136421c8f430145035628284fb001e2e646da80c9869e031432c8598818f18442b6947703de30d421385cd0ff5030e27d800314f903060019360817f08ec87f40bb84122a042c940b78cce0f5a050c0fb13650036006809700b213ec094409b8b1a031204bcd8900cf000c9d08a88809f000c9f5814305bd011e28380568067026c4d3400d861e00340b680030d5600348aa80470e82000c8df800d02da45548da8a890616137c023860b00ce025c3da811d0566013c02180f30e5e00cc6074097a37e46d40b692830e1a1bc404b4067801a37f4001816d0021011e006816d008b000c435403b8de200a601f8730801b00340a193eb061e46fc941800300520c7435c86bd25ca013c26f86aa80530034014800302861aaa014d3eb1596050c3788067047e069400180119b5a2a22006c03b00221bc40068029008a0c7415980f31b3219645bf404581fa003401480110de22b2c11f82a51b310036185803b0022003408e8102801b4a0c3128009061e0c740d680d7061646fc941831d15961a4c31284df0e1a1bc429d800d0166342422880e70b321cbc09691df008a11f497580710fa501162438dd5020e007c0f9400d9a062c7400640098e56002408a403b80762c6201fc13d0d22469c36781250cca01f201dc30f00221ec48df84df0a7e4a0c01480450f6a4b9408e83150e1a1bc438d8047016634241df861900763fb4108803e808f46fc26f80291a062c740df40459632004418e8acb0f62132414880290d4606fa014c4cd002346fc00884df1b12006600186aa80230c3c00c802906164a0c1109219050a36242ee870d0006010c17482b91e6a00446fe8045075601b410a8e6b1c3238dc2b583331c9d011654e8a9902322a52021d2051a060622014c0031b1221aa00cc70d062a46fc1878d8906161efc18e803d0af207d4378871b0a76010c3498079239600a432f80191d8e45dc11382dd0182) (ReplayFast.packedGroup 6 0x15bc0f58d110c09001e0008005002e001c00a8d8902f22a4200ac001000a005c00387110032012463b84ef002a1054011923f09ed012668486e30d4500666c48016800f00640b88d8912aa0c3c32d800b0de6114411585c516a21ebc0f68007014e012427783c10096150c17083d4809309a465d8254800f196c2e281ed1b12001c63b830509de04f4842401992aa02ac14d807502e23624187865b00161bcc2e281ed1cd2001c63b8305179613bc051856f0c0a07aa003c269000d005e001801705b200144168018804702b432e81111f3a1c4401140178006005c43a8005000646fc26f85f0804f1c6408240178002197414d8017015a09da00bc29b063a19740db80a504ed00160008005053e009c00b831700ea077200bc02700060b5c0008005002e009c0288003061e2a7451c8a6f094a035c2688045a3d2111c6c740178002001432b829f002e186c1f64017804e000c16b8003002200140008eb508fe009c187800327d601442228b1b0cc2011426391e91bde005a022c29f034a205c1499224804f00149f58001004e156c18b4027804e00149f5800100060b6414f93eb00062cfc3fb4027804e0014000829f02ea186c114821d26624fac1888083062d009e00293eb0181005e0018e4d1a6e0c3c727400d8a0e1822002c001000a1bcc005865b1b12005c0ee9195001a209ca50800f079a0f9453b825f0cce10d42f491a10a422a1200bc0051b12000432d800b0de60034a50800f079a17a400b80bb232a01d441382850cce009c0d784eb05161a4c892836714ee2e7c1224027869e228200bc0051b12000400694a1002e01243e540179b120f34000800b001e0d3c19a81eb098a005c3018826802f22049c0888f14ee045c554400f8ce62a8a006c65b001900160028003001e0b640b18a5f2852000c00782d90e1a15e437880010cba06ac00b827d015a327200bc00f0006001416c81630c65003e002800100060a6c59f861f00060004002830f001e2a6425280d70cba147c208865d0536188400b841d114a0dbc0e381ae802f0a6c2758c37056a0834398400f85362cfc001816322aa09f4349810f0ce9001e4608170800b0004033800503ba025c005822b08a213b40b38007294229dc5568a911546037c1b38aa90fe6446a003c1dd061e005a002c0970002019c32d800b0de600140568075082a255410984ed02ce0cd400387290e260c442bc8c9d0ade4c6c0f582210072181a003c827001e016c3398e690b7d0016003803d000a362418c4007800a000401e800709da059c19a8185002b04f40dc8a91060a0314833873918c9001e386861d1a1a1c941a784e6800b00141878007004e362400b4007800a000c5864005800a000432e829b04ae001c006c6f302e217147348730800f1efc263813d09d20c540fa8003240203b4836859d03de41a413d81e9185e1f341478f4f01b24a3a002c03d066a362427640018002001c38d800507ca13fc07340058002001c00182d70c060012003c30f000b000438d8003000a0b5c0038083000200141e1800500021c6c24b800305ae005407c8673008a0f9441386670df6014400694a1086a01948d084d70a22034409a4015800e0004002871b00060b5c0418001000a1c6c02283e5104e014400a91a510fe1d741e192c500060b5c38d849700a209948ab82030ce501160008005008a012609a84fd01cd01160008003000a0b5c0648006802b0b0c9624007800a000438d92430a02039a002c001001a0014003857d098a0272003c001000a0cfc0018001000a191c003800d0e3601142248653009213ac00a93fa8093194c04c81ca800f0014000833f001a000c00080050c8e001c022c0410a5d001e0018001000a191c38d852f038a02a2002c00d0002001463580b1001a00141548c6b0002014438d800308920b9c1588615153a14941244005801a00140fe800108da0016006800100a2001c379865923de00140d88b3f009a1cc402185590dce15e413782e901d208841c04005801a0014019c0770f5500160068007018e1eac32c834f000a068c9d98b1d0ec2072a003c001001a01440018a9d008a15f4262851f02a900060068033000e000424b85ab014201242848126809300cc30180488067001c000800d0066138424b4033800e0124000800d092e0394019870d237a1c840b18143098a177430780a105ea114c01d809f015e148409440af936a27bc1758a1c813f199c9b8888f112220843ae92a5299652e45c1408d8a16028201dc9bd144a0bac4fb40078002003400381b1167e0c2c123855d0076018e29893ad01e6035a01dc001001a001c59f8247061e00ec02481b10aba2cfc04183990a81001e187803b0f96012400381c5007612f2003c00d000e01a40468063015e00ec29b809e815f5004298851880c70034034813d00760c1400080490366194c3798062811b0034003806900760c14000804906e201a409e86f30cb218a43528eee80c70204777400780761f2c000800d00921bcc00380af0ca602fc156838500c603bc04640bf8ca602fc06b844702ee157205fc44f119502be003800d000200ec0248629074a222c5568a410c020c741cc8699048e41441bf88150ea902a631483a4800f003402486f3000206cc00386530102026407787bb0ca61bcc9108730813306cc031c449069e))) (q (ReplayFast.packedGroup 6 0x95c13987311ed63c5c775928d0ef61dfc3db8199122e09ec14a400b8002003c32d86f3000a002c3529283092e0c3c043800d0d4a4a0c0d784eb0b05003615a873100261a4c3de400b8002003c32d8009000a002c24b8629061e020c75a82a30366035c2238b1b04ee10a4010858d1d2e4fec68484ea80170004007865b0de60024002870d02c6050c005827d082e465434986e30dce003401d82f511f20392006c6f30cb647bc0d88043002e0ba42cc8d9b03e5002e0048163000a002c046805680170024386800f00020014187830b002a002c0f980190016196c2cc800d00421bac790801d29d500660a18163007d005632d86f302c6050c9248028801f0024002800100060b7c003830f250646fc37884e1153a189453786571d6a154c5658731038229f2004c00100ce00240028025092e021c187800f0e32196c37986a5002a15b42c9802308a20efc3d7893102de094400c402387de13bc1de8516802b002400280670002196c3528d05004a125c043800f004600542778c77078200dc0988451077e0e5c1f9912c801300040028025092e0c3c033865b0012020c8518067004a00140048001092e0c3c04186290ada003c3799249006a0774228822b0f5e24c40b78c21003100d632d86f3038a13bc3584025801e0024416800101b63662007c00f00ce001424b870d264e003c0028059092e1c3403380250e4a141409383a509cd0096002800f0076125c027870d015e0004033865b0de6002422983670112026c7a3807f004a2a041a6878b0b3e1474303402580161c3432d8d190e0e0092010c00b0cb609c408a88c0801f019c0078021000a00046cc830b098e1394019c01f00fe1ecc765402180ce0024007830f0106059c27686190a76008422883bf225500867158386801f000418780670cb6002400291bf0616139c08f807f0c32003a00bc65d015a2dfa007c0e32395003632d801680130014004804700b10026000835b001204f401e800f02da0034000865b000a1d0c00cc4ef18ee000400280188027059402e814d0cce1d2a007c00d001200f4000803500260004002803d001a0024187800f0cb607cc185859b022a177464e886708a20efc24689bd138a077c4e0400f8cb611441879249001e00842358571064e0ca4019862918ee13bc9e783970b5e0ea2007c65b0de60d6402a81bc801b004c0048001061e00f4002804502da000401e856d1a221bcc002813d18ee13bc006807f0f6624c400782c703e2086c3439409066212bc25694530cc217fc34b9193258e0c148f486ce801f1bcc2b689310aa200dc376803906ea003c29e84b8808b011431484ef0782145a022c30f007f0c2c00f807f007e10ea01acd9b00150066228865b2562077403d822b210a43a47f582d504222dca009c009003200f40b6800501e2004a019c021006a196c3f2827d1181008e3148d050cb61d0c98d80550325007e32d801f06a602ac00b40198012000401e865b000a1bcc2738149237e18a435289828013000401e8005001220b40088465061e008c00c8485077a04e2011c0731835006600c882d002201fc2b684650cb61bcc2a2802309021d0a011cef108a21ebc0ee822a803320b400a4017822a327200ac65b0c5234146398011006e07cc01340118cb60d543a1400f86e60afa005c65b196900260028009001500360618a90801709ac59b4009861e00f40b69283001a002c18e92e500121a4c00787bd26d201f2006c001061e00f40b6800b063a0024349928325ca196c29d800d001e1edc3de805f00de01f2007c001082e00f2006ca0f0d2614ec3db87bd00be144c036866319dd002e000803d0cb6464c26584c904ed001e3238a9a800b000c00393eb00160014635855b05b10016000800727d6000c18b82d9001a0144003800b00020c5c0028003061e129403b8a9d1472035c07b8044801b001c00093eb062e000c3fb400b800e4fac005855b000e4fac00182d9001e014400393eb00060c3c5448a9d10462da428a8a7c8017003c00080070cae0a7c002800d0016056c181861b03ba09dc2b880f504b2040c5fe8010801b000c00a800f001a34da00ac00f00a2000400393eb00060c3c75a8a9d036e208c07f8d8f23d1003e00393eb001e156c00b400f8002001c32b829f000a003c005815b0606186c13b85710ae609649e680ab01ea2ff401b80118d8a4d6c214815e801f001c9f5800310f9001e0028001000e138400886cd001e006400581dd078619cc0208015082a04d4a50824504660e4a007c001000e0044366800509c20f34000800700221b3400284e100460f9400c800b001e1bcc32d9195104e1c0405b94a08047001400384e10002006400580110d9a003c379865b232a209c333801500ea1054a508aa9050a08cc2f486a92736524a00cc001000e0044366800509c20062008c007000a00440b480230022001400384e107ca138420c402380460044002800709c20104921850b14cd008e002800709c2004400cc00305b1004600380330009001e0038001000a00440ee80190016014400a82fd07864b14339824509b2103c8e340158116005200cc65b0b8a05c40f680151181004600380031532000c00880030e360b641878a9d0df6014400c8a970cca1c6c5448a39104610e40d440198002000c38d82d908b200f200ac6f30e56) (q (ReplayFast.packedGroup 5 0x160008003012a0334047801b000a48ac31f400f8002000c394872d06261b9c36d872f0e56034c015800729d6001400680090d3601e41108ee6800b0004001802d16c605b40f9400399a2000c0008007047a1c349938003000208f4027800716c2034c066808f010a00bc015801b012600b40488695001e47d4915803b056e0bd400284e100b206ec22b8453248e10e4008866311a1004688f90f922023fc4858910b207a42f4030836504fe08140c8825b24c900160018001047a013c007803b019a006c06991f5000e2d8434a86f3011e00bc015809123f6032c0578107000a4b04189917127e2258c229813f01120d9c2a980dd030e226a007c001000e362411e40038002001c001816d0012334400640098002001c5b080d303de1844a3b822905521f42001ccd100020024001800d913e236417788a68007003400080cd00360024915830b000e2d84047802d0006050c270830f001e196c64e400f819a034c22b869523ea024c00782b3121224344898915120e240c47d866d08724402006c001019a006c004922b01a647d400386f3005e47ec002800d113e016c0078653203a472c120400f856601c2006c001000e1bcc152895280130004004800b00d23e243d5400b8002001c015801b001a002c09f400d861e001c6c4800101a62d8434d8dc316c2034c34d800b18ee13bca4080cd011e02440db8f7902120f8c846400b9152254a004c30f0002034c0038b610d36370c6c480091f12002c05c806a80173e2445480b111b100260b388d911ba23549c088ce800f000400188c88003334400040058dba02ca000c009000a0004001800b001a1384003865b2562000400680050012138424b8003000e1bcc32d830f001618340078b3f02fe1cc48f792e504c21b9403185c105c63ba2007c00b00060014004800d09c2001c30685dd092e0004187830b001e004409e865b0de6007c0a3873100fe1a4409283050d9e04ac64d400f8cb60104813824d056a04e40188052801b002c002800100060034941879d000d00360058717001200140008003001a001c24b86f30cb61834187830b001e06c40bf87310086005c37382e903ba16f412180bc801f0014005800d092e000400180070616003c0d784eb0066004624b80b11b49003e24b8003000e1bcc32d830b0c1a1c5c15a8731002207143f286e71cd2095401894ea801b0024307800302c602d2005c009000a000400786f30cb6002c2708497061e01a40068d050d4a021c0f980270616477c00981b12999004e0348028801b0c3c270862901063ad418581b30102035c5ec84010a62111c58d854d05461a7418a865b0de6) (ReplayFast.packedGroup 1 0x33440008007000600140064003800e003c00080030e521cb4189872b01a6023c015801b01220024005869b00d23e246e18079017a04fc9108ec107c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42499 : (runProg 6 (evenMask 217) (s42499,get4 s42499 0) p42499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  intro h12 h28 h46 h64 h76 h79 h82 h87 h91 h94 h95 h100 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s42499 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,Z6888,(R u1 Z4 1)⟩,⟨Z976,(R (R Z4813 u12 12) u76 76),Z976,Z976⟩,⟨Z1977,(R Z5251 u100 100),Z1977,Z1977⟩,⟨Z2685,Z5788,Z2685,Z2685⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3863,Z7159,(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1145 7),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z5370,Z2177,Z2177⟩,⟨Z2854,Z5960,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),Z4140,Z7681,(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4998 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5595 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u57 Z3029 57),Z6300,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z680,Z4720,Z680,Z680⟩,⟨Z1817,(R Z5115 u100 100),Z1817,Z1817⟩,⟨Z2560,(R Z5693 u100 100),Z2560,Z2560⟩,⟨Z3410,Z6694,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,Z6925,(R u65 Z23 65)⟩,⟨Z1003,(R (R Z4831 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u71 Z2018 71),Z5276,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2713 u100 100),Z5814,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z287,(R (R Z3982 u12 12) u76 76),Z7299,Z287⟩,⟨Z1222,(R (R Z4895 u12 12) u76 76),Z1222,Z1222⟩,⟨Z2220,(R Z5390 u109 109),Z2220,Z2220⟩,⟨Z2885,Z6030,Z2885,Z2885⟩⟩,⟨⟨Z436,Z4236,Z7827,Z436⟩,⟨(R u1 Z1663 1),Z5027,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z5620,Z2413,Z2413⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6392 u82 82),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4748 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,Z5141,Z1834,Z1834⟩,⟨Z2620,Z5713,Z2620,Z2620⟩,⟨Z3472,Z6736,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7046,(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1046,Z1046⟩,⟨Z2055,Z5305,Z2055,Z2055⟩,⟨Z2766,(R Z5832 u109 109),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4022 u12 12) u76 76),(R Z7490 u82 82),(R u7 Z311 7)⟩,⟨(R u121 Z1270 121),Z4915,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z5417,Z2240,Z2240⟩,⟨(R Z2926 u128 128),Z6112,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z491,Z4412,Z491,Z491⟩,⟨Z1724,Z5049,Z1724,Z1724⟩,⟨(R (R Z2453 u79 79) u109 109),Z5648,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u95 Z3256 95),Z6476,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4765 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z5173,Z1895,Z1895⟩,⟨Z2649,Z5736,Z2649,Z2649⟩,⟨Z3527,Z6776,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,Z7074,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4863 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),Z5347,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2825,Z5852,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4068,(R Z7549 u82 82),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),Z4942,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2274,(R Z5565 u109 109),Z2274,Z2274⟩,⟨(R u121 Z2957 121),Z6216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,(R Z4633 u109 109),Z618,Z618⟩,⟨Z1765,Z5070,Z1765,Z1765⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z5672 u100 100) u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3341,Z6628,Z3341,Z3341⟩⟩,⟨⟨Z917,(R (R Z4782 u12 12) u76 76),Z917,Z917⟩,⟨Z1931,(R Z5200 u109 109),Z1931,Z1931⟩,⟨Z2668,(R Z5767 u109 109),Z2668,Z2668⟩,⟨Z3591,Z6859,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,Z6894,(R u1 Z10 1)⟩,⟨Z980,(R (R (R Z4818 u12 12) u76 76) u109 109),Z980,Z980⟩,⟨(R u7 Z1987 7),Z5259,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2690,(R Z5792 u109 109),Z2690,Z2690⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7167,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z4883 u12 12) u76 76),Z1195,Z1195⟩,⟨(R Z2188 u110 110),(R Z5374 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2862,(R Z5976 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),Z4168,Z7724,(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),(R Z5004 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5600 u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u121 Z3046 121),Z6328,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4733 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1822,(R Z5127 u100 100),Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5699 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3424,Z6708,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,Z6938,(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z4835 u12 12) u76 76),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2023 71),Z5283,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2717 u100 100),(R Z5818 u109 109),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z291,(R (R Z3996 u12 12) u76 76),(R Z7312 u82 82),Z291⟩,⟨Z1226,(R (R Z4899 u12 12) u76 76),Z1226,Z1226⟩,⟨Z2225,(R Z5394 u109 109),Z2225,Z2225⟩,⟨(R (R Z2900 u54 54) u64 64),Z6044,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4252,Z7832,(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5032 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z5624,Z2423,Z2423⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6408,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4752 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1838,(R Z5149 u109 109),Z1838,Z1838⟩,⟨Z2629,(R Z5717 u109 109),Z2629,Z2629⟩,⟨Z3489,Z6743,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,Z7051,(R u1 Z43 1)⟩,⟨Z1058,(R (R (R Z4851 u12 12) u76 76) u109 109),Z1058,Z1058⟩,⟨Z2070,Z5309,Z2070,Z2070⟩,⟨Z2771,(R Z5836 u109 109),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4028 u12 12) u76 76),(R Z7504 u82 82),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4920,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2244,(R Z5534 u109 109),Z2244,Z2244⟩,⟨(R u57 Z2939 57),Z6148,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4494 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1743,Z5053,Z1743,Z1743⟩,⟨Z2461,(R (R Z5655 u100 100) u109 109),Z2461,Z2461⟩,⟨Z3318,Z6508,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4770 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5179,Z1903,Z1903⟩,⟨Z2656,(R Z5753 u109 109),Z2656,Z2656⟩,⟨Z3545,(R Z6795 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,Z7103,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z4867 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z5353 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2833,Z5857,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),Z4096,(R Z7557 u82 82),(R u7 Z342 7)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z4971 u109 109),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R Z2291 u76 76),Z5579,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z2961 121),(R Z6240 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,(R Z4642 u109 109),Z631,Z631⟩,⟨Z1787,Z5078,Z1787,Z1787⟩,⟨(R u57 Z2515 57),(R Z5679 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3355,Z6644,Z3355,Z3355⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1954,Z5206,Z1954,Z1954⟩,⟨Z2672,Z5772,Z2672,Z2672⟩,⟨Z3616,Z6867,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z6898,(R u1 Z15 1)⟩,⟨(R u28 Z984 28),(R (R Z4823 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),Z5266,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2696,Z5796,Z2696,Z2696⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R Z7203 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1204,(R (R Z4887 u12 12) u76 76),Z1204,Z1204⟩,⟨Z2200,Z5378,Z2200,Z2200⟩,⟨Z2872,Z6000,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),Z4179,Z7731,(R u65 Z418 65)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5008,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2401,Z5608,Z2401,Z2401⟩,⟨(R u121 Z3056 121),Z6348,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1826,(R Z5132 u100 100),Z1826,Z1826⟩,⟨Z2598,(R Z5703 u100 100),Z2598,Z2598⟩,⟨Z3430,Z6716,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z6951 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z2038,(R Z5288 u109 109),Z2038,Z2038⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5822 u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R (R Z4004 u12 12) u76 76) u100 100),Z7391,Z295⟩,⟨(R Z1230 u87 87),(R (R Z4903 u12 12) u76 76),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2232,Z5398,Z2232,Z2232⟩,⟨Z2910,Z6060,Z2910,Z2910⟩⟩,⟨⟨Z476,Z4274,Z7848,Z476⟩,⟨(R u65 Z1700 65),Z5036,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,(R Z5629 u109 109),Z2432,Z2432⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6432,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z800,(R (R Z4757 u12 12) u76 76),Z800,Z800⟩,⟨Z1871,(R Z5165 u109 109),Z1871,Z1871⟩,⟨Z2634,(R Z5728 u109 109),Z2634,Z2634⟩,⟨Z3500,Z6748,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7061,(R u65 Z65 65)⟩,⟨(R Z1073 u87 87),(R (R Z4855 u12 12) u76 76),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z2077 u100 100),(R Z5332 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z2807 126),Z5843,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4036 u12 12) u76 76),(R Z7519 u82 82),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),Z4927,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2250,Z5541,Z2250,Z2250⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u91 Z535 91),Z4516,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1756,Z5059,Z1756,Z1756⟩,⟨Z2485,(R Z5661 u100 100),Z2485,Z2485⟩,⟨Z3322,Z6524,Z3322,Z3322⟩⟩,⟨⟨Z873,(R (R Z4774 u12 12) u76 76),Z873,Z873⟩,⟨Z1920,Z5187,Z1920,Z1920⟩,⟨Z2660,Z5759,Z2660,Z2660⟩,⟨Z3551,(R Z6803 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3840,Z7146,(R Z163 u12 12)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z4871 u12 12) u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2136,(R Z5360 u100 100),Z2136,Z2136⟩,⟨Z2839,Z5864,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),Z4112,(R Z7563 u82 82),(R u71 Z362 71)⟩,⟨(R u28 Z1412 28),(R Z4983 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u46 Z2297 46),Z5585,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6264,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4672,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1791,Z5085,Z1791,Z1791⟩,⟨(R u121 Z2541 121),(R (R Z5684 u100 100) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3373,Z6660,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,Z5234,Z1963,Z1963⟩,⟨Z2677,Z5779,Z2677,Z2677⟩,⟨Z3633,Z6877,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z6905,(R u65 Z19 65)⟩,⟨(R u28 Z988 28),(R (R Z4827 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2010 71),Z5270,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2703,Z5806,Z2703,Z2703⟩⟩,⟨⟨Z267,(R (R Z3974 u12 12) u76 76),Z7269,Z267⟩,⟨Z1208,(R (R Z4891 u12 12) u76 76),Z1208,Z1208⟩,⟨Z2212,(R Z5382 u109 109),Z2212,Z2212⟩,⟨(R Z2876 u87 87),Z6016,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u65 Z427 65),Z4190,Z7813,(R u65 Z427 65)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5013 u109 109),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2406,Z5615,Z2406,Z2406⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z6372 u82 82),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4744 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R Z5136 u100 100),Z1830,Z1830⟩,⟨(R Z2611 u82 82),(R Z5709 u109 109),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3449,Z6731,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z6987,Z35⟩,⟨Z1027,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1027,Z1027⟩,⟨Z2047,Z5295,Z2047,Z2047⟩,⟨Z2757,(R Z5828 u109 109),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4014 u12 12) u76 76),(R Z7409 u82 82),(R u7 Z305 7)⟩,⟨Z1235,Z4910,Z1235,Z1235⟩,⟨Z2236,Z5410,Z2236,Z2236⟩,⟨Z2917,Z6092,Z2917,Z2917⟩⟩,⟨⟨(R Z487 u76 76),Z4292,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1706,Z5041,Z1706,Z1706⟩,⟨(R (R Z2449 u79 79) u109 109),Z5635,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6448,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4761 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1885,(R Z5169 u109 109),Z1885,Z1885⟩,⟨Z2643,Z5732,Z2643,Z2643⟩,⟨Z3506,Z6764,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3821,Z7065,(R Z87 u82 82)⟩,⟨Z1077,(R (R Z4859 u12 12) u76 76),Z1077,Z1077⟩,⟨(R Z2082 u100 100),Z5342,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z2815 126),Z5848,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R (R Z4044 u12 12) u76 76),(R Z7542 u82 82),Z334⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z4932,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2259,Z5552,Z2259,Z2259⟩,⟨(R u121 Z2953 121),Z6188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z603,Z4582,Z603,Z603⟩,⟨(R Z1760 u100 100),(R Z5065 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5667 u100 100),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3328,Z6612,Z3328,Z3328⟩⟩,⟨⟨Z882,(R (R Z4778 u12 12) u76 76),Z882,Z882⟩,⟨Z1924,Z5194,Z1924,Z1924⟩,⟨Z2664,(R Z5763 u109 109),Z2664,Z2664⟩,⟨Z3581,Z6816,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3859,Z7153,(R Z188 u76 76)⟩,⟨(R u7 Z1132 7),(R (R Z4875 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),Z5364,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2849,Z5869,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z366 71),Z4123,Z7626,(R u71 Z366 71)⟩,⟨Z1447,(R Z4992 u100 100),Z1447,Z1447⟩,⟨(R Z2321 u61 61),(R (R Z5590 u100 100) u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨Z657,Z4708,Z657,Z657⟩,⟨(R Z1813 u100 100),(R Z5107 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2548 121),(R Z5689 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3385,Z6680,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z972 28),(R (R Z4795 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1972 u110 110),(R Z5239 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2681,Z5784,Z2681,Z2681⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z6889,(R u1 Z5 1)⟩,⟨Z977,(R (R (R Z4814 u12 12) u76 76) u100 100),Z977,Z977⟩,⟨(R u7 Z1981 7),(R Z5256 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2686,(R Z5789 u109 109),Z2686,Z2686⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3866,Z7161,(R (R Z193 u76 76) u100 100)⟩,⟨(R u7 Z1148 7),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),Z5371,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2856,Z5964,Z2856,Z2856⟩⟩,⟨⟨Z386,(R Z4144 u100 100),Z7687,Z386⟩,⟨(R u95 Z1484 95),(R Z5000 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5596 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u57 Z3030 57),Z6304,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z683,Z4722,Z683,Z683⟩,⟨Z1819,Z5118,Z1819,Z1819⟩,⟨Z2576,(R Z5695 u100 100),Z2576,Z2576⟩,⟨Z3413,Z6696,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,Z6926,(R u65 Z24 65)⟩,⟨Z1006,(R (R Z4832 u12 12) u76 76),Z1006,Z1006⟩,⟨(R u71 Z2019 71),(R Z5277 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2714,Z5815,Z2714,Z2714⟩⟩,⟨⟨Z288,(R (R Z3984 u12 12) u76 76),Z7300,Z288⟩,⟨Z1223,(R (R Z4896 u12 12) u76 76),Z1223,Z1223⟩,⟨Z2222,(R Z5391 u109 109),Z2222,Z2222⟩,⟨Z2888,Z6032,Z2888,Z2888⟩⟩,⟨⟨Z440,Z4240,Z7828,Z440⟩,⟨(R u1 Z1666 1),(R Z5029 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2415,Z5621,Z2415,Z2415⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6396 u82 82),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4749 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1835,Z5142,Z1835,Z1835⟩,⟨Z2623,Z5714,Z2623,Z2623⟩,⟨Z3473,Z6740,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7047,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z4848 u12 12) u76 76) u100 100),Z1049,Z1049⟩,⟨Z2058,Z5306,Z2058,Z2058⟩,⟨Z2767,(R Z5833 u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4023 u12 12) u76 76),(R Z7496 u82 82),(R u7 Z312 7)⟩,⟨(R u121 Z1271 121),Z4916,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5519,Z2241,Z2241⟩,⟨(R Z2928 u128 128),Z6120,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z4462,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1726,Z5050,Z1726,Z1726⟩,⟨Z2454,Z5650,Z2454,Z2454⟩,⟨(R u95 Z3257 95),Z6484,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4766 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5174,Z1897,Z1897⟩,⟨Z2651,Z5737,Z2651,Z2651⟩,⟨Z3528,(R Z6779 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,Z7075,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4864 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z5349,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2826,Z5853,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),(R Z4076 u100 100),(R Z7550 u82 82),(R u7 Z339 7)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z4944 u109 109),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2280,Z5570,Z2280,Z2280⟩,⟨(R u121 Z2958 121),Z6224,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z620,(R Z4636 u109 109),Z620,Z620⟩,⟨Z1770,Z5071,Z1770,Z1770⟩,⟨Z2507,(R Z5673 u100 100),Z2507,Z2507⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4783 u12 12) u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u46 Z1933 46),Z5201,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2669,Z5768,Z2669,Z2669⟩,⟨Z3596,Z6861,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,Z6895,(R u1 Z12 1)⟩,⟨(R u28 Z981 28),(R (R Z4819 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),(R Z5260 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2691,(R Z5793 u109 109),Z2691,Z2691⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,Z7168,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R Z4884 u12 12) u76 76),Z1197,Z1197⟩,⟨Z2189,Z5375,Z2189,Z2189⟩,⟨Z2863,Z5980,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),Z4171,Z7726,(R u1 Z398 1)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5005,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5601,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u121 Z3047 121),Z6332,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4734 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1823,(R Z5128 u100 100),Z1823,Z1823⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5700 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3425,Z6712,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z6939,(R u65 Z28 65)⟩,⟨(R Z1019 u82 82),(R (R Z4836 u12 12) u76 76),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z2024,Z5284,Z2024,Z2024⟩,⟨(R Z2718 u100 100),(R Z5819 u109 109),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z292,(R (R Z3998 u12 12) u76 76),(R Z7317 u82 82),Z292⟩,⟨Z1227,(R (R Z4900 u12 12) u76 76),Z1227,Z1227⟩,⟨Z2226,(R Z5395 u109 109),Z2226,Z2226⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6048 u82 82),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z466 u12 12),Z4264,Z7843,(R Z466 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5033 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,(R Z5625 u109 109),Z2425,Z2425⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6420,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4754 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1839,Z5150,Z1839,Z1839⟩,⟨Z2631,(R Z5725 u109 109),Z2631,Z2631⟩,⟨Z3491,Z6744,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7052,(R u1 Z45 1)⟩,⟨(R Z1070 u87 87),(R (R Z4852 u12 12) u76 76),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2071,Z5310,Z2071,Z2071⟩,⟨(R u126 Z2800 126),(R Z5837 u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4030 u12 12) u76 76),(R Z7508 u82 82),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z4921,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z5535,Z2245,Z2245⟩,⟨(R u57 Z2941 57),Z6152,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4500 u100 100),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1744,Z5054,Z1744,Z1744⟩,⟨Z2463,(R Z5656 u100 100),Z2463,Z2463⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4771 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z5183,Z1909,Z1909⟩,⟨Z2657,Z5754,Z2657,Z2657⟩,⟨Z3546,(R Z6798 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z7111,Z141⟩,⟨Z1106,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1106,Z1106⟩,⟨(R u121 Z2123 121),(R (R Z5355 u100 100) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2834,Z5859,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),Z4104,(R Z7558 u82 82),(R u7 Z343 7)⟩,⟨(R u28 Z1405 28),Z4972,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5580,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4648 u109 109),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1788,(R Z5080 u109 109),Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R (R Z5680 u100 100) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3357,Z6648,Z3357,Z3357⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4788 u12 12) u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1956,Z5207,Z1956,Z1956⟩,⟨Z2673,Z5773,Z2673,Z2673⟩,⟨Z3617,Z6874,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z6899,(R u1 Z16 1)⟩,⟨(R u28 Z985 28),(R (R Z4824 u12 12) u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1996 7),Z5267,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2697,Z5797,Z2697,Z2697⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R Z7204 u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R (R Z4888 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2207,Z5379,Z2207,Z2207⟩,⟨(R Z2873 u87 87),Z6004,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u65 Z421 65),Z4180,Z7732,(R u65 Z421 65)⟩,⟨(R u95 (R (R Z1603 u79 79) u87 87) 95),Z5009,(R u95 (R (R Z1603 u79 79) u87 87) 95),(R u95 (R (R Z1603 u79 79) u87 87) 95)⟩,⟨Z2402,(R Z5609 u109 109),Z2402,Z2402⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6352 u82 82),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4741 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R Z5133 u100 100),Z1827,Z1827⟩,⟨Z2607,(R Z5704 u100 100),Z2607,Z2607⟩,⟨Z3443,(R Z6717 u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z6952 u82 82),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z4840 u12 12) u76 76) u100 100),Z1023,Z1023⟩,⟨Z2041,(R Z5290 u109 109),Z2041,Z2041⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5824 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4008 u12 12) u76 76),Z7396,Z296⟩,⟨(R Z1231 u87 87),Z4904,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2233,Z5400,Z2233,Z2233⟩,⟨Z2911,Z6076,Z2911,Z2911⟩⟩,⟨⟨Z484,(R Z4282 u109 109),Z7849,Z484⟩,⟨(R u65 Z1701 65),Z5038,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2433,(R Z5630 u109 109),Z2433,Z2433⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨Z804,(R (R Z4758 u12 12) u76 76),Z804,Z804⟩,⟨Z1873,(R Z5166 u109 109),Z1873,Z1873⟩,⟨Z2635,(R Z5729 u109 109),Z2635,Z2635⟩,⟨Z3501,Z6760,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7062,(R u65 Z66 65)⟩,⟨Z1074,(R (R Z4856 u12 12) u76 76),Z1074,Z1074⟩,⟨(R Z2078 u100 100),Z5333,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z2809 126),Z5844,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4038 u12 12) u76 76),(R Z7520 u82 82),(R u71 Z326 71)⟩,⟨(R u28 Z1291 28),(R Z4929 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2253,(R Z5543 u109 109),Z2253,Z2253⟩,⟨(R u121 Z2949 121),Z6172,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4524 u109 109),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1757,(R Z5061 u100 100),Z1757,Z1757⟩,⟨Z2487,(R Z5663 u100 100),Z2487,Z2487⟩,⟨Z3324,Z6528,Z3324,Z3324⟩⟩,⟨⟨Z875,(R (R Z4775 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1921 u109 109),Z5188,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2661,Z5760,Z2661,Z2661⟩,⟨Z3564,(R Z6804 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3841,Z7147,Z164⟩,⟨(R Z1126 u94 94),(R (R Z4872 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2137 46),(R Z5361 u100 100),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2840,Z5865,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R Z7565 u82 82),(R u71 Z363 71)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z4984,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u46 Z2299 46),Z5586,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6268,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,Z4693,Z652,Z652⟩,⟨Z1803,Z5086,Z1803,Z1803⟩,⟨(R u121 Z2542 121),(R (R Z5685 u100 100) u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3375,Z6664,Z3375,Z3375⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4792 u12 12) u76 76),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1966,(R Z5235 u100 100),Z1966,Z1966⟩,⟨Z2678,Z5780,Z2678,Z2678⟩,⟨Z3642,Z6879,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6906,(R u65 Z20 65)⟩,⟨Z989,(R (R Z4828 u12 12) u76 76),Z989,Z989⟩,⟨(R u71 Z2012 71),Z5273,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2705,Z5809,Z2705,Z2705⟩⟩,⟨⟨Z268,(R (R Z3976 u12 12) u76 76),Z7275,Z268⟩,⟨Z1219,(R (R Z4892 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2216,Z5383,Z2216,Z2216⟩,⟨(R Z2877 u87 87),Z6020,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u65 Z428 65),Z4192,Z7823,(R u65 Z428 65)⟩,⟨(R u95 Z1640 95),Z5014,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2407,Z5616,Z2407,Z2407⟩,⟨Z3071,(R Z6376 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4745 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5137 u100 100),Z1831,Z1831⟩,⟨(R Z2612 u82 82),Z5710,(R Z2612 u82 82),(R Z2612 u82 82)⟩,⟨Z3469,Z6732,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7012,(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z4844 u12 12) u76 76) u100 100),Z1032,Z1032⟩,⟨Z2052,Z5296,Z2052,Z2052⟩,⟨Z2758,(R Z5829 u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7480,(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z4911,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z5413,Z2237,Z2237⟩,⟨Z2920,Z6100,Z2920,Z2920⟩⟩,⟨⟨(R Z488 u76 76),Z4304,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,Z5045,Z1712,Z1712⟩,⟨(R (R Z2450 u79 79) u109 109),Z5637,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6452,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4762 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1888,(R Z5170 u109 109),Z1888,Z1888⟩,⟨Z2645,Z5733,Z2645,Z2645⟩,⟨Z3517,(R Z6765 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,Z7066,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R (R Z4860 u12 12) u76 76) u109 109),Z1079,Z1079⟩,⟨Z2083,Z5343,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z5849,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4046 u12 12) u76 76),(R Z7544 u82 82),(R u7 Z335 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4933,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2265 u12 12),(R Z5559 u109 109),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u121 Z2954 121),Z6192,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z606,Z4586,Z606,Z606⟩,⟨(R Z1761 u100 100),Z5066,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5668 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3331,Z6620,Z3331,Z3331⟩⟩,⟨⟨Z884,(R (R Z4779 u12 12) u76 76),Z884,Z884⟩,⟨Z1925,(R Z5196 u100 100),Z1925,Z1925⟩,⟨Z2665,(R Z5764 u109 109),Z2665,Z2665⟩,⟨Z3585,Z6818,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3860,Z7155,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z5365 u109 109),Z2164,Z2164⟩,⟨Z2850,Z5871,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z367 71),Z4124,Z7627,(R u71 Z367 71)⟩,⟨Z1464,(R (R Z4994 u100 100) u109 109),Z1464,Z1464⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5591 u100 100),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u57 Z3019 57),Z6288,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z663,Z4709,Z663,Z663⟩,⟨(R Z1814 u100 100),Z5108,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2550 121),(R Z5690 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3386,Z6684,Z3386,Z3386⟩⟩,⟨⟨Z973,(R (R Z4796 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1974 u110 110),Z5240,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2682,Z5785,Z2682,Z2682⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z6890,(R u1 Z6 1)⟩,⟨(R u28 Z978 28),(R (R Z4815 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),(R Z5257 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2688,(R Z5790 u109 109),Z2688,Z2688⟩⟩,⟨⟨Z194,Z3868,Z7163,Z194⟩,⟨Z1182,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1182,Z1182⟩,⟨(R Z2185 u110 110),Z5372,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2857,Z5968,Z2857,Z2857⟩⟩,⟨⟨Z387,(R Z4160 u109 109),Z7708,Z387⟩,⟨(R u95 Z1485 95),Z5002,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5597 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u57 Z3032 57),Z6308,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z689,Z4728,Z689,Z689⟩,⟨Z1820,(R Z5119 u109 109),Z1820,Z1820⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5696 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3415,Z6700,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,Z6928,(R u65 Z25 65)⟩,⟨Z1015,(R (R Z4833 u12 12) u76 76),Z1015,Z1015⟩,⟨(R u71 Z2021 71),Z5278,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2715 u100 100),Z5816,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z289,(R (R Z3986 u12 12) u76 76),Z7301,Z289⟩,⟨Z1224,(R (R Z4897 u12 12) u76 76),Z1224,Z1224⟩,⟨Z2223,(R Z5392 u109 109),Z2223,Z2223⟩,⟨Z2897,Z6036,Z2897,Z2897⟩⟩,⟨⟨Z459,Z4244,Z7829,Z459⟩,⟨(R u1 Z1672 1),(R Z5030 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2417,Z5622,Z2417,Z2417⟩,⟨(R Z3121 u92 92),(R Z6400 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4750 u12 12) u76 76),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1836,Z5146,Z1836,Z1836⟩,⟨Z2625,Z5715,Z2625,Z2625⟩,⟨Z3475,Z6741,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7048,(R u1 Z41 1)⟩,⟨Z1054,(R (R Z4849 u12 12) u76 76),Z1054,Z1054⟩,⟨Z2059,Z5307,Z2059,Z2059⟩,⟨Z2769,(R Z5834 u109 109),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4024 u12 12) u76 76),(R Z7498 u82 82),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4918,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,(R Z5528 u100 100),Z2242,Z2242⟩,⟨(R Z2929 u128 128),Z6124,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z493,(R Z4469 u100 100),Z493,Z493⟩,⟨Z1729,Z5051,Z1729,Z1729⟩,⟨(R u46 Z2458 46),Z5652,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3258 u128 128),Z6488,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4767 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5175,Z1898,Z1898⟩,⟨Z2652,Z5741,Z2652,Z2652⟩,⟨Z3530,(R Z6793 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,Z7076,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4865 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z5350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2827,Z5854,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z340 7),Z4080,(R Z7551 u82 82),(R u7 Z340 7)⟩,⟨(R u95 (R u91 Z1385 91) 95),Z4945,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R Z2289 u100 100),Z5577,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z621,(R Z4640 u109 109),Z621,Z621⟩,⟨Z1771,Z5072,Z1771,Z1771⟩,⟨(R u57 Z2509 57),(R Z5674 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3352,Z6636,Z3352,Z3352⟩⟩,⟨⟨Z940,(R (R Z4785 u12 12) u76 76),Z940,Z940⟩,⟨Z1937,Z5203,Z1937,Z1937⟩,⟨Z2670,Z5770,Z2670,Z2670⟩,⟨Z3613,Z6864,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z6896,(R u1 Z13 1)⟩,⟨Z982,(R (R Z4821 u12 12) u76 76),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5261,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2693,(R Z5794 u109 109),Z2693,Z2693⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,Z7169,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1198,(R (R Z4885 u12 12) u76 76),Z1198,Z1198⟩,⟨Z2194,Z5376,Z2194,Z2194⟩,⟨Z2865,Z5984,Z2865,Z2865⟩⟩,⟨⟨Z410,Z4172,Z7728,Z410⟩,⟨(R u95 Z1583 95),Z5006,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5604,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6340,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4735 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1824,(R (R Z5130 u100 100) u109 109),Z1824,Z1824⟩,⟨Z2589,(R Z5701 u100 100),Z2589,Z2589⟩,⟨Z3427,Z6713,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,Z6940,(R u65 Z29 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z4837 u12 12) u76 76),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2030,(R Z5285 u109 109),Z2030,Z2030⟩,⟨Z2719,(R Z5820 u109 109),Z2719,Z2719⟩⟩,⟨⟨Z293,(R (R Z4000 u12 12) u76 76),Z7374,Z293⟩,⟨Z1228,(R (R Z4901 u12 12) u76 76),Z1228,Z1228⟩,⟨Z2228,(R Z5396 u109 109),Z2228,Z2228⟩,⟨(R (R Z2904 u54 54) u64 64),Z6052,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z472,(R Z4268 u100 100),Z7844,Z472⟩,⟨(R u65 Z1695 65),(R Z5034 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,(R Z5626 u109 109),Z2426,Z2426⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6424,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z798,(R (R Z4755 u12 12) u76 76),Z798,Z798⟩,⟨Z1841,Z5151,Z1841,Z1841⟩,⟨Z2632,(R Z5726 u109 109),Z2632,Z2632⟩,⟨Z3495,Z6745,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z7056,(R u65 Z62 65)⟩,⟨(R Z1071 u87 87),(R (R Z4853 u12 12) u76 76),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2072,Z5311,Z2072,Z2072⟩,⟨(R u126 Z2803 126),Z5841,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4031 u12 12) u76 76),(R Z7514 u82 82),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z4925 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z5537,Z2247,Z2247⟩,⟨(R u57 Z2946 57),Z6154,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4506 u100 100),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1746,Z5056,Z1746,Z1746⟩,⟨(R u46 Z2469 46),(R Z5657 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3320,Z6516,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1918 u109 109),Z5184,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2658,Z5757,Z2658,Z2658⟩,⟨Z3547,(R Z6799 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3835,Z7124,Z160⟩,⟨Z1118,(R (R Z4869 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z5356 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2836,Z5860,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4105,(R Z7559 u82 82),(R u7 Z344 7)⟩,⟨(R u28 Z1407 28),Z4975,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5581,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4656,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1789,Z5081,Z1789,Z1789⟩,⟨(R u121 Z2535 121),(R (R Z5682 u100 100) u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3359,Z6652,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4789 u12 12) u76 76),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1957,Z5230,Z1957,Z1957⟩,⟨Z2674,Z5777,Z2674,Z2674⟩,⟨Z3619,Z6875,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,Z6900,(R u1 Z17 1)⟩,⟨Z986,(R (R Z4825 u12 12) u76 76),Z986,Z986⟩,⟨(R u7 Z1997 7),Z5268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2699,Z5799,Z2699,Z2699⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R Z7207 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1206,(R (R Z4889 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2208,Z5380,Z2208,Z2208⟩,⟨(R Z2874 u87 87),Z6008,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z422 65),Z4188,Z7808,(R u65 Z422 65)⟩,⟨Z1606,Z5010,Z1606,Z1606⟩,⟨Z2404,Z5613,Z2404,Z2404⟩,⟨(R u121 Z3058 121),(R Z6356 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4742 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,(R Z5134 u100 100),Z1828,Z1828⟩,⟨(R Z2608 u82 82),(R Z5705 u100 100),(R Z2608 u82 82),(R Z2608 u82 82)⟩,⟨Z3445,Z6719,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R Z6957 u82 82),(R u65 Z33 65)⟩,⟨Z1024,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z1024,Z1024⟩,⟨Z2042,(R Z5291 u109 109),Z2042,Z2042⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5826 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R (R Z4010 u12 12) u76 76),(R Z7398 u82 82),Z297⟩,⟨(R Z1232 u87 87),Z4905,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2234,Z5401,Z2234,Z2234⟩,⟨Z2914,Z6080,Z2914,Z2914⟩⟩,⟨⟨Z485,(R Z4284 u109 109),Z7850,Z485⟩,⟨(R u65 Z1703 65),Z5039,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,(R Z5631 u109 109),Z2435,Z2435⟩,⟨(R (R Z3232 u61 61) u64 64),Z6440,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4759 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1876,(R Z5167 u109 109),Z1876,Z1876⟩,⟨Z2640,(R Z5730 u109 109),Z2640,Z2640⟩,⟨Z3503,Z6761,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z7063,(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R (R Z4857 u12 12) u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2079 u100 100),(R Z5340 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z2812 126),Z5846,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4040 u12 12) u76 76),(R Z7539 u82 82),(R u71 Z329 71)⟩,⟨(R u28 Z1302 28),Z4930,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,Z5544,Z2254,Z2254⟩,⟨(R u121 Z2950 121),Z6176,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨Z1758,Z5063,Z1758,Z1758⟩,⟨Z2489,(R (R Z5664 u100 100) u109 109),Z2489,Z2489⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩,⟨⟨Z877,(R (R (R Z4776 u12 12) u76 76) u109 109),Z877,Z877⟩,⟨(R Z1922 u109 109),Z5189,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2662,(R Z5761 u109 109),Z2662,Z2662⟩,⟨Z3568,Z6807,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3854,Z7148,(R Z165 u12 12)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4873 u12 12) u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u46 Z2147 46),(R Z5362 u100 100),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2846,Z5866,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z364 71),Z4120,(R Z7566 u82 82),(R u71 Z364 71)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z4985,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u46 Z2304 46),(R Z5588 u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6272,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z4696,Z653,Z653⟩,⟨Z1805,Z5087,Z1805,Z1805⟩,⟨(R u121 Z2544 121),(R (R Z5686 u100 100) u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3382,Z6668,Z3382,Z3382⟩⟩,⟨⟨Z970,(R (R Z4793 u12 12) u76 76),Z970,Z970⟩,⟨Z1969,Z5237,Z1969,Z1969⟩,⟨Z2679,Z5782,Z2679,Z2679⟩,⟨Z3644,Z6882,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6920,(R u65 Z21 65)⟩,⟨(R u28 Z990 28),(R (R Z4829 u12 12) u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2013 71),Z5274,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2707,Z5810,Z2707,Z2707⟩⟩,⟨⟨Z269,(R (R Z3978 u12 12) u76 76),Z7291,Z269⟩,⟨Z1220,(R (R Z4893 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2217,Z5387,Z2217,Z2217⟩,⟨Z2878,Z6024,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4200,Z7825,(R u65 Z430 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5019,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2408,(R Z5617 u109 109),Z2408,Z2408⟩,⟨(R u28 Z3091 28),(R Z6380 u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z758,(R (R Z4746 u12 12) u76 76),Z758,Z758⟩,⟨Z1832,Z5138,Z1832,Z1832⟩,⟨Z2613,Z5711,Z2613,Z2613⟩,⟨Z3470,Z6733,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7030,(R u1 Z37 1)⟩,⟨Z1038,(R (R (R Z4845 u12 12) u76 76) u100 100),Z1038,Z1038⟩,⟨Z2053,Z5303,Z2053,Z2053⟩,⟨Z2761,(R Z5830 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7482,(R u7 Z308 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4913 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2238,Z5414,Z2238,Z2238⟩,⟨Z2923,Z6104,Z2923,Z2923⟩⟩,⟨⟨(R Z489 u76 76),Z4312,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1715,Z5047,Z1715,Z1715⟩,⟨(R (R Z2451 u79 79) u109 109),Z5643,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3254,Z6468,Z3254,Z3254⟩⟩,⟨⟨Z811,(R (R Z4763 u12 12) u76 76),Z811,Z811⟩,⟨Z1893,(R Z5171 u109 109),Z1893,Z1893⟩,⟨Z2646,Z5734,Z2646,Z2646⟩,⟨Z3519,Z6767,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,Z7067,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4861 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5344 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z5850,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4048 u12 12) u76 76),(R Z7545 u82 82),(R u7 Z336 7)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z4935,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2269,(R Z5562 u109 109),Z2269,Z2269⟩,⟨(R u121 Z2955 121),Z6208,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,(R Z4624 u109 109),Z609,Z609⟩,⟨(R Z1762 u100 100),Z5068,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5669 u100 100),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3333,Z6622,Z3333,Z3333⟩⟩,⟨⟨Z885,(R (R Z4780 u12 12) u76 76),Z885,Z885⟩,⟨(R u46 Z1926 46),Z5198,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2666,(R Z5765 u109 109),Z2666,Z2666⟩,⟨Z3586,Z6836,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3861,Z7156,(R Z190 u100 100)⟩,⟨(R u7 Z1139 7),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z5366,Z2166,Z2166⟩,⟨Z2852,Z5872,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z368 71),Z4128,Z7671,(R u71 Z368 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z4995 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5593 u100 100),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4712,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1815 u100 100),Z5110,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2551 121),(R Z5691 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3388,Z6688,Z3388,Z3388⟩⟩,⟨⟨Z974,(R (R Z4797 u12 12) u76 76),Z974,Z974⟩,⟨(R Z1975 u110 110),Z5245,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2683,Z5786,Z2683,Z2683⟩,⟨Z3651,Z6886,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z6893,(R u1 Z7 1)⟩,⟨(R u28 Z979 28),(R (R Z4816 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1986 7),Z5258,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2689,(R Z5791 u109 109),Z2689,Z2689⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z7165,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R (R Z4882 u12 12) u76 76) u109 109),Z1193,Z1193⟩,⟨(R Z2187 u110 110),Z5373,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2859,Z5972,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4164,Z7723,(R u1 Z389 1)⟩,⟨(R u95 Z1487 95),Z5003,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5599,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u121 Z3045 121),Z6324,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4730,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1821,Z5124,Z1821,Z1821⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5698 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3422,Z6704,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z6934,(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z4834 u12 12) u76 76),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2022 71),Z5281,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2716 u100 100),(R Z5817 u109 109),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z290,(R (R Z3988 u12 12) u76 76),Z7303,Z290⟩,⟨Z1225,(R (R Z4898 u12 12) u76 76),Z1225,Z1225⟩,⟨Z2224,(R Z5393 u109 109),Z2224,Z2224⟩,⟨(R (R Z2899 u54 54) u64 64),Z6040,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4246,Z7831,(R Z461 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5031 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z5623,Z2418,Z2418⟩,⟨(R (R Z3123 u92 92) u128 128),Z6404,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z782,(R (R Z4751 u12 12) u76 76),Z782,Z782⟩,⟨Z1837,Z5148,Z1837,Z1837⟩,⟨Z2626,Z5716,Z2626,Z2626⟩,⟨Z3488,Z6742,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7050,(R u1 Z42 1)⟩,⟨Z1056,(R (R Z4850 u12 12) u76 76),Z1056,Z1056⟩,⟨Z2064,Z5308,Z2064,Z2064⟩,⟨Z2770,(R Z5835 u109 109),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4026 u12 12) u76 76),(R Z7499 u82 82),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4919,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2243,(R Z5530 u100 100),Z2243,Z2243⟩,⟨(R Z2930 u128 128),Z6128,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4484 u100 100) u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1735,Z5052,Z1735,Z1735⟩,⟨Z2459,(R Z5653 u100 100),Z2459,Z2459⟩,⟨Z3317,Z6492,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4768 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z5177,Z1900,Z1900⟩,⟨Z2655,Z5750,Z2655,Z2655⟩,⟨Z3534,(R Z6794 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,Z7078,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4866 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5352 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2830,Z5855,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),(R Z4092 u109 109),(R Z7553 u82 82),(R u7 Z341 7)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z4946,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5578,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z625,(R Z4641 u109 109),Z625,Z625⟩,⟨Z1773,(R Z5076 u100 100),Z1773,Z1773⟩,⟨(R u57 Z2512 57),(R Z5678 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3353,Z6640,Z3353,Z3353⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4786 u12 12) u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,Z5204,Z1951,Z1951⟩,⟨Z2671,Z5771,Z2671,Z2671⟩,⟨Z3615,Z6865,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z6897,(R u1 Z14 1)⟩,⟨Z983,(R (R Z4822 u12 12) u76 76),Z983,Z983⟩,⟨(R u7 Z1993 7),Z5264,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,(R Z5795 u109 109),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,Z7170,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1203,(R (R Z4886 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2198,Z5377,Z2198,Z2198⟩,⟨Z2868,Z5988,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),Z4176,Z7729,(R u65 Z415 65)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5007,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u46 Z2370 46),Z5606,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u121 Z3055 121),Z6344,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4738 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1825,(R Z5131 u100 100),Z1825,Z1825⟩,⟨Z2592,(R Z5702 u100 100),Z2592,Z2592⟩,⟨Z3428,Z6715,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z6942,(R u65 Z30 65)⟩,⟨(R Z1021 u92 92),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2036,(R Z5287 u109 109),Z2036,Z2036⟩,⟨Z2735,(R Z5821 u109 109),Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R (R Z4002 u12 12) u76 76) u100 100),Z7380,Z294⟩,⟨(R Z1229 u87 87),(R (R Z4902 u12 12) u76 76),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2230,Z5397,Z2230,Z2230⟩,⟨Z2905,Z6056,Z2905,Z2905⟩⟩,⟨⟨Z473,Z4272,Z7845,Z473⟩,⟨(R u65 Z1698 65),(R Z5035 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,(R Z5628 u109 109),Z2427,Z2427⟩,⟨(R u126 Z3197 126),Z6428,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z799,(R (R (R Z4756 u12 12) u76 76) u100 100),Z799,Z799⟩,⟨Z1843,Z5158,Z1843,Z1843⟩,⟨Z2633,(R Z5727 u109 109),Z2633,Z2633⟩,⟨Z3498,Z6747,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7060,(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),(R (R Z4854 u12 12) u76 76),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2076,Z5312,Z2076,Z2076⟩,⟨(R u126 Z2806 126),Z5842,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4032 u12 12) u76 76),(R Z7515 u82 82),(R u71 Z319 71)⟩,⟨Z1288,Z4926,Z1288,Z1288⟩,⟨Z2248,Z5538,Z2248,Z2248⟩,⟨(R u57 Z2947 57),Z6156,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4512 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1755,Z5057,Z1755,Z1755⟩,⟨Z2472,(R Z5660 u100 100),Z2472,Z2472⟩,⟨Z3321,Z6520,Z3321,Z3321⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4773 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1919 u109 109),Z5186,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2659,Z5758,Z2659,Z2659⟩,⟨Z3550,(R Z6801 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3839,Z7145,(R Z162 u12 12)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4870 u12 12) u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2131 u109 109),(R Z5358 u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2837,Z5863,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4108,(R Z7560 u82 82),(R u71 Z361 71)⟩,⟨(R u28 Z1409 28),Z4977,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5583,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2964 121),Z6252,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4660,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1790,Z5084,Z1790,Z1790⟩,⟨(R u121 Z2538 121),(R (R Z5683 u100 100) u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4790 u12 12) u76 76),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1962,Z5231,Z1962,Z1962⟩,⟨Z2675,Z5778,Z2675,Z2675⟩,⟨Z3620,Z6876,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z6903 u82 82),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2007 71),(R Z5269 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2701,Z5800,Z2701,Z2701⟩⟩,⟨⟨Z247,(R Z3927 u100 100),Z7227,Z247⟩,⟨Z1207,(R (R Z4890 u12 12) u76 76),Z1207,Z1207⟩,⟨Z2210,Z5381,Z2210,Z2210⟩,⟨(R Z2875 u87 87),Z6012,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u65 Z424 65),Z4189,Z7810,(R u65 Z424 65)⟩,⟨(R u28 Z1623 28),Z5011,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2405,Z5614,Z2405,Z2405⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6360 u82 82),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5135 u100 100),Z1829,Z1829⟩,⟨(R Z2610 u82 82),(R Z5706 u100 100),(R Z2610 u82 82),(R Z2610 u82 82)⟩,⟨Z3446,Z6720,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z6985,(R u65 Z34 65)⟩,⟨Z1025,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1025,Z1025⟩,⟨Z2044,Z5292,Z2044,Z2044⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5827 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4012 u12 12) u76 76),(R Z7403 u82 82),(R u7 Z304 7)⟩,⟨(R Z1233 u87 87),(R Z4909 u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2235,Z5409,Z2235,Z2235⟩,⟨Z2916,Z6084,Z2916,Z2916⟩⟩,⟨⟨Z486,Z4288,Z7851,Z486⟩,⟨(R u65 Z1704 65),Z5040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2444,Z5632,Z2444,Z2444⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6444,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4760 u12 12) u76 76) u109 109),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1879,(R Z5168 u109 109),Z1879,Z1879⟩,⟨Z2642,(R Z5731 u109 109),Z2642,Z2642⟩,⟨Z3505,Z6762,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7064,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z4858 u12 12) u76 76),Z1076,Z1076⟩,⟨(R Z2081 u100 100),Z5341,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2813 126),Z5847,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4042 u12 12) u76 76),(R Z7541 u82 82),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4931,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2256,(R Z5551 u109 109),Z2256,Z2256⟩,⟨(R u121 Z2951 121),(R Z6180 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z602,(R Z4560 u109 109),Z602,Z602⟩,⟨(R Z1759 u100 100),Z5064,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2498,(R Z5665 u100 100),Z2498,Z2498⟩,⟨Z3327,Z6604,Z3327,Z3327⟩⟩,⟨⟨Z879,(R (R Z4777 u12 12) u76 76),Z879,Z879⟩,⟨(R Z1923 u109 109),Z5191,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2663,(R Z5762 u109 109),Z2663,Z2663⟩,⟨Z3570,Z6813,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3858,Z7152,(R Z166 u12 12)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z4874 u12 12) u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u46 Z2154 46),Z5363,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2848,Z5868,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z365 71),Z4121,Z7586,(R u71 Z365 71)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z4991 u100 100),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2310,(R Z5589 u100 100),Z2310,Z2310⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6276,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z654,Z4700,Z654,Z654⟩,⟨Z1808,(R Z5103 u100 100),Z1808,Z1808⟩,⟨(R u121 Z2547 121),(R Z5688 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨Z971,(R (R Z4794 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1971 u110 110),Z5238,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2680,Z5783,Z2680,Z2680⟩,⟨Z3645,Z6883,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z6924,(R u65 Z22 65)⟩,⟨Z1002,(R (R (R Z4830 u12 12) u76 76) u109 109),Z1002,Z1002⟩,⟨(R u71 Z2016 71),Z5275,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2710,Z5812,Z2710,Z2710⟩⟩,⟨⟨Z270,(R (R Z3980 u12 12) u76 76),Z7295,Z270⟩,⟨Z1221,(R (R Z4894 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2219,Z5389,Z2219,Z2219⟩,⟨Z2884,Z6028,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),Z7826,(R u65 Z431 65)⟩,⟨Z1659,Z5022,Z1659,Z1659⟩,⟨Z2411,Z5618,Z2411,Z2411⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6384 u82 82),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z774,(R (R Z4747 u12 12) u76 76),Z774,Z774⟩,⟨Z1833,(R Z5140 u109 109),Z1833,Z1833⟩,⟨Z2619,Z5712,Z2619,Z2619⟩,⟨Z3471,(R Z6734 u82 82),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7037,(R u1 Z38 1)⟩,⟨Z1041,(R (R (R Z4846 u12 12) u76 76) u100 100),Z1041,Z1041⟩,⟨Z2054,Z5304,Z2054,Z2054⟩,⟨Z2764,(R Z5831 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4021 u12 12) u76 76),Z7484,(R u7 Z309 7)⟩,⟨(R u121 Z1268 121),Z4914,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z5415,Z2239,Z2239⟩,⟨(R Z2925 u128 128),Z6108,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4392 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1723,Z5048,Z1723,Z1723⟩,⟨(R Z2452 u79 79),Z5644,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u95 Z3255 95),Z6472,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4764 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5172,Z1894,Z1894⟩,⟨Z2647,Z5735,Z2647,Z2647⟩,⟨Z3521,Z6775,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,Z7070,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4862 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5345,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2821,Z5851,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R Z7547 u82 82),(R u7 Z337 7)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z4941,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2271,(R Z5564 u109 109),Z2271,Z2271⟩,⟨(R u121 Z2956 121),Z6212,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,(R Z4632 u109 109),Z615,Z615⟩,⟨(R Z1764 u100 100),Z5069,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2505 u128 128),(R Z5671 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3335,Z6624,Z3335,Z3335⟩⟩,⟨⟨Z887,(R (R Z4781 u12 12) u76 76),Z887,Z887⟩,⟨Z1928,Z5199,Z1928,Z1928⟩,⟨Z2667,(R Z5766 u109 109),Z2667,Z2667⟩,⟨Z3589,Z6858,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3862,Z7158,(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z5369,Z2171,Z2171⟩,⟨Z2853,Z5956,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z369 71),Z4136,Z7672,(R u71 Z369 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z4997 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5594 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u57 Z3021 57),(R Z6296 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z679,Z4714,Z679,Z679⟩,⟨(R Z1816 u100 100),Z5114,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2556,(R Z5692 u100 100),Z2556,Z2556⟩,⟨Z3390,Z6692,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z975 28),(R (R Z4798 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1976 u110 110),(R Z5248 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2684,Z5787,Z2684,Z2684⟩,⟨Z3653,(R Z6887 u82 82),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42499 ok42499)
