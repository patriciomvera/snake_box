import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 102266662387868) (lf 8486529212276024311894) (lf 102266662387868) (lf 102266662387868)) (lf 193520556818512)) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399685) (lf 5903624713299868942348) (lf 5436399685) (lf 5436399685)) (lf 7047258153)) (node (node (lf 10134659219) (lf 12483387450) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654346) (lf 9371954894725486215220) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 6272640665065582018582) (lf 16040845519) (lf 16040845519)) (lf 135255098540210)) (node (node (lf 2214797333) (lf 8855211858086892765208) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (lf 118211661586583) (lf 3326231))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 7822194198753371848744) (lf 88521357631641) (lf 88521357631641)) (node (lf 1144019321196232862) (lf 8486529217773582450784) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15504007331)) (node (node (lf 7527046286980775231620) (lf 10201686040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875314855) (lf 9371900847131911159852) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 675616916899020812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076833871)) (node (node (lf 46732801187861) (lf 15033491552) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686285) (lf 12214681654) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353681) (lf 7453205266386399789082) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 125358687682646) (lf 99517816152213) (lf 99517816152213)) (lf 50033349713947) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 9371783751342576058408) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 5682263782215928414216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135)) (node (node (lf 1302667) (lf 837761898996252712) (lf 1302667) (lf 1302667)) (node (lf 57727649128487) (lf 116560312827956) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495239061920104516) (lf 7453250294686092181516) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 9372026984762097385646)) (node (node (lf 7822230218758660702340) (lf 1026937272601968724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 1035927976967716918) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 792724800862027814) (lf 14430134467) (lf 14430134467)) (lf 140203773386943)) (node (node (lf 8043618171440365453450) (lf 8043537106642709839900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322663) (lf 126459138850916) (lf 135802505322663) (lf 135802505322663)) (lf 53332690001999) (lf 3260721))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 8486466136592473571368) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 720650714149552136) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1108016365720846534)) (node (node (lf 5436088337) (lf 1080958477629521964) (lf 5436088337) (lf 5436088337)) (node (lf 97318121824393) (lf 8043735278220454035508) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 7305604288900155785236) (lf 7449747535) (lf 7449747535)) (lf 1007735)) (node (node (lf 100615985488019) (lf 1080990363735162982) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914660876304) (lf 7896161328929044070458) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1761367) (lf 3260681)) (node (node (lf 720662262378037388) (lf 9371765730346996776988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 1035940071595622476) (lf 1531963) (lf 1531963)) (lf 140202833862815) (lf 3244351)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 8043744272225569259548) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070564040734) (lf 1035945569153761366) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15101321377)) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412526037914533249156) (lf 116559775957036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436399625) (lf 6493920523659648335884) (lf 5436399625) (lf 5436399625)) (lf 860201)) (node (node (lf 10403111059) (lf 1080966174479351866) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 7305793441184017317910) (lf 7583965263) (lf 7583965263)) (lf 974935)) (node (node (lf 10268893333) (lf 8486313005409049673752) (lf 10268893333) (lf 10268893333)) (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (lf 15101255893) (lf 3375389))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 123705863938201) (lf 774711501998358568) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (lf 57731139018789)) (node (node (lf 647185) (lf 774704907143184412) (lf 647185) (lf 647185)) (node (lf 6715398561535624495238) (lf 981879283881033772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 7231817308207136849932) (lf 120410416455883) (lf 120410416455883)) (lf 110621361574202983892762670)) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 7896161326730020814902) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 7305703374689027883040) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1040507)) (node (node (lf 87421711769747) (lf 8855355973274968883224) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405335) (lf 139652339056726) (lf 3691405335) (lf 3691405335)) (lf 12765696388194831515674) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (node (lf 6778691653) (lf 7305577260705321746440) (lf 6778691653) (lf 6778691653)) (lf 108203214782563847118798918)) (node (node (lf 1433735) (lf 11275427880) (lf 1433735) (lf 1433735)) (node (lf 3288670245) (lf 125356405981236) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 792710507210866700) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913457)) (node (node (lf 30238650343447) (lf 1144031961552699403) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 112162668904506) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 891803992664358950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203706269886)) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161190) (lf 15435907174) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105784551419033653416149022) (lf 3506485))) (node (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119098552483) (lf 8486529186987256873000) (lf 95119098552483) (lf 95119098552483)) (node (lf 6912860231) (lf 6494001586253917896712) (lf 6912860231) (lf 6912860231)) (lf 1108016365720617126)) (node (node (lf 11879456909) (lf 918833289358835764) (lf 11879456909) (lf 11879456909)) (node (lf 792726454291169416) (lf 954862084163272756) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 8781343814799604269076) (lf 6375989319) (lf 6375989319)) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 8412417942723020161048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318390276241) (lf 8412679170193105797178) (lf 97318390276241) (lf 97318390276241)) (lf 12618104419007622332438) (lf 3244301)) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 11585104749883086422042) (lf 1144026463994724428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699612367) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 53328528793629) (lf 8855419025868775440412) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 8486511200076538052698) (lf 140200551866551) (lf 140200551866551)) (lf 1859683)) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 125355869110316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 7453151215494289850380) (lf 7046995977) (lf 7046995977)) (lf 13355992209000575352874)) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 1351106279510458404) (lf 9371783759039157452854) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096337) (lf 891795196571336726) (lf 7584096337) (lf 7584096337)) (lf 7986798679)) (node (node (lf 10805780629) (lf 9371765728147973521432) (lf 10805780629) (lf 10805780629)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (lf 15034138836) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 100066832859176) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13624713411) (lf 666609718919331852) (lf 13624713411) (lf 13624713411)) (lf 1603336999258325028)) (node (node (lf 647199) (lf 10470121500) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 1026915280154820652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300426) (lf 6125039685380314759180) (lf 981897982156300426) (lf 981897982156300426)) (lf 140203907735759)) (node (node (lf 99516071190661) (lf 1138794) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154468903) (lf 8412679167994082541622) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 891800694129475616) (lf 6107603027) (lf 6107603027)) (lf 3113082)) (node (node (lf 120409073885339) (lf 954846691000483864) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680295) (lf 14630600794) (lf 34638307680295) (lf 34638307680295)) (lf 122060489244874) (lf 3244331))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 11275157544) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 7231799291609604079624) (lf 125908377182403) (lf 125908377182403)) (lf 108203214782563297027211302)) (node (node (lf 1695919) (lf 1080956277062172679) (lf 1695919) (lf 1695919)) (node (lf 7046766629) (lf 139650057355316) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 7231799298206673846292) (lf 936861435992506508) (lf 936861435992506508)) (lf 1657386792662138928)) (node (node (lf 84023517546404981246148614) (lf 1080983766665396314) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681647124) (lf 882802290967740464) (lf 186922681647124) (lf 186922681647124)) (lf 3227907)) (node (node (lf 1279039888305635340) (lf 98966515908636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653868811560468630) (lf 17046683754) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195735) (lf 3277113))) (node (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 9371981909726180720680) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 7305793433487435923464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274597)) (node (node (lf 14026940553) (lf 1035926879670681652) (lf 14026940553) (lf 14026940553)) (node (lf 1400875) (lf 8412679166894570913844) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7305631310497920057364) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 1253401) (lf 6346436649659320827928) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 981886980462428218) (lf 797232803100295312) (lf 797232803100295312)) (lf 14430134423) (lf 3260687)) (node (node (lf 6375596059) (lf 125354795368476) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 8855419056655101018196) (lf 105015911211163) (lf 105015911211163)) (lf 9371954918371161194702) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 1080949679992946716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551833759) (lf 8855473103149164445786) (lf 140200551833759) (lf 140200551833759)) (lf 15504023779)) (node (node (lf 112711552966797) (lf 810731504870522904) (lf 112711552966797) (lf 112711552966797)) (node (lf 100616656707747) (lf 139649520484396) (lf 100616656707747) (lf 100616656707747)) (node (lf 1477237857751433224) (lf 8781316788803793485836) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 14362435670) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 119858981978166) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 6272613645666841002010) (lf 132506252353743) (lf 132506252353743)) (lf 17114783959)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (node (lf 3557187621) (lf 131955623329876) (lf 3557187621) (lf 3557187621)) (lf 15034122392) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 8486322021404397453352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (lf 15369781412)) (node (node (lf 1187975) (lf 85771235967004) (lf 1187975) (lf 1187975)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 7453205258689818394636) (lf 44535388921925) (lf 44535388921925)) (lf 1144046262788341966)) (node (node (lf 117110136283269) (lf 17046790270) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449468967) (lf 8412724203990356328502) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 6494001601647080685604) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902529118)) (node (node (lf 120409073868947) (lf 6715371533333206204444) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841255) (lf 126458870415456) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3522861))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 8486421100596199784488) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 5903651732698609958920) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383)) (node (node (lf 2214731785) (lf 11543830572) (lf 2214731785) (lf 2214731785)) (node (lf 57727649128457) (lf 8412634130898297126964) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 6125012668180596998164) (lf 1695823) (lf 1695823)) (lf 16175186096)) (node (node (lf 100615582834835) (lf 125353654567012) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672337) (lf 131953878499386) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916693) (lf 7674755370644922777670) (lf 14295916693) (lf 14295916693)) (lf 3514795)) (node (node (lf 10537361557) (lf 810733701947621404) (lf 10537361557) (lf 10537361557)) (node (lf 434217) (lf 9371900864724097204300) (lf 434217) (lf 434217)) (lf 123710025162959) (lf 3473723))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 99517145063557) (lf 810742498040643628) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035941177349128326) (lf 891787499989942280) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 12214255627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90068884478223274941366282) (lf 981883681927544884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8781370836397368541204) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026295952) (lf 1080966172667363386) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16577650887) (lf 3211543)) (node (node (lf 10805829787) (lf 139648446742556) (lf 10805829787) (lf 10805829787)) (node (lf 1532061) (lf 1080980466318524500) (lf 1532061) (lf 1532061)) (lf 9371954918370892693662) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 1026938369899003990) (lf 1564735) (lf 1564735)) (lf 193520556818464)) (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 125906229436549) (lf 8043618180232095678508) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047012421) (lf 6051198665889813790732) (lf 7047012421) (lf 7047012421)) (lf 925801)) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 837764100167843978) (lf 1026919678201331764) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297862) (lf 7305703369191469744150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023543)) (node (node (lf 1677893641) (lf 98966247473176) (lf 1677893641) (lf 1677893641)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (lf 135804653068487) (lf 3195163))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 7895981175048344272936) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019320927797406) (lf 9371981940512506298464) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1035953273856082082)) (node (node (lf 139275) (lf 1026904287253135384) (lf 139275) (lf 139275)) (node (lf 100617059360931) (lf 8412679162496524402732) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385855918090) (lf 6125012663782550487052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826438324303)) (node (node (lf 86321931657363) (lf 15033524320) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611185293) (lf 131953610063926) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670284) (lf 720660609754202138) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1144050110474928310)) (node (node (lf 85231410240267290920763402) (lf 10201415704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148056213) (lf 126458199326806) (lf 12148056213) (lf 12148056213)) (lf 12765696389844703002698) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 112161460944936) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 5903624711100845686792) (lf 1613893) (lf 1613893)) (lf 61029942616103)) (node (node (lf 1433739) (lf 11274616839) (lf 1433739) (lf 1433739)) (node (lf 2751782921) (lf 117659824472116) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 765688909446594572) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1144045712428351662)) (node (node (lf 7822230220957683957892) (lf 1035944471856726100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 9371981917422762115126) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 855775195645329446) (lf 14430134419) (lf 14430134419)) (lf 140204243271902)) (node (node (lf 8043618172539877081226) (lf 8264898035527627112476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322647) (lf 15301689444) (lf 135802505322647) (lf 135802505322647)) (lf 69825498701911) (lf 3309873))) (node (node (node (lf 2751668233) (lf 3391859) (lf 2751668233) (lf 2751668233)) (node (lf 55528894275589) (lf 963862686348263464) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839556) (lf 6125057697579801018376) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1108016365720846502)) (node (node (lf 5436219409) (lf 1080958477897957420) (lf 5436219409) (lf 5436219409)) (node (lf 97318121808009) (lf 8265096207105371308084) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 7453178241490100633620) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 118209782145171) (lf 131950455947370) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524526761) (lf 8043735281518988918842) (lf 97318524526761) (lf 97318524526761)) (lf 52232641372183) (lf 3293449)) (node (node (lf 1302559) (lf 102265050841116) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (lf 122610245099727) (lf 3277119)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 963856089278496796) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 9371981935014948159574) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123710025113761)) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047012361) (lf 7010429357724455305228) (lf 7047012361) (lf 7047012361)) (lf 61030076604459)) (node (node (lf 12013723795) (lf 13691347020) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 1144013269855191092) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 7453367393773962166294) (lf 6510223437) (lf 6510223437)) (lf 974903)) (node (node (lf 88520954929289) (lf 810731502924365848) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 139651667968076) (lf 12550856883) (lf 12550856883)) (lf 14430150809) (lf 3391773))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 98967321215016) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 1144039658134257764) (lf 5033730115) (lf 5033730115)) (lf 1603338648727339076)) (node (node (lf 253963) (lf 810733704162213916) (lf 253963) (lf 253963)) (node (lf 8486285992611741450374) (lf 8855419034664868462636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410282221763) (lf 7305604284502109274124) (lf 120410282221763) (lf 120410282221763)) (lf 140203907735783)) (node (node (lf 117110136283283) (lf 15435874315) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 8412670160794827784246) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 7674638256163890004000) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1007723)) (node (node (lf 120407194837147) (lf 8043735262827291246616) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309031) (lf 123159932829786) (lf 4228309031) (lf 4228309031)) (lf 122610245066955) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 123156577386536) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7674512142180183867400) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798886)) (node (node (lf 1695879) (lf 981877087072370728) (lf 1695879) (lf 1695879)) (node (lf 26940786647049) (lf 126455917625396) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 936825695286984716) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849)) (node (node (lf 47832447000599) (lf 1026940571136852058) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8781559997477323096102) (lf 1744981) (lf 1744981)) (lf 1148553160883421374)) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220161174) (lf 131956831289446) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 105785658228184424664121374) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063587) (lf 8855464068462118993960) (lf 99517145063587) (lf 99517145063587)) (node (lf 6912925767) (lf 747672311913824264) (lf 6912925767) (lf 6912925767)) (lf 9076870067985174806694)) (node (node (lf 14026940557) (lf 954862086377865268) (lf 14026940557) (lf 14026940557)) (node (lf 92919873962120) (lf 9371900851529957670964) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449731143) (lf 6125039689778361270292) (lf 7449731143) (lf 7449731143)) (lf 1007699)) (node (node (lf 7896026202252887867526) (lf 8486204919017992585240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030833321) (lf 8855401027962940342330) (lf 132503030833321) (lf 132503030833321)) (lf 12618104422856248573974) (lf 3162383)) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (node (lf 12819325099) (lf 8265105231896812109908) (lf 12819325099) (lf 12819325099)) (lf 140202699612319) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18143888220177) (lf 1008892085552283676) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551866543) (lf 8855446081551400173658) (lf 140200551866543) (lf 140200551866543)) (lf 6913040483)) (node (node (lf 112711552868493) (lf 702645114081869848) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120682653817520134) (lf 126455380754476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094281) (lf 7674512144379207122956) (lf 7047094281) (lf 7047094281)) (lf 13355992207350703931434)) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351106279510458380) (lf 112162400469046) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7583965201) (lf 7674755344256643710998) (lf 7583965201) (lf 7583965201)) (lf 7986798647)) (node (node (lf 10268876937) (lf 102264782405656) (lf 10268876937) (lf 10268876937)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (lf 123159665344664) (lf 3178785))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505688) (lf 7527091329569755938856) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14161584323) (lf 76974069186572) (lf 14161584323) (lf 14161584323)) (lf 1603338648727093284)) (node (node (lf 647215) (lf 918820095219302428) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 8855473077860397006892) (lf 1384489) (lf 1384489)) (node (lf 981896882577490058) (lf 6272613637970259607564) (lf 981896882577490058) (lf 981896882577490058)) (lf 140203907735727)) (node (node (lf 117108257235077) (lf 16107233392) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243499) (lf 8486466144289054965814) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 909815092638990368) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 102815008776339) (lf 8486484142194890063896) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (lf 122060489244826) (lf 3260715))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 131952670539816) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 7305586267904576503816) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599)) (node (node (lf 7600842271574581133446) (lf 1080956277062172683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 57727112224777) (lf 7822338320538517733428) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362968260748) (lf 7305586274501646270484) (lf 114362968260748) (lf 114362968260748)) (lf 1657386792259289136)) (node (node (lf 84023517546408279848181766) (lf 1144034160575987719) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 7674737355146901635140) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 8043591149838238384156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 450613) (lf 139654083887216) (lf 450613) (lf 450613)) (lf 123710025195727) (lf 3359035))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 99517413531813) (lf 6715425585324827770924) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 7674728314962298044424) (lf 127008023044291) (lf 127008023044291)) (lf 7584161895)) (node (node (lf 11879587985) (lf 98965375500340) (lf 11879587985) (lf 11879587985)) (node (lf 58827831877675) (lf 9371909858729212428340) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7453205263087864905748) (lf 14966989007) (lf 14966989007)) (lf 13651140118577370775602)) (node (node (lf 18143619768341) (lf 6862945483724127797272) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 1026922976736215098) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14967038151) (lf 3293455)) (node (node (lf 4228112407) (lf 126454307012636) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 8486529211176512684116) (lf 855786745484361882) (lf 855786745484361882)) (lf 8265145767599913156766) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 10625756950164884652048) (lf 1144000075715657756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 860289795624386718) (lf 9371981937213971415130) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789635)) (node (node (lf 6346382602072256233604) (lf 10200743943) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127004935774371) (lf 8486421102795223040044) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 7231799293808627335180) (lf 1663051) (lf 1663051)) (lf 62129856929871)) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 7010483408616565243930) (lf 132506252353741) (lf 132506252353741)) (lf 17114783927)) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187605) (lf 139652204838996) (lf 3557187605) (lf 3557187605)) (lf 1794139) (lf 3293473))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 5682227753418909384712) (lf 15235342531) (lf 15235342531)) (lf 125909249589412)) (node (node (lf 1302673) (lf 1080949681804935196) (lf 1302673) (lf 1302673)) (node (lf 57727112241189) (lf 8043618184630142189620) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 720652913172807692) (lf 44535388921869) (lf 44535388921869)) (lf 1144046262788341934)) (node (node (lf 6641530511650192507012) (lf 1035940073810214988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 9371954895824997842998) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 747687705076613156) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902529086)) (node (node (lf 6862900449933387776138) (lf 6862945485923151052828) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642841239) (lf 15033253984) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3178801))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 55528357437477) (lf 8486457129393218813992) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839618) (lf 7231844327605877866504) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726941351)) (node (node (lf 3288473609) (lf 11543863340) (lf 3288473609) (lf 3288473609)) (node (lf 7046766601) (lf 8486421107193269551156) (lf 7046766601) (lf 7046766601)) (node (lf 5436465227) (lf 6272586620770541846548) (lf 5436465227) (lf 5436465227)) (lf 132507124760752)) (node (node (lf 118207768879251) (lf 1080989264223535204) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 8781560015069509140550) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 10537361549) (lf 9371756723147742019612) (lf 10537361549) (lf 10537361549)) (node (lf 434201) (lf 981896876067078220) (lf 434201) (lf 434201)) (lf 140202833862871) (lf 3506491))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 125906229469349) (lf 100067101294636) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 936823496263729160) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047274537)) (node (node (lf 1204243) (lf 12214951990) (lf 1204243) (lf 1204243)) (node (lf 90068884532267569981440010) (lf 9371927873127721943092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 7231862348601457147924) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 2214797335) (lf 7822194189957278826520) (lf 2214797335) (lf 2214797335)) (node (lf 1080961228892078224) (lf 1144016568390074426) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14430036119) (lf 3227927)) (node (node (lf 10805829783) (lf 7896125283639350624284) (lf 10805829783) (lf 10805829783)) (node (lf 1482925) (lf 1144030862041235540) (lf 1482925) (lf 1482925)) (lf 9371950412022486253726) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 954848890023739420) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 8855464093750886432854) (lf 69823216705591) (lf 69823216705591)) (lf 193520556703776)) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 6641602578041397330052) (lf 837764095804915756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294601) (lf 6124985642184786214924) (lf 4765294601) (lf 4765294601)) (lf 7584161833)) (node (node (lf 12013707411) (lf 1026922978950807610) (lf 12013707411) (lf 12013707411)) (node (lf 837765199679471754) (lf 9371972909123995729972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 7674638250666331865110) (lf 1712209) (lf 1712209)) (lf 1040503)) (node (node (lf 2214797321) (lf 8043591147639215128600) (lf 2214797321) (lf 2214797321)) (node (lf 12282405043) (lf 126457528238156) (lf 12282405043) (lf 12282405043)) (lf 122609976533143) (lf 3277083))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 8412490009113151242280) (lf 123705863954585) (lf 123705863954585)) (node (lf 9371806279240076607646) (lf 1035953265735155812) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1876069)) (node (node (lf 253969) (lf 1035911486507892760) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 8855401020266358947884) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 6272586616372495335436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110620845065368920025317422)) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 792718203792261146) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974953)) (node (node (lf 85232590831888008332066826) (lf 131951596797976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517749035156) (lf 14362165334) (lf 99517749035156) (lf 99517749035156)) (lf 12765696389844703002650) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (node (lf 5704884293) (lf 6272559592575707807752) (lf 5704884293) (lf 5704884293)) (lf 57731273252903)) (node (node (lf 1695883) (lf 11275395112) (lf 1695883) (lf 1695883)) (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (node (lf 1495237412451287052) (lf 7305703363693911605260) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1974385)) (node (node (lf 7822230220957885309060) (lf 1080980468130512980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 1080963973644107830) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 882796793409601574) (lf 14698569923) (lf 14698569923)) (lf 140204243271870)) (node (node (lf 1286173) (lf 8486258964412544385052) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 131956697071716) (lf 135801968320663) (lf 135801968320663)) (lf 69825364451415) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 8486484150990983086120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 6493992579054663139336) (lf 1630279) (lf 1630279)) (lf 1071983720075411622)) (node (node (lf 9731940489) (lf 12080701492) (lf 9731940489) (lf 9731940489)) (node (lf 792726454291169416) (lf 8412670159695316156468) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989323) (lf 7674539170375017906196) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 118209782210711) (lf 131950724382826) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 8486457139288823463994) (lf 132503030849709) (lf 132503030849709)) (lf 12618104422856248672326) (lf 3178765)) (node (node (lf 2214846491) (lf 837755299711893532) (lf 2214846491) (lf 2214846491)) (node (lf 11585104751532957909034) (lf 9371981929517390020684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140202699612375) (lf 3309887)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 8486484144393913319452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 1080981565830152278) (lf 105015911309487) (lf 105015911309487)) (lf 15101206689)) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 7231790286609372577804) (lf 7047094341) (lf 7047094341)) (lf 13355992209000575549514)) (node (node (lf 14161207443) (lf 14227767303) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 7674728322658879438870) (lf 7583965261) (lf 7583965261)) (lf 8523800679)) (node (node (lf 10805780631) (lf 100065759117336) (lf 10805780631) (lf 10805780631)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (lf 15101255833) (lf 3440925))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 8486313014205142695976) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 1080990361923174502) (lf 5033746499) (lf 5033746499)) (lf 1603338648727339044)) (node (node (lf 385035) (lf 837755301926486044) (lf 385035) (lf 385035)) (node (lf 8486322021408760414342) (lf 1008900881645305900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043708269824413548682) (lf 7453178237092054122508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192058063)) (node (node (lf 99516339658901) (lf 15436177510) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 8486457137089800208438) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 792721502327144480) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 102814874558611) (lf 8412670144302153367576) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309015) (lf 125358956118106) (lf 4228309015) (lf 4228309015)) (lf 122610245066907) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 125355600674856) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 666607518621007880) (lf 117111747289283) (lf 117111747289283)) (lf 108203214755541699262988326)) (node (node (lf 1433759) (lf 1008898684836642856) (lf 1433759) (lf 1433759)) (node (lf 57727649128485) (lf 12080463924) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 5903633724897170210836) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665)) (node (node (lf 84022336846697872777953286) (lf 1035947770123173978) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 792726999885283370) (lf 46734814781461) (lf 46734814781461)) (lf 3187075)) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986125593821334) (lf 139653412798566) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 105785658228184424395685918) (lf 3178809))) (node (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905424130211) (lf 1035920280386322472) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687883331) (lf 7453250292487068925960) (lf 56630687883331) (lf 56630687883331)) (lf 62129454243941)) (node (node (lf 10805715081) (lf 981883684142137396) (lf 10805715081) (lf 10805715081)) (node (lf 96768366002312) (lf 8043744285419708792884) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449862223) (lf 6272613642368306118676) (lf 7449862223) (lf 7449862223)) (lf 1007667)) (node (node (lf 7896026205551489900678) (lf 702645111867277336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 8412697184591615311930) (lf 132503030833297) (lf 132503030833297)) (lf 14967038163) (lf 3211535)) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 12819325083) (lf 8486466160781729382484) (lf 12819325083) (lf 12819325083)) (lf 140202699579599) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 8486529180390187106332) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 8486529214475047567450) (lf 140200551866527) (lf 140200551866527)) (lf 7181475939)) (node (node (lf 112710479093893) (lf 756688309610414104) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120685952419553286) (lf 11543593004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477237857751449668) (lf 8191020978444014092300) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 1957999)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (node (lf 1351104630041640972) (lf 116560447045686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 936831192845123606) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 10805780617) (lf 112160387203096) (lf 10805780617) (lf 10805780617)) (node (lf 6863008549520194945170) (lf 126458065109076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14363033752) (lf 3211553))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505680) (lf 7822239234749645635624) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 108859906392134) (lf 15235326147) (lf 15235326147)) (lf 125909316706469)) (node (node (lf 81605370723245044590002182) (lf 1026906486276390940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786663461) (lf 1144008871808679980) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 7231844329804901122060) (lf 981897982089117834) (lf 981897982089117834)) (lf 140203773452495)) (node (node (lf 117110136316053) (lf 16107266160) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 9371909859828724056118) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 936836690403262496) (lf 6107586627) (lf 6107586627)) (lf 69826975227999)) (node (node (lf 120407194820755) (lf 8855419023669752184856) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 122060489179290) (lf 3309867))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 139649252048936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 7674521149379438624776) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567)) (node (node (lf 1187857) (lf 810742500255236140) (lf 1187857) (lf 1187857)) (node (lf 3288670217) (lf 7896125296833490157620) (lf 3288670217) (lf 3288670217)) (node (lf 112713499443340) (lf 7674521155976508391444) (lf 112713499443340) (lf 112713499443340)) (lf 132507191877809)) (node (node (lf 84023517546408279781031942) (lf 1026943869671735392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695688749) (lf 126456320278586) (lf 62125695688749) (lf 62125695688749)) (node (lf 186922681532436) (lf 891820485338775620) (lf 186922681532436) (lf 186922681532436)) (lf 3318163)) (node (node (lf 1279039888305586188) (lf 8412526031313100505116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 450601) (lf 954875278302806092) (lf 450601) (lf 450601)) (lf 140202833862875) (lf 3391803))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 95119098552453) (lf 98967589650476) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 882780300735184904) (lf 127008023109831) (lf 127008023109831)) (lf 7584161895)) (node (node (lf 14027071633) (lf 1080962875944468532) (lf 14027071633) (lf 14027071633)) (node (lf 58827831861283) (lf 8265123228703135580212) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 7674566191972782178324) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 9371972912422530613306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16577716439) (lf 3326223)) (node (node (lf 6375596055) (lf 10469851164) (lf 6375596055) (lf 6375596055)) (node (lf 1532085) (lf 1035944469642133588) (lf 1532085) (lf 1532085)) (lf 9371954918371161194654) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 6715389554328785485864) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1144019321196298414) (lf 1080983764853407834) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15369789603)) (node (node (lf 7526974222789667537028) (lf 10201653272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617059377319) (lf 918828889097732140) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 7453160222693544607756) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 14630871130) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (node (lf 123709085556881) (lf 7231844337501482516506) (lf 123709085556881) (lf 123709085556881)) (lf 16577781975)) (node (node (lf 32437539397651) (lf 123155503644696) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557072917) (lf 119861129461846) (lf 3557072917) (lf 3557072917)) (lf 52232909905995) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 7896044225443127574568) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (lf 15369535652)) (node (node (lf 1433745) (lf 774711504212951080) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 8412553066105004310580) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 738667311682322444) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317645164718)) (node (node (lf 7822122132367603810436) (lf 1080976070084001868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 8486529194683838267446) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 765702103586127908) (lf 14295916691) (lf 14295916691)) (lf 14093884496544902398014)) (node (node (lf 8043492070650799079562) (lf 92369446043676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 100617327796375) (lf 131956428636256) (lf 100617327796375) (lf 100617327796375)) (lf 53332690034775) (lf 3211569))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 8043744278822639026216) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 7305631303900850290696) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191)) (node (node (lf 5435957257) (lf 954857688331354156) (lf 5435957257) (lf 5435957257)) (node (lf 97318121824421) (lf 918833287144243252) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 7010456383720266088468) (lf 5436465223) (lf 5436465223)) (lf 132507124760752)) (node (node (lf 100615985504407) (lf 1144039659006836836) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 8486421110491804434490) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295802005) (lf 936857581124190278) (lf 14295802005) (lf 14295802005)) (lf 3178761)) (node (node (lf 10805813389) (lf 100066027552796) (lf 10805813389) (lf 10805813389)) (node (lf 335897) (lf 8412724216084984234060) (lf 335897) (lf 335897)) (lf 123710025162911) (lf 3522875))) (node (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 125905424130181) (lf 7527091331768779194412) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865442438) (lf 5534689831825006821388) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7584161893)) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 8412724202890844700724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 7305703368091958116372) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 1677910025) (lf 8043555118842196099096) (lf 1677910025) (lf 1677910025)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (lf 16577650839) (lf 3277079)) (node (node (lf 12819112095) (lf 8855355975473992138780) (lf 12819112095) (lf 12819112095)) (node (lf 1482909) (lf 8486484176279750525014) (lf 1482909) (lf 1482909)) (lf 1843297) (lf 3260747))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 9371900838335818137628) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 9371972927815693402198) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101321425)) (node (node (lf 42333143932933) (lf 3506557) (lf 42333143932933) (lf 42333143932933)) (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094343) (lf 6272559594774731063308) (lf 7047094343) (lf 7047094343)) (lf 7584161833)) (node (node (lf 14161191059) (lf 102263910383674) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 1035926877456089140) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 855766399552307222) (lf 6510223439) (lf 6510223439)) (lf 974951)) (node (node (lf 84122774184073) (lf 8412526029114077249560) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 13691076684) (lf 12148170915) (lf 12148170915)) (lf 9076798001593970114710) (lf 3293467))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 8486276985408123666472) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (lf 55531981545509)) (node (node (lf 385041) (lf 756690508633669660) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 8486484153190006341676) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 7010456379322219577356) (lf 113813212455107) (lf 113813212455107)) (lf 110621361578709332299202606)) (node (node (lf 117108257235091) (lf 15301959780) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 8412634131997808754742) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 882790196339834906) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 25233899624)) (node (node (lf 85232590957989897410068490) (lf 139648178307096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (lf 12765696389844702937114) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 117659019165736) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 7231790284410349322248) (lf 6778626117) (lf 6778626117)) (lf 61029808136231)) (node (node (lf 1302663) (lf 11274616843) (lf 1302663) (lf 1302663)) (node (lf 57727112241161) (lf 123157382692916) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495239061920055308) (lf 7674638245168773726220) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129856913489)) (node (node (lf 1237015) (lf 1026938372113596502) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 1144014369366818870) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7453376409769309945894) (lf 14698569875) (lf 14698569875)) (lf 140204243140798)) (node (node (lf 18143888236565) (lf 94568469331996) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 139653278580836) (lf 855784546461073558) (lf 855784546461073558)) (lf 69825364418591) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3473779) (lf 92919001325701) (lf 92919001325701)) (node (lf 88255274378863047984037892) (lf 8486511172588747358248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839118407) (lf 738665112659066888) (lf 5839118407) (lf 5839118407)) (lf 1108012517094375590)) (node (node (lf 10805715085) (lf 12080734260) (lf 10805715085) (lf 10805715085)) (node (lf 96768366002340) (lf 8486457135990288580660) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449731147) (lf 693635713455046676) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 85772107743256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 954865382698156090) (lf 132503030849705) (lf 132503030849705)) (lf 12618104422856248672278) (lf 3195149)) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 11585104751532957909018) (lf 1080976068272013388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 122610245099679) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 981870487788011548) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 9372026971011221946454) (lf 105015911309471) (lf 105015911309471)) (lf 123709957996704)) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 88858040197222780681601030) (lf 123156845821996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 7305577262904345001996) (lf 5436383241) (lf 5436383241)) (lf 13355992209000575549482)) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 837769593363054646) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 7674737329858134196246) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663)) (node (node (lf 10268893321) (lf 8412535036313332006936) (lf 10268893321) (lf 10268893321)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (lf 15101239449) (lf 3490077))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 725166411895472272) (lf 8855247895680004816936) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13356277955) (lf 1144046255204073578) (lf 13356277955) (lf 13356277955)) (lf 13134550210374361710628)) (node (node (lf 385055) (lf 10470088732) (lf 385055) (lf 385055)) (node (lf 8486322024707362447494) (lf 8486529189186280128556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 927853687049044106) (lf 7674539165976971395084) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 1106026) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 9371900852629469298742) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 855771897110446112) (lf 5839167571) (lf 5839167571)) (lf 1007675)) (node (node (lf 120407060603027) (lf 8486457120597125791768) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691307031) (lf 126458467762266) (lf 3691307031) (lf 3691307031)) (lf 122610245001371) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 126455112319016) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 5903633718300100444168) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118569510)) (node (node (lf 1695903) (lf 92368305733672) (lf 1695903) (lf 1695903)) (node (lf 2751766537) (lf 131953475846196) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260804) (lf 6272568606372032331796) (lf 114362968260804) (lf 114362968260804)) (lf 1657386792662138960)) (node (node (lf 84023517438318590189256710) (lf 1035947770391609434) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 882798992432857130) (lf 186922681647172) (lf 186922681647172)) (lf 3195139)) (node (node (lf 1279039888305635348) (lf 774704904928591900) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107989974220062870) (lf 16107044970) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 105785658223678075989245982) (lf 3227961))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125905692565667) (lf 8855473075661373751336) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 792708308187611144) (lf 56630687948871) (lf 56630687948871)) (lf 7047274597)) (node (node (lf 11879456905) (lf 1026919680415924276) (lf 11879456905) (lf 11879456905)) (node (lf 96768365985928) (lf 8265105214304626065460) (lf 96768365985928) (lf 96768365985928)) (node (lf 14027448523) (lf 7231844334202947633172) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 8855139800492854706200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030800529) (lf 8486484160886587736122) (lf 132503030800529) (lf 132503030800529)) (lf 14430134471) (lf 3244303)) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 963886875604074580) (lf 105015911276699) (lf 105015911276699)) (lf 140202699579551) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 53328528777233) (lf 9371981903129110954012) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833775) (lf 1035947768177016922) (lf 140200551833775) (lf 140200551833775)) (lf 7181492323)) (node (node (lf 112711552835717) (lf 774702708119928856) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477237857080344584) (lf 666609717644263436) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 62129856929895)) (node (node (lf 29139004465171) (lf 14362402902) (lf 29139004465171) (lf 29139004465171)) (node (lf 1351106279510409228) (lf 117659958689846) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178595533) (lf 6125039693076896153626) (lf 132505178595533) (lf 132505178595533)) (lf 17114783975)) (node (node (lf 720660063086346376) (lf 116558433779736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 14227947604) (lf 1482805) (lf 1482805)) (lf 15034138776) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 8264961092519480180776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 114357464531024) (lf 13624729795) (lf 13624729795)) (lf 15369781444)) (node (node (lf 1187979) (lf 1035913685531148316) (lf 1187979) (lf 1187979)) (node (lf 2751782949) (lf 100067638165556) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 7305631306099873546252) (lf 1679437) (lf 1679437)) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 17046757502) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 8486484158687564480566) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 999887085186564128) (lf 14430150867) (lf 14430150867)) (lf 69826438225983)) (node (node (lf 120409073901723) (lf 6346436651858344083484) (lf 120409073901723) (lf 120409073901723)) (node (lf 65425170161703) (lf 125359358771296) (lf 65425170161703) (lf 65425170161703)) (lf 120410617757850) (lf 3457325))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 7896125290236420390952) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 675614717875765256) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631)) (node (node (lf 2214731789) (lf 11543085063) (lf 2214731789) (lf 2214731789)) (node (lf 7046832169) (lf 8043699249423435006004) (lf 7046832169) (lf 7046832169)) (node (lf 114362968211596) (lf 675621314945531924) (lf 114362968211596) (lf 114362968211596)) (lf 16175186128)) (node (node (lf 87421443301523) (lf 1035951068926492768) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 12483117114) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 936856481612562500) (lf 14295916741) (lf 14295916741)) (lf 3482023)) (node (node (lf 10805813403) (lf 8486313007608072929308) (lf 10805813403) (lf 10805813403)) (node (lf 450585) (lf 8855392030659290234956) (lf 450585) (lf 450585)) (lf 123710025195679) (lf 3440955))) (node (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 125905692598437) (lf 8412526040109193527340) (lf 125905692598437) (lf 125905692598437)) (node (lf 963883583311200390) (lf 7674737322161552801800) (lf 963883583311200390) (lf 963883583311200390)) (lf 860263)) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 90067113590792198824411146) (lf 8412697181293080428596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 720657311219318804) (lf 13893198023) (lf 13893198023)) (lf 2023635)) (node (node (lf 1677910037) (lf 8486258962213521129496) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328720) (lf 1035930175990972474) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14967038103) (lf 3162391)) (node (node (lf 6375858207) (lf 131951865233436) (lf 6375858207) (lf 6375858207)) (node (lf 1532077) (lf 9371981933915436531796) (lf 1532077) (lf 1532077)) (lf 9371954918371161129118) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 10625756950164750401552) (lf 94569274638376) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1144019321196298398) (lf 1144034160576118874) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15504007363)) (node (node (lf 7527046280383705464964) (lf 10200743947) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005338443943) (lf 8855355984270085161004) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 7674521151578461880332) (lf 58829979639883) (lf 58829979639883)) (lf 69826438324327)) (node (node (lf 29139004465157) (lf 15033171975) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390243469) (lf 126456051843126) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 7305631313796454940698) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387137825643986964) (lf 123159664394326) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232909840411) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 837761896781660200) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 1695889) (lf 810740301231980584) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 112162266251316) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 6494019602851450667020) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788145326)) (node (node (lf 7822230220957885309074) (lf 1008922874092453972) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702695) (lf 9371972910223507357750) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 792723701350400036) (lf 14698602707) (lf 14698602707)) (lf 140204310388959)) (node (node (lf 8043618172539944263818) (lf 7895963154052764991516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 69825498701915) (lf 3244337))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 29140078338053) (lf 8412679160297501147176) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878448541828) (lf 7674566185375712411656) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805189808295)) (node (node (lf 3288604689) (lf 1035922481624170540) (lf 3288604689) (lf 3288604689)) (node (lf 92919941079177) (lf 9371864822732938641460) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 7231817312605183361044) (lf 6376005711) (lf 6376005711)) (lf 16174940336)) (node (node (lf 118209782161559) (lf 126453166194790) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914795094032) (lf 918836585679126586) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112082825364) (lf 999913473465630800) (lf 117112082825364) (lf 117112082825364)) (lf 3227913)) (node (node (lf 10537312397) (lf 8412535038512355262492) (lf 10537312397) (lf 10537312397)) (node (lf 1405152774043533336) (lf 8486529206778466173004) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 140202833862863) (lf 3162431))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 125906229502117) (lf 8264961094718503436332) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 5682263784414951669772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 860261)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (node (lf 783720904639398026) (lf 1008905279691817012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 720658410730946582) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 18143619751945) (lf 8412490000317058220056) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (lf 122609976631495) (lf 3293463)) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 1417373) (lf 9371927891819419615318) (lf 1417373) (lf 1417373)) (lf 53332689952801) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16da3f2c8270fc91e9619b805503de39ec3d28e008f5339bc3d44eb7875e383a75ac33703de0f8c700840b0f4b1e9443587e08fff1f9c3ff4dbb807e36ea759c0fd02e60532758c07f040a1dea037c05900dd364e01f8d929d5f07ec0694ead82b2044a755c243050d35de0408d769b0b01046c24ea986921b0a2d0c5a110c13a4e02a8e928ee303b470e406d80b201b205ac771016901b62c6806c9d4f03dc752c4f101a53a8e2998d7e8ef703dc3b7c4f301a51dae02880b500a21dac3b7887910d61d743bd8065029a0acc1d382a89d4301e472547eb8f061faa502ca0504393a7e2168e829d3b01440c282c300ca00141474e219c4202d274dc3311c013a6607b8e94983711ac60d4e978fd61fe643d87f89d2b020419e80d28963020c2584e9387560a5a748c36d01a53a3e39b85ce9c4702d4711814e896b020c25a4e8d80ba0cfc0694e8b876a383a744c3b51c951dd63ba80b49d0f1cdc2054e8580a205e40a74e838d161292574c17915d13a063b580b49c9302d43b588791c9139fe702829090c7220443186f29cfb014415c803500c939ee1f184069cf305e406c82bf0656383a73bc0bb019a1cdc35386c506f1383e0288e31104e1ea4147800d000a383a718c0510ec61dfc7184e219c420a5273ac7370811385e05a84090ee21f8e42987e29c2302d4708821c8e9f004c05a8e170e9d1ed641387b49ce70d0c3614e7180b608242bb81688fe71f9c3f94e6f904e1e1a3b6c76d016939b61a186d69c9f393c10c4e6b81fe053217bc3e305ed37de02e8df69cd3080c733c3410841305660a849d17bd38f603c82f68fab22043ea4ae980a203640f38219029a28167138796863f03a418f8370936304845cb498b80fa03a418f8e3c92db25b44c58ae9023627624b6c96d02320474502496d936204844b64e65867e0aa2731c73110de220443f47598eb220426fbc33f1bed3986447881f9102207a438c87310e11dce3b980b49123206c4198890901722044054e5f853a0f2272ec20707991cf638785c30e79396e10184249cb30e0c20283e6911722344458ddc9caf13d40694e55807a01c271cc0e51c711eb643c87ac9ca7090432382969ca321ac3d24e4f8f2e1d7e435875e9c9b05e410c4e4b80a602d471181549c931eec1af47d3911a1f4a723c0f50c1a08da722c7af1c5e0d723b3c87b0ecd35e66fe835c90c31bcc3988d7910c1390e71f873c9c83377471fc7311af2222a3adc75b1116369a71ec045013538ee43d87ae9c4338843d24e3580aa38d271cc07d0076026a71bc76f01691fb643587ec9c6b09041484e33885a158c238475382fa37ea3a6c05301b60b540be80b50ed61dbc3a687530eba1dec718c06500060532717c87b0f7938b60418e2b89de034a714ce2301691f0e3e180b49c4f21ac3bd4e2581be37fa711c77b1c4321ac3b747c38ee236bc0a647558eaa1f0a3bbc8790eed382e029803501b205e46fdc065016a37ec3ae478590a61e123d0ce0b0f41387e0f6814c9c3b01640364e1b90f21e82035c05900d51e0e43d87829c3302d43c18e1790f61db270ac055057a0a3c10c87a110f21e4a709c219016a38466fd8792837f01fc0df477d8efa214c3d34e0f829a0194706c7771c1721e43ae4e038102380a6d0c0831b4138263aa87a89c0f0d2c1e6484b911e22044254e058f5202d43aa87729c070d1c1804e0184820a3a6ffc35b1bfb02d43dd8dfb90f21daa6fcc05d069637de12182a880e30164038485d80ba0d2c12182aa8eaf1d5c42e4df58b76183a6f9c7050e7635ae6b587269be300746f7c02f050936360208d8c883f141426741c380fe070a20ec41f019a10726f6c6ab0e8937ae28886830a5537a6126824f0e01379e28886008eb31d6443b4de5842a180a6f1c15f0799378638386770e4d377e0cf81ce9bbb1c146d34ddb8e2211ac2b24dd99b4a00c26ebc601101622044164da78e521cf23e3c7311b4e1f1a6eac5050dad219643286f2901b21cc4064dd390122076446881c9ba303cc1b84dcf8b4a1bcc410887310c937362b28809102b223440a4dcb9b8e1c026e4c8730f8d371e015802d0c4537161a382fc9b870d1417f482f88a6133a295c7270c0221c4439882e8a47148c05f852a9b8314bc2a74dbf803200b422e431b848a0c6c17e4dbd8b0a15fc0894dbb80b203bc171806a87430e84082813a9b73020c27b8437096936de1ae87a110f21eea3efc8790fbd36d605f80cf046136ce02f84790e3a11da6d8c7ef1b5f214c3be4dad818a032c0184dab8c6636a639888391b4f21cc4414da5848e09243804da380be13dc23b4da189f212d26cfc6d70dbe0d0c6cec50101a5366e08385489b3307fc2f94d9781da01640ca806c847302e40638234846708e405d82329b2b182c27985289b27016407782e300dd364613d863c895b020c21884ac9b1f13c42fac05f085e11e22f8c5f5019e17c26c6c05901e201ba6c5c1ff0c16362627985f69b0f016427884789b0b0164078806c895b132427784ac9b0713c423b4d81850609c40184d7f8e5a12746bec5a31af71cc440e8d79911a21f26bbc349060135d612582fc9ae721bc41bc881106d35c639683111adf1cc43db885f110935b632e8d649ad721b46b4c88d1115359e29d853d0061359612583450561358e39685bd0a66168a6b0c46b0929) (ReplayFast.packedGroup 6 0x15447b6c81111053dae40687d69ed31e3c4414f678c3618da7b2c61d00613d8e3c881d29ec314c4410880d0aa104de09b855e9ebf187430d80309d2314e42d8436586ca3a427aec2230c1d3d6e35986b101a6088c290860e9eb31acc06942238456088c0694f57869e1af27aac7d30f113d4e43e83810fa60fa27a8ce630e4d3d3e1c083e89e9b091417f4f4b90e221327a4c4f30a42034a7a3c4fb0d7916a629885a89cb70d1c1f88e5a9e8b1c643a547f180aa1fc43f68e091c6e3d0e00482909e8301ec27388329e7f01f407380d29e7b00641424751908a1d4204ec0470139102e1f1840a9e7712c425a843109ad3ce60ff80f50edd36c6029856310f236c40aa486b8072014c06b808b10d61ddc3b2408b839a022a79bc32d080d3cd619687730fca101a799c3430daa13d435e4f318a7e16c2797c201021206ea796c5f30e321d12795c3ad029904b66d28049025a0e54794c7011b4a00c430d828a9e4f14fc2e885b09e4b06ec0df81110b610be6184823f05f117362b085cc8cb3194c32c87009e47188c3804f21876a3b1a78fc34106ed3c7621d84390e0139ae1da8e6b0efa023278dce8108b93c6627884789e2f1ac43a14f1589fe11e2789c4fd08fd3c463e3839e9e1f016c10380d29e1b1c642ed87469e1708240b34e8f87f210823dac331048201e402a8e370ee639443da8e8e9e130d0c1b84f07856601ba782c3ab1d353abe02d8eae9e07166c0d34f0187c607bc0d14eff8682082c3bd4d9d8416367277ec0ef1c393bee026845c9d87081c02d8ec29df318fc23c479582d200b423b47678ece1e5277bc03f00dd3bd674084609de73b741f246c18a021b02778c42f08ed3bbe1dd87009ddb0cac32186c90d4936761a78d9c9dd313f47744eeb8efa0a52774c58508f93b9e27e84768d831d043604ee5875e387a771c38107c93b862c284769dbf13c42924edd8fa621f276dc42f1db315cc23b4ed7885e117276acda5050d36de19586430d9236dc1484ed38ac60552360c34f0d813b461d3841a9d933b2420d4ecf885e11fa747c08d1d1e0bea766c7410bf517d627f85f49d971d042104ec9869e1d0a75ac7190e853ace1a78e4589fe034a17cc3291c8a0be2753c1dd01353a7e3a0834f08453a761d78e9b0efa387a379c81b0de50396072806e9d1f0e9c742c3e108353a0e21784608ee300fc3b84e81886a10cc38047b180ca383470f479f8e32176c3a1426584ca1e7c3d84e7f910620c43004e798ce6221a73bc0f50a49396601f8e1c9ca705e470f4cf3808a077467943cf82d21c841e443c7878e1be41e7476b80ba1daa721c4ed1ced385606f8e149c83015473f4e2180aa3882719c7291c85382e01e8e1c9be7036474e488d83ce382a444c0551d690bde03c82f6910f0cb41af488580f63a0a440c07b1d3d21fe2768e8e90f7015c729487989ca38ca439c7291c8121ae0f38eb290cb017c753485f83ce3a1242bc1e71cf121563978e588d271ca46f9406580a20192348c72b0d211a3e39586928d1b1cac34745a78e561a322d1c72d0b4d0a3e39685a2834701dc0d1408d80aa0a3a03ac07501190be603c82f8834b01dc0d241a780ee069a045c0750115128603d84a088e3015c238429380aa0a4a14bc055052d0a4602a8290852b015414a415580a605520a7c053029d0546029815082a7014c0a9414d80a60532251c07b09450bee03c82fa894b01ec25247398e521ce21f2c72f07c916a639685a88b4b1cb42d243e98e5e0fa21f3c72f07cd1cee394873a90a721cc432484390e6210a40bc873102d20e6439883890a3220443f4801910220023c5c8810f15004e43580128f9f21ac3e7479f90d61e7a419c8791d011fa643c88508fbb1fa43ee47cb8fd21f2a3dcc7e90f711e463f48790906320cc41848239066208a40dc833103520464198810900f20cc403478f90661e3a427c85f109d211642f8844900b217c40247f790be1fda41dc85f107521264468848907f223441f47e78fce215a414c7e71051209e4138854904b214c41247d190a61f423ccc8530f311e7643d879c8e6322243984883910e1cc243fc87f0e6121f643e873090d32214398486791061cc2379c8690de51d4643386f280271d440094e4f81b201447274ec787c607bc19984069d37015474d4e1f81fe014c70f4e6580ba399239ec7290e79370e0408dc29b8b02046e243a180920e8218dc0810635360e02f8d829b2b03d46ca40a180fa028204fc07d013d35b602e8d6c8553017415444af810612ba259c08309650ac602e82b0855b017415642ab80ba0aaa157c05d055d0c16040830485fb020417e42ff81020bfa180c081060135d60408d7486070204181447980be11e20b3c05b02cd05b602d816c82df016c0b7407380b201ca04ec07d0139026e03e809a82d7016c0b5416980b605a20dec07f037906ee03f81ba838301fc0e0447b80be11ea23ec05f08f911de02f84769b4710dc6d14d978082365a6b2c05d1ac93b1601d80e51c393b0e1a78e569c9f393c03247b790be1eda679c0e700fa0c8c04d4cb9997207240e38c90997332e40e58cf29d830cb475fc0df06b538be1d587a48f5f38bc3d74e6b83de01541da8e6a9d7b007c01684789d771834294423183fe18241184eb98c1208ca23fc05f08fd39ee71387e09cdf17dc2fc8e018a7e)) (q (ReplayFast.packedGroup 6 0x8dc627505b822a083c0cb4c498a5e376a623cc490902311a627c05b00b2060c6278181187f05ec61f4c4f80b6060c02c8177989e05dc6214ccd827a0ff40a04183830a060c0be8ccca0b30a5c3be815498df0ad4637501b80be017435586689ed7017402d841107160f4279bcdd70a9d3bbe02e805b070a0f3275bc05f00ba3a1e30c86669c270a24616c3fb050d1bce38886f31bb5307600d82a8983307a479b4bf9865639025f8c17d1d6d2f9e18283f705fd2f8e2bd818f02d12f5e11e8bb386720a425a2c04100e12ace6d68478955707a47094a9f8e361d122d6c5ad03852a5e6f482a894330b5c1af4a118b3e069a4fec1f706763a1a4eac1ed01fe05524dac05303ea1dca4d4c1f301fa05dc79549638a82251621f8700927b0cc414b48e183e6055204cc09916b22a5c3858f0d08222c8a04cc707013230b454b8f0d0e1602645a2841920b6100c37386e1183a238450c819f20b12386786879f069e1ad44b1896501a6176c37286e1044616243078bf90a3a2f9c129c4451fe502663858b23152e3c3420c86e70dc2100c129905b0f3e1a542ed870711c202fc27a86b509f6183c5598c190b1a2ecc1178be30132134a470c703152e162478686e70dc2100c129905b0f3e0d3c34a85db0dca1af477788e100fa238c4a88945176624f426a84430a9e0ffc40488bb0fa6406a470c703152e3c342ed879f069e416c20c86bd1dde1b9c370840304a61a5447089d5152e1e7c34a8589136a0ffc4d449d595562ecc54f49b597e22ecc5eb49a9952e1e7c34a858d13521c2c37386e513fa046c2a88f6b13a926a64da8bb3135127f65088bb313f92386470851d1266034a470c60f0b1a134c79f80e711c20ffc1174eef896a36e430f85411dde161a82dca971e1a100c2ed86e70dc23e640cc90599dba0f9a82bc4fb087e12ba5d9c6e10dc61274411c869109e169a3edc7db1046169254bc709174d280679d84d293ab275478684030bb62ecc5918f99082206641f38b5893ab3c342018b2308222f3c5ac83e507ce0bcc0cf8a9707fe27da4c3c98713aa25a408e8a0093ab046409089ac930f261c4ea811b15c9415643788370c55373e3968383033e373a829c6ab20a31c5c3a1504f8e0e1c9a826c53720971c8438050498892411e30a862aa08b057c39090438a7e16c47ca8586a083111c33f862aa07f07f47dc503d8e0a1c9a81dc4491f151536377854d0c613e3e31c8637009a3e3a81cc089206f21a440284c6a06b16fc14750338d2e185c2d35031808e0282817c72b120d40b640a85669bdb1c5c6f6502b8706101468d4c9f8a1a1b3a64dc08300fe16d225cd02b193e12e464d502b897612f468650298a1e39fa813cfbb0c0540966b4873aa04720442a750218d2a1cea80fc959119e23cc80ec27b0c71406e0cf83e6a03309dc1924f639ec61cc280bc08300fa146c26950158c2a18b2809c2f31965336e041807f0baa16d2659c08119b632cc0e481cb19d932ce66d807d0102321c0e38cb2a02314c42a8500d810601fc806500f8f96204a806c5390b6d402e43487570d9d346617983e90d1a1f6642787d899b701f4040807f194a34640e68cdaa01323ec2028938a00f18643804ffd810601fc29f85e50b71346e3978252994f3ff448080250182059c061807d00fe06240c68d1b0836401c458819f194d401e47d8901018200940b780c3083615f42bb84050e8e24e268dc025018205bc800891c994f329c68d50058a52134a801c5bf0b494006041807f1c013ffe47d83d311cd3ff601280c11ff2059a7fdc7590aa13fe603e807f031206340f04ff7810601f42694ff5818a02dc2944ff39eda153a7f8c72710de337641b88510dd218b2653ccdd039a329a7f7c34504960aaa7f6ce0d02993fae19f824305ba0aaa779c6e30dde1592129c2f31de5094612882530e013a5e40f882d0c05129603c83290ee510b6271842d08e23a5c2524fe98c1217e27f3c4e7085a191c2384fe581fe388a7f1cf9909693f8619b81f71c6d3f7e10183f103753f76386873a9fb703cc7ecc1fd01a53f5e0798fd583fe034a7e9c4ff08f90c6619e8319048a0bf27e8c02d1f62359c09e4fcf9f9e31bc1618d409f9f0b5c15e82d518d5222e445886c9f9b15042c1843b0e013f2e30a86309f931d5c43a4fc7901a2132730ce610b493f1627f87429f8703d40738c929f8315cc21d87430ca611e27dfc49d19593ef632e82b09f7720c44414fb981020d1c0694fb781fa03fc63f4e2380a6388a7dac04d00613ece11f830d1c793ec630f87af8e3e1c021adc32906b61ebc71e4faf81a202fc7d6c2ab1f57006c0374fa98d960d7a7d3c201021205ba7d2c5731f4713f423e4f9589ee3e52714c1e71c52054a7d0c20307e20d1c20d437b87e237121b9c37b017a0dca7cfc6130c593e7629785509f371a043934f998a7e16ca0a2c103037504fe0a28019027d3e5e37d86369f2b10dc23c44639072213222dc45b003a118a7c9c8690eae1b4a7c8c0eb013d132e02384cb1f1f10c422e4f8d8b7e180a7c5c80b106e18ac7c4c6ef0a9d3e1e29c855e9f0b14e47c1c4530abd1a4643e88490d213e060af8f7f8e42161a7bec3851ee13dee39083ca8d1f21a4427868e9ef31bec31c8637009a10cc22e4f7784da00c27bac38507493dce229863a9ee31c840af83ca9edf) (ReplayFast.packedGroup 6 0x1a4453c426595be0992810c869109e2b6a6eacfe50cca1b6c84b8df684cb09941fb8dd49ec71c7c3304dd589363754090872b0e621f2c441881115022e0c0448f631f6706642d9852d0aa12a0613090fd073d29f65408ad914f937565438a9115b3112c56c426584ca2b7e8829173095d2b6e30b869f0b4d2b6639588832272201c34a8dd5098129de07b83708d2302244418807088a1312189d0210dad021e043868e84cb0fdc24d831307c22b24348808788961854395888310ce44e44038839066a131484d862b0112021c11f8fb30d020992348cac9093645240418adf15b644e434a86d70cca1b6427780f7095e3a3421e81b70b650c4e395868f0d221cc44418ad914ee1a543dc880701120c4c261835321a545e641c9040862b022418a517789f6034a8bac71f215545ce277917189f61b5a8b7ca7916062b74225916d8112220c40384c4a2d7117431d5169a23e2b028b0d161073d459e337904ea2cb0f64525516384ae18f28b0c6f10aa5457e3158d73207945764088554a2b71c245d44adb95b22b6c34f9138a2b310fc311515787aa28aa67ccf7f02be1662674cce919f2072464c515587b2290a86dc4ef21b5454e2a381b90b65454627784ae8f931f243e588110e621bac2a9514f8822453638d87469edb3db42aa514b87163ec28a4c43709ee12ba8a3c4fb0d85451622489f0a2871cf45ce51418e56185489fcda90c5944f61a786dca277226456851398e56185441151378e321c0289ac6890cee29a2819c3db13393d2e8198f4b220544ce38489eaa26312d427784d69f7708547dd50ad810600c409d90aca25f049c756512d837a033c25a413788aa04da895c8e522530f4c47b512784061082892c3d91491448e1ec8a54a2430f6c4cb511f87a62c5288ec3db1335446e1e98b18a2330f6c4d1510f8046443a88bc541006115362aa854f073a153288ac22101a5444e1508664a2231b8c393510f819612d2886c43f0969442e208871b0e95442638d83c8a20f1c5c3355105887e10c431b51038ce6413a880c6830e4d43fe1008109037943f63788550a1f7110c31d50f981ea14a27e3cfc70aa13da64b184b483ab3da40ea4f619ec243ba87bc2770c7943d62888fbaa1e735ec87750f1866e2fc2877c531206943b62a78565090218026cdcd9b0e0143ae018839321d3150c38050e78b0e056c2cc50e58a86058c7bf50e388923e2c43750e1824204744b350df96420f5452850dd8a363cea86dc4fb0db943662358648a1af04847ce50d588923702869c5050db9434622b90cf850218ea866c85310993f7634e8fdc984319dc6104e2980a638a2865c99908d6268244cc72910a221bc81e423780b6016411b8197113143263708850a18f0f6452650c587b22942861c86f0e4d43062888f92a17f0f4c58e50bd87a62c3285dc24b068a0c1285cc1f904691a3e39586150d1d3d4e3978f529eab3d540e94f6382423d8a85bc3d316411a463958690a16b1ca43958b0a9f8315e47e050638e1a418a5f8c2c317e128661968a189f53038c7d44fe180aa3f826d8c1f51b61102e199840a9cd70cdc7354db7858236da859c0f11c154266282909898e7122c6394a1183e228427edc3411fb53fa60ff8fe8811700e40454f2b83e63caa17bc33305ed221e06f8886a163139c442488189c6220243fc1f710fd21ee19a887a90f3015c43c5081840a420283ac20520e940be3368f9e9f7b0d347de4e9f84163a7a2d6c2050b590c6e1a3831a81cb1cbc817403b807603926bac3451ae942be25884af0a7242b6218855e9b6b06346da4edb89fa3b6a0d8c1b1212135be6b78312a1570e2c1e44ea781ce3a9a854c6fd0ccd429e0bc86688f430a543d08064a14b1bfc1e64df785ba37da851c3091d81428611e82b70119427e280820b0e8217da49ec241127942762f28f98a137112c7e54ea38b8a3a8a84cc4891aa5425e38f86190cc14256390858507992f862238be08b5b04442d650938efa054a4e6c23d066e02324e5c03d0202061c09e49c99392273422589caa12314e42d9508f840a0512846c7011d02422e31080309ad71c146b58738a11310bc6c150878496370a842c33707563882841c18501b20192840c4f90b5e17da35dc24305611ae635c80d10d7541fe023809aa0fb007423b4bb38c8e2eca83dc5310a9d41c6437853120e10ad611e82b49f773eec3025079838a3f7a83bc6070b3617ca83ac5af03790c6e1f5831aa0e7079c06f8e229f430e9c7d050719016153a837c5490e0141b62c7822ea0d707d46aac563029d354e6a9848f092235726a9cd5309263552834c63718bf1bec2af4c5d8b32165c29b855e98b7316c62f848118b931562408c5498e7121c6395067876a215a832c6190c6d418e34e8648a0c3017c02d86fb0dea161a3acc7590e4d417e1fc81bca0bb036c15f832b1066388c3ae800300c9406e1208e409c6b0cc471a42b5856a2fe27b5c71b1ed51fbe3f787ed1b5e38dc003814e98e7120c6394fe58c3218e2637cc6f18d53e0e30c863a9d171fe43d14d1f8c2618aa334c3371d15199633486f50cc932de64081e718f932ae6558d1f039632da655c1cd038e32aa62cc5371f05313e382873898871c5c80d4c4183da3f9261ecc3b188630e40e48c40987730ec61e81cb18b130ee0e681c7187508de06380b902e2))) (q (q (ReplayFast.packedGroup 6 0x243e1c583f290a70a2c5c943a98a660ea2386c28b1581105656d884b0e190a2e1458415076520f622490490e93408c41e4415882a021c33d425d84c2097450f441590a6021c145890f1552453c24d84130d2a3d92209c4b50862443c041874908261054069851f0dba03a426b48538516414c56c43a98b7a358c410881710a60ea42b3471387a62c7a145c08713ce021c389828b0936286c1fc8729142643cc5074a1b87f2286a55ac6110c6d29e639c8a790c012ab6224854e9553145c8b84803900644e2389c0870e26279e1bf83f715fd0dfe277837e908712d44218f3a8e27021c33d87128e1b1a7c386873893b714c47f9484d854245d2389c3f70516021c24d8713109a279c39590f3176d21364f38bac8e271c4c54c8add178d1c4e1fc89da8517021c33d828a86ff146c258428b838a1c4c24d808707ee0dfc0908ab522e612d4258802f005a0074218828b0286213428d8bc3155209842248cfa909b1ca4090849b15fe2f0c4268aa982422aa47b08aac95ff45cc59484b0956b307c6158ab50e5a213613088671b922034224916086ff126c57c90b516160dfc43e881d21de213457f4b298c1e45cc25a884321b92a564068a94909b45cc4264afd8e56219c41c9048946b145c36b49878a623dba389c7130936261c34a81210e56219c43e880d1092169c3778550930f021c38989e70cf6261a4f3c72b13cd261e395849b0dae13bc85f84b5178e10f443e884915b6452c5e0490f810e1c5247ec9cf228d213625a90dd0a36183c421c01d1d4d1c568b984b08e271cac4f3872b010e126c433887d101a207433d81c515ee2c1429890ef051e2bf42e28af10b1a261c2a8467ba20a45cc25a46518ac632521bfd0b522dd09968ae883c810f021c25482651cda1a54359837f0ca2401c5cb914f20a6020c24d8715121e2e545c680d30c2e1c4c235851f0b4e213442186490cf61b7c1b78a448e2b020c24d8b2d11fa2ca430b80d30e2211ac2d3851f109a210c324867b0dbe0dbc51a4651836e10542d986f70e8d0dfe132837f07673f2c566437fa00e39b434a83f9229e414c24d872b076619444f589f313ba14bc38a861706fd19468038e6d0d2a453c829812107a62c7c58b86170a5e3f1a1d9d0071cda1a548a7905309361cac5658ab71586185c389852f08d6169c42688171086214c2b483b30ca1426e43a88450c91401e38c909d07da1d1a7e5d14f216d0dfe1bf90cd0b4d3f1e7e385a69ecb44e485f4e6d8e921d0c37b83ed0b652b663958ac915962766428886f22cd1f2e30b869f21b1099604387cb04ca020c8a984ab1582243c1ec8a4515b222be31e863908ae3d923e5c2651736226433f8b9284cb021c1fc80830f9612a4132851b0c1e3ecc7e58595044a22bc06989cf9cda1b7a132c08704ca0fe404191530f9612ac24d89ef13ea27e4457872b110621a44ec884f13d62b6c29f89cf13e539ce73986de93b320c440d88110e1e14bc2e190ec8f97021c3e5851b0c1e07142548fb31f96020c2ca8225031a083c803812113b224bc06983d9216e2944206829d078d401e04387cb0a36183c0e28fb31f9616540ca8da3216a2b44561852f11323fcc2468483092231da7e5cf990b1a06dc1174fb381e61b7a7c4c38b1eef1c7c1e64b8784ae18e24ecc72b0e62220c3c888111f66073a4e7c6191fca1c7431b8da508ae00c23e5c26513b204844e787290e62220c3e588110aa21554378844322c60e7a4e7c3d3164a0e2c4e749d9810e454c13284ab13b12b6613e8f7693b3020c24d90b515a2239456688691132213c56d8acb0c323f9431b868908ae3ddc51549cf8b32164429f90450e42401a3e4c0cd045d099613283f715b21f241fc8ad90e5627444e3826110d220ec8a28fca8f930fe44ec8a1b139e1ca413084490f912b964e38add84c219fc8a04ad987f227c2132c26515a72f0c54e8bd09563146c3074a9588921552132c72b152a09944f390be84cb1cac4f3838b09362a543958121178e219c43483d907b620344278a4d133e3e7456d8ba104ca2f0254aca9516062c2c54ec67f11312a5685a89e715912a0628d86d694fb0dbc1b380d293cf219c41c84c38cfe4122132c15f05421c841e6408784ca2b7c04384c30ddb453c88f44c395be2b04043c3f9010e27d424d83f913e22b644f3408784ca0fdc04384c30242126c5c38a951786022437644c387ee0994043914f0936130a53cc50510071a5436b44c38e56048439888830f9620441e98a7d150242fa043d0530936021c56e8a7916062c1c22580890c26131440188390ce218aa043c3e109362afc0438ac884cb0fe413289e904ca2e5c56f826507ee130a3dcc6950db91a4602280a08987126c3488a890e56220c40387310f722df404484c30a0a2e4c1309139062e1a541a986da8d231cac5698ae50c2a45e4433426587f2099434889f48f93220c433881110723e24318469187f209948a48691220a12bc27784fb1baa1cac24d8869109e27e456d89f28d230fdc132849b07f21f2439589e70d2227c23e4c3f9138d1a46225888310ce1a3c4038839098a0c3484d426595be0fdc132869109362a72376c26108961f24262839f100a1bb44344945887a251254eca9d170e02245e887291106201c262844b17852a760908a9d15622ad422587291ed91a4624d90b515ba) (ReplayFast.packedGroup 6 0x1c846f1517b8a823ec28b1d11b1589212635590530db23bfc36b46d190a221f48a0885910921b441849162a2f31c9c6b99014a2eb1414269517380923aaa8b7c6e50b492ca62df8b28a2c7185434649c78e56271a8b0c44913b5457627d89450969391602f8e44a2af00bc2a450fda1fa434a7cfc2610ce23e7a8a9cf1d08fd2a5e1a68a96a28b18dc0268284a2871cac441513b819e1492898c5411b0144b62a09136883f126c20f4a79905a223c53c50258806409440444b189f212c288fc5410e01444e27784b0a21f20742d24dd7888a142c6eb907aa1fb2084406907a94f31c3c2e18a78a1e713e425747598e121d646e050ef888a3702876c53f15bd437e43e8d69189d2016298849d088a142c2a784c1100a203a86ec48d0c01434e29885a4a19b006c017845c97b7202c428872d0dd61cac5ed854e970311145c050b58dca3fca3d7c6190f5d2b663958ad8a00714c48014a5b8cee296a856c27d0c792f6e2228bdaa0db455c55b4a5b8d12296a830c61d04da18ea81ac51106ae3e4a817c3d907a628c2811c3d912e9401e51a8982a00b0f645224fcb80fa020c05b80c520093f1e23b86649f671c14385870716852bee3858f508c6318c42af4af39f662bec2de8af29f67170c2df8aec9ecb031c2fb9060945f1a0c3448a2e9ec33e9c0cb4f29900e1302753c0bf0be50e461c88393006139ce3858709162d39b6396872b176136a689884d49ac71bfc37b8411079533ee2298c1f886212ba5f2c3910c3a1c025a3c71f054218643314b298b862e7220ac49d08292c2e30e861915652c1e27a852896071a7457fc6730d9d2be61e98b1a95cb0a9456fc6670cc613fc23b4add8d32169c371873a95b31ca43968c1e95a7153c406885a953b1a0c44c49db8e5a276a425c0310722423233dd02f107621d488144c58a1640e2151c7050e162d1a0e7c7071ea106de021809a83631cb47a84087810e073c0d881b715f22c0c396885110de19fc6f08899160e414c58541b7839e3f2c0d881cf15a506c633d8087810e0a8c29c85b3036e454c0d884c510950a8e0e78acd039e3f2c0e782a315be2b4a1d9d105095d0a8e0e783b30546073c04381b109522b4c29c845307ee41942af84d70086026c05e80e90d861b6a151c1cf010e14e42d9892f095206dc041851f01a60a8c3598e6c8547073c26482a320ca2b4a151c0870a7213242af81cf036216cc4978083095206dc28f80d30956454c54e8ad90b2e04cc0c9818900620e441fb82a30e463ca46f490df06ce0b92151c2a3081a0f1a56cc5390992157c4978083095206dc28f80d30b1604ec00d828b007a456450790df06ce0bba54ec5390abe24bc8a98a9d026600c430e8636953b06c4497915302760a2c45749c79b52411a421c9f9042a269a38ace730dad1bb619f86d88c6304bc2cb44138e3e0ea63108700839f073c38a83a9039e126c318867b08262b2204ac09508aa135a318c3a9039e19ec5648a9d15a10ea60e780871086271c25884b3087a10c431886ed229e3c5c38c870320a60ea42af812f146b0f4c1ed898c87531cac24d89ef13da27cc4ee89eb0c2e0ea2376c3f90dd9286e2858600938f073c56c8a350c632b640e7884307f218c2401cd730e4d18c61fb8615010e200c395849b0d1e219c43e82f11ad220744f789f913da271c50d903504c21bc4318480387f2200a56cc843039e0fe456c4adb825e41a256cc67b13e1283e1c5904c9087073c421871490070fdc40148439086073c5078a358936104e89c8695146a104a507c3f7141d286e24d852d0a6e286c81a84032285286e37f853b0a7a44b41f94843839e0fdc421914f0cf642fa421c087038a200c6dc849b0cf62f1c3958869109e2b6c428888f1086313c5db85bf1759210e34a8bc107b242fc8898a4c90070dfc30788430ddb033c40146319b9220e41cf86ed0c611e3e30e826d0c71073e0e7808714360fdc0d8872b08a6419443388710f1e37844f9478f81061cac2548add11061e3c433887108a6419429c855f022a16cc0db819922a60f4c0e9808509ae147c5728ad91cda453c359912901a52b96395887d1092020c24d8adb12522c7c1ec86370c7a0e2c52786f504fa3ca256ec45320ca2b2c7318de095b337845e64a8787ee2a1a554c7050e0e2f9250dcadf039d131628d84c50c1d284e1ed899e90a71c7438044c58b1e3ecc11741cf87ee021c0d88853098a073c57289f0839f073c24d91390d2a39b4507cadd153a2a620e7c72b0a7216cc0cc88830f1e283c5db851b0c1e083c2c781cf0232267a507c87d1ad2219c4388de11782414c5e38899217e1a241c5871f07b629344cf82a107923e24201815f0e7a2e82262c0870362214c39584c5141e27c2262c3f710a6126c043872b0a7216cc0cc84c5141f1854433887122ce283c829914f0e25283e4338839153a41045c544c597062a4444180890f1e201c26248538936214a4f3c3d7156d214e564867f22721a54736913a9097200c257802f004600742c790ac900702fc277870da0da183a262c4c503a61bb622181150abd0a2e29c804d0092157a043c28b172e0a2c38686ed010e19ec425808706fe214c24d880290970a2c38680870936214c30a8b8f17362e442df8415172a212c34a89e69097169c4258c4e93cf0a2c0438db907a60f6458a91131489)) (q (ReplayFast.packedGroup 6 0x7642c68723025a020c2db8ad922d2219c406922aa33f2be4563516b8c7a18e430d845c8aeb484c1fc8591248a212c3c783670aea18dc72e861b225645ac8cf457590960d9c1fc8591248a3de43c78dbf0046117486d861b085e18e416e923d072a3a042ba85b1233f46d46ebd19f15f20f4c8fa8dd6a48b212c7bc878f002e005400c827d215a011c020863905d6110c17786f5067e0ac41b7925507f249142ca92590a32363c83680d2a4b31b5c82b8f2724af495c1ed8ac113b62b1292bc99713b6266a92ac84b0f1e09f4856804105de0bac19f82b10c721bf402583f92473166491c8590a3a702dc8e9525388b242b27b0cf6103c1493633b8bae9cbb18f431b82dd1cb9032e22c845110960d9c06280cb019e4744210924d0196114422c80c523a236b4929859702c63dea929c15924a148d63619234a4a30f1c16e8639249f1bf437a83caa49b1874136924b85320952924c6771259475e6cb82ea9f23027c7c891d6a48f08a40f081970b1a3e9a32dc65b0e01008e00a802308b949060f0807f24820782921c2292485491611480170082012c921c19703c205740e192418356034c28c85d30c1d48fe14e86c29daf3f9430c82a1246609f476b523d8b3216448d291b32477082c210523982be3dec91bd1a9032d48d629286d6a4671c7c333523180d203e2902c06905d9212e1ff884aa3d71c7c6b391ea8be3187413786388a07140c6d691ef0be1397637e86f51cb945ae800911fa3de00c27cbc61d22d537be2a0844098171c8488f4ae58e12302a571cae320f62bd2425c84b1bde41947f2861908a211641fe900723fa0a1438f858b15c937be1fe884b1bde114c90284531f2d37be8918def109547a628591bd8b8639fa6f7cdef22ca163c8fe4defa3fa162c8de9155207a142c43b88310c02170c8f2484ba3d20ff47f29065009a18648038def1e7a091c142871f054a113c0108027079a0f24333866315be05942c086af109610828f4c3fd23d148be518922d87ae25d2915c5510aaa14c45c051e9a24646f444c4df58a0a37d28aad155157d46f68de91e8a453090c6f15125a24a2b12913c3851f61489602581d908ba10cc2db431185e60c42911c5d11f312dee397872b16f54416228853b0abd12ce88284b2a4431b9c1f352098b6e01fc01850db810648227b2cf790b62436c1d94ca78df61bd430e8cf90b0e329c7b2521fa3a23f1a90ecac120f62b1290dce010b6a486627985f8a17b42f455c519b816e030c1b850ed8dee43b2538c6890cee29c2825c1af23353f1e29f904a9a1334247e3514581a2451290bc33d05f9485617983e49bdf41946f78fe4a27702ec89d5213a3a6475436c5211840205a26f7c04d1bde1172907d1dd06820dc2784d1d51e11451605f8370848f1bf41239144a41b149436e520b8406070a79ec02b1e7948262188030a2d7006c017916aa40f0f341e4820702d148162af812f23f9480e8fb9131a1d244c28c7c0bb231d48060af8de31ef647fe1a582aaa3fb408c4c183dd145547ee1a786c2a3f313f423c50e78ac631027b2c6f50df6439c7b251f7870a412a1e7c3cf078d47d658c85bf163546d68da90709ecb36b47b28030a3e73c6478a86daa3df151c0d791ef23e343cc2db51ef8b6216cc25781af1b593ade37c8eb70721474e36f91d30db147b638f91eba3a21c028f4c689145547368e68a30a3cf153c29791e595860f6452351e3a00a2b028f0c3cd23bf043438051dd817a02ec21050e98e4243a28edc387071200c28e8c38d23a1476602e80c92339475e8ea86dc8afb15f42b88700a3ab02f405f86c28bbb177430751d389ea14928e8c38f0061473e2798524a39b101451d51cb869a0aaa8e4c5f10b6e06ac2fc8501238f13cc36d505d80aa41728e2c50b0c09470e2dd85b0a3832efc5d485bd176945968b28ac6a247448c56842218352048c11081e0a37f1c842a1838f0e01376e29985c51bb546f61ec91bb8cee293a8dcc677145946de2df90fca36b2e2c2228b9aa367057c1e351b1934e0f6c56851a58b323e042c85071979a2e6c5da90711bc1468e8d28bbe8283012c22e8141070a3a0284fd09f234546be0b28f7e96c32d842e28b629f9f3f3c16d82d7058a31a2730cb171cc22c62082c105020e1c028d6c10d07a146ae5618e61158944561c783c8844f089c88a51a983fa108272ec3c91cba10828d3c1c303c12d0e33b8b429baf2c4c58a8dd7163146965d48b8b176a2e6c2de8dd6a34708241e3502387b6408a8d0c3d914a5467e5638ac5157e2b042df8dd6a33b016c0638421078d466e2a385b2a0db17740b28586a05f2b142e28ac298171c1c6055007a05e41b2686c545095d129e2698f3b094e3682684c71d0cc531466868c510912342230ac6152081303e81e915b0e4d28d63828709181d279e51a89e7200d4666217847a8b4f18542d3519785da396417343138e0a223c1895195a16e2b328c9c7091ea12fee394872b17f54646298852f1739436634b90d8a21f443c43e4e618e1e17142998e610e71463e05f85fa9eb73d6c3a145158a3a1454069518da17e2b22845c61f2115462e2098030a31311342af445f8a6e157c026845f005e0a1a8c3c8910acd423638e908ca30b1bc42d25183828e0f1a816d02d10d946062418564a2ff09ac13c8030a2fb2b441e98b249bc7) (ReplayFast.packedGroup 6 0x355a7d4c1210aa93e460ba817318c13d9602e805b0dfa1bd41e64f61832e3d6609a85909e6b3fec393437f86fe3cea78cc65d23953b8e1978fa8881707bc205408b81ae022a5bdc72916f53a8e0178fd08b431cb42d04e438676390a3e1c0530f8539860f48f349c2b0cac70a47ef80a61fba4e6c3ab1399397619687730eaa28626ebc7a70ec201940028290988301dc6204d9f8a3612ba6b8c03f1bb134662ed860e99e702442534ca7809636fc09e4b618cca198c30f847696871c243934b298e2e1adc3a24adb909237b255ac04b08b929e607a8e5691171ac47ac484b8ce63d422eec4a90b610e6e1a18fd68447175430741a990ce20342a88ff30736110c55a88608247222c81e40cb817a02fc35f409f819a033c35f402387fa0ffc011809f07f206a40658453024506a628d89cf0dae41948a384ce8247212c011809f0a36405c0d5878f089e00c409182230b29048e36f836f139e1b5c11481230b1a183c6cf85010352055c25986c31fca186416e8ade8447146c36f836f139e1b5c80b82230bb213ec30781dd09a5088e11185dd01a5027e425802303561e3c1fc809f08a604b431b86fb0abe04a447580cb006123ae03e808309a91c8e03f80830b6d180e7ca8f19099d027e04f85988bef387417745758e3e0a84281c1630799132e1ed8aca83b74744874409f8046027c2298ada813f0fe4065884b004606ac3c7809f0c6e1bec37e861b03b6140c0188dad06a301fc04180c11cde326a0edc84b013e18dc30d86fd0df60fe43c78023035636a403e80310246132c4258637035606a408485910c361bd437d906506a2133c28b8f190bee329a04fc84b004606ac3c7844f013e1bec37e81db0a06436c90445038246412c0d781130b6e056c0ab84a90bf1076e04f8023089e0fe442581ab03b6009406080c5161617dc653859083b7027c31a86fd0df6008c227844307f2212c457812303b6132e089815b0b21076e37a86fd0212076c0cc861920e245a48cf91b722c50d466dc8da10b0d08860ac83cc83b70f341e5829d224d027e011844307f2212c04f807f00fa020c06080c3018a03942698421243617dc0ed8115083a0d442c881890e4208847bd435187a623ea0edc07f00fa078410780c5018217dc221835103b510767b688ea86a301fc03e81e10182030c21085911ff2365c91c8721044346cc37f82a11b1e161a0edc4cb1271027e42586390046113c1fc878f060606ac018809f0886140c0ed85910246056c11084cd19e61b7c171819683b7048c0cc81db03520424087811103ae134c38081970b22145c28f87210e3a0b7c17180d3083a41c41a886950ae9132e8b4919f0996180c416880b243a41ec88d4575a2d2467c26590fd249a35aa265c5bf23ea0f4c562409f8a8e06bc2db84cb099212a44e7809e8443048c269822103c2145c28f80d31b2e0d9c176834d0db1140e2649171096912ce37b86f90225076622986368357115c856409f8106436c11080d3044e0dbc918402387fe212c3c7802324a604b404f83f9019606ac80680312096175c30386df06de367a0d5c84b013e008c096858f13ce46c40d581d9082b18640c541d983b20f6c5628abf159a2b2c817841483b326644cd89951d46268a0d5c09f0b12008a04fc84b004604b4929878f07f2032c04f900d223d027e425802307f2032c929812d013e3f9430c82570356279c0c5904d23a2474c1a989311202236c48e82f31ae106ae1fc858b03162b648cf81ab10a220b48e08a1b171506ae8cf8ad9165221cc4288a79217a101458b418b8e3e0a8456f40cba3b244aa04fc84b00461e3c1fc8303013e484c1b783671cba032c91a412d8c36114431b409f8046279c09790690046212c4f3858b025e494c096921306de0b8c04f8f61041e2b648cf818b1652409a096c0231096279c2c5812f220a12cc929878f24260dbc1b3809f056248d48eb81e1033211ec56c919f031604b428285030d2a39841e991aa83173ecc56c8f5116860f4c568412d965239fa011c84b0f1e3de409690651fca186476b84431b7e008c13e8f8f08ba00a40c583f9072a279c114908d035616dc391922503b60b8c7b041ab95b245a48c88ff2831711742178029004636fc1fc8395211a062c2db85b1035647242fc82dd0d5a19920c5cdd7234504b6425857507f204b48ec924503162d840ec86d90dbe475428c923f232d07661fc8f790f1e0d9c0ec8e5d03ae36fc5edd0db0b6d2d862ba818b10960fe409691d9248a08a439181d987f21e3c1b78367013e39749208dbf21b648920c5c12d109615d41fc924503b23e4436c86df23aa146436191fb019a0a741e382ed232e05640c58187234d0766922884b0aea0fe409683671cba1174217916b08860b747bc8b610b2a212c7bc857507f204b4922916b06de0d9c16e8e5d088611742178b61005236fc04f82e323b2490c08a818924a2100c0ec4b618e4241b474791b324ad076656c91b510e640bc43e8f6d0fa62d845cb8a8905e63b8a096c575025a0764391c6df0c0e3d920ecc12d109615d436c83f90dbe1464361834d05da033434a92451f22279c11491b503b216340c981e10332070c6df86370c2242f48178381216e0f4c68c8a7a83b346d48b48c4f17b6223a096c84b0aea279c89583f9248a45ac7bc836f05c6027c92381150246)))) (q (q (q (ReplayFast.packedGroup 6 0x22b245dc8bb251104ee944813b1177228c1fa8683121104ee944928702760f8448288a3251a0fec456c8e30d0a19cc45d88ac914f01f403f81e1114e22f480988ce917718641fd807d00fe07843128fe5203e09ec4539013117922b603e807f03c222dc4af901311bd04ee451928d02761a0c47a83fd117504ee1f08905004a005c0e2813b027a4a3c2cd88ad07f6236a482c8a31aa6228c341895a91d314c408d855091c701f403f81e11176238c65948a391460ff494448a3a51a239c94388a3199a23364588cb311730fd448083fb120a236a459c8b1115b24c448e890b12020bcc46648a9925a19bc49348a391464a349438025002e22a409d88b49153228c1fd891d11d222cc45c849d0102020c1fd88a911720fd445682f3016e005c70e8c6d2286124c2488f2891d3236c1fa88e912022416179893091d30fd448588cd810601f4040807f01123304652849d033e241a45ac8ed115623a4479849d1959228e9469017114619fc4aa88ee9147020c03e84d3202e233428283f50cfe32e445a89051c56228a65cd01712ab4a3c2cc48cd8d1219dc33f88cd12ae43cc4aa4cad810601f403f8cb919c634840e68cac99c7020c03e807f1972338a947c45311d5240e396872f12054a1e9439288a51b0f6c450528ba02e03140618029002e009c36c86c30c3241947f2845d050a16240c5528991420f6c4735287818202dc1fe822ea50b19fc4934f37924e354e33e8934999b40340128017199934e676d906486a303141a84c45810601f426988eb0a0a110c79b474f80fa01fc0f080810e9e3112676c31d1fc9333e06280290d561e7c23b4cb18df21bf43304cab85420bb2449c48b1aa51d3e0408cb319da333c0bc8892833b0b1c16c82d31a71066e0cd819d0e9d072e0e58cb08ecf32ac3b3501980fa020480c52838186030420d50a98df242a2940cc830c52323293fc08100fe1044487527d87c6240293dc55d08c149e615086670dfa0f2293bc3fb12cb0ddc17647eb90f21fac50848e391c625941798908a4eb14fc2dc4c5f88a6317c7b943a98e2e0ea2939c02d0a8a3b8e2db8ee30b6149c64019046a46b19fc91a526f889a12ac26a526d8952174c2d850cf88b2433a137c61d04de3dca75ac5e51d6949ae1d78a04a4d317fc0f5821c95e319fc57852678b5e3662266c75d00c90276266809ca4cb222c3cf52638bda3c5a930c6b30db1497e1b3829d05d9497635786d89bfb038c6fe525b8ae6368a92cc41902d1495e21e85ab096949560828030909b1044426508f8b6e423c2d8524d84a20bfa861cf8b2185491e3848802a48b1a54805524380860282920c72f1ea148f607584cea47309fc7f2518784ee18e20edc1db00610e6e280839aa1b31c642f787469bcf1d1c2dd8de69a8319d486c4c6f95262f241798b5485730ae46378c668573350415f82b91a7d350669d82cb1a8144be29c838b037244ba295c7090b7a14aa6d3c70f230e369a91ac803098537366e0852f1b9948c6202838307c945be280922a9ab7146c2674d4b8756351a651c1cd038e328a6a3c3370529347618383e105f933ae5e68b55080a2c7a35cc6b90d7a14043a34add86920c12427c72b10d2213c71f8adc99b313c423e47398b7e35a440e916f0e7132d6223862a995332a46a386411a9532a632286431ab529a653481cb038e32d2534cca9039a34723b3c767191d1a063408c848ecf33c40e48ce08d0333640e48cea8cf319e43408a6b0ce629a2340c66f0cfa29ba33cc6790d021a14613421f8ece087a90dc035243548ae1a786bea4531e643e05225857e375a90ec25105f9486e1658064a4271e6410e4c1f89de307a908c38307cd3b8e10281ba987f06041078183187d37f61978dfd1dc50d6e11f830906b528160f38a04a413079c0bd8a05940a05326ffc07906520c246ff51f586520d7a8ecc0f100e5475e01f86370511474e07885290076148c27784d49b1308246c451cf84960d1415451c9821248428e0c4f7086e11fa8dbc00b002239028d5c5c3133208544f5484390862efa8d3c6730c991aa627686a8a34719bc326519d8baa16ca8b8cb1307a62afa8a3c6ab0cc144ae85e91d11bc5447e1528284a237155408a83a4a20f012c1d250f384f63f9285ec61f08e6199a85bc38524524802846c67d1fe33fc437186e1227d10d613d878f1b2218e41d2843500960494018443f8df616cc2db843f21e535ce33e84490c6635cc88047518ea219227a5c52f0351107e20f8f4aa0e31f4c1f3504b809a436a7ddc82d111e180436387389e6317947984e2b8e5e3eea07ac1f900fe03d4715502f810201f419288bc9ff70b7c12182a89ff3359472d865f0e851dbe078805904161dba7ebc081068a034a769c1f51da53dae0788607239d24867eb88e5122e248438483d311ee3d947b589330d06440428888750eae24bc02f805d0d9e1a5434b910712513dae0918fd711ca0f4c02e805b11ee0f347b588ff06fa0f1c2018ff907fe236468d892e9ff33f5c47283d307b223dc7b588c500ba0164176836b08011fd640587f49faf048c47280c900ba016c1e988f7233a0e2c1e64fd19fa22272091c8e5024624847eb89170b8624dc38d91289faf1c84894412380ba016c47283d311ee1c7c38d83c7125224dc201867702453f461ed88e49f670e041f34d57890a) (ReplayFast.packedGroup 6 0x10243f0875f1ca237ca65cc32b0662322474c8c86995b13d46564cb382be057426c84e909d6325464c8cad8e82181c2fc4ca992960d3c64c4ca5886e360a64dc2db192d31d60c68e7098db3a047da4c6b80ba486c0328c830066090c01b80311d023232634c1e303ce079463e8c7f031e15dc084816898cb0efc6424c63831e31f2622c645192d30fe00d802f049e09342c18477017e01ba328cd9d0ca1307e12182df0555252e274894b192930765018c9296e300340464ab3865a322a50cc2431c25280e24484811872365c64649d7983a01ba4cac483191925ae27c925692c305741e5495f82f6387a215c42b114632324aec0792035256e03c807b190e32442778fb892b3255c19c864709d61a541468465007e03c464b86651256120c70e8c8d1b2e063c6408c7d01be079c1d78e2092af0b0464b49558992307a4a8c0df03d60c024a7c13b192d252e27184dd1922324c041876e87870f0c6438e350f561f9c352868b192216bc6dc43c389fa082c02c83471f720fc407685ad1902079c63e85851e5e3e9c1e183ff2439108e1d384228603190c160831b00f201dc0048c8718fe36dc1f88347060e0c0218dc32b1c820ad41208c830636321a0a8c43709ee017c32182c102763ee464382411c6a36dc3d383091b5e320c8a484c9191a124461c8d831cb224146d985610a7e05c463e8d71075e03ec0a8494183fe13f402f8c970276250479c80d3192603b42498c389283325c32e8c85058218fc1a783490d5e322c6438e351ca21efc6ca8c930d9a286249dc487192d24e61658c82926b1d541af4931840e24c42bb816c9263248c0c78c389247122c64b49099b260adc64149078af611da482c57b1b05240609d86c70d92324c644834110c923d6323842909d611c2479c3eb07fe3712477c6090b0d23b6069888b238e3c5a471c36f0dbe03c417748b98e5622e246fc99507b62afa46ac3831a35233e58e840516a5160e2bc856f0e0115fe2bf85831bd1233630991a29197036472648bfa3a23dea45dc65d1fa522e6396872f16e122de0bc81529167007423c48ad8bbe3c5a455c04b028522a60ab811291470104037485389da223240bc8171a760b6c6314817859e0b44635456792d6280c08e89d6857325d452582151379067608781ba83070ae42b3819d03060ae42b3819d18c9201e1308a988cfb28ac12e8a4c8acf0ae416682d3057631a20c1c2c118c505de0c18c3f02ed1306244848118e9116e1d6898c862f3e3c22d413b82761a24464413b862e235494284c1027606a630c86ab0e2e333c330413b8982159c33b81a9027624ec40389db0cf9201e33b813b088a19f62c789428983159c33b831711aa4a140d480c5016e020c0148025002e009c292841d1566257c4ab893b2286127428588070982120c6ac45678cee0c5c46a92850352166c03e8029251e10744a189db088636a220ec6190d56414c38b8d390cc10c5e942831704f63f949244317a50a06a418b928f24924194221841c862f0c5c7ff44bd8a6e214a18bd2850276030c0608029062e492430c82a10316283c21091b2862f4a1446a88bb018a030c05b8029002e117483286c3062e4a2c906431791aa4a1400b802908ba009c0129065156645ac12b81a90e5a008c45d88690f6e0d4c16e88db062e030c06286c30352020c20e890b097a022465488b6883b276c4894351818602dc93b43159166236a0d4c315201a22fc18a900d0d12232c0d4827b11550c560d483fb11b606a41a883f501ca0ff418a8353121622c404488b91add0c560d483f501ca0c5406180c1010601fc48e89131202336c9118421127224642da85b710ce1c1429785bb0dee1bfc40b856710e6051c1e59008862b22c40d48351062a095c46d80c1016e08d409d807d0102242c46688b9011232fc166819305de232218ac8db03520d441fa80e510d21edc458890b11720c521a8c351119e10747e5435186a222fc1a881a90d1219dc46590f3129d06a60418025002e01fc451811511c6050c48e85b707f214b437d88a90351107603f80830b6e1bec37b8e01018a030c0148cdb08ee1afc33086770d0625820d4c0e5035223d420e867d088618dc47741a98e4a3cdc0d48912915301fc0418e01018a00a423b8017004a050c03f80830b6e1bec1a888ed0c6e326c2dd83f91152039437b88df0cc21a5486f88ac91db00a455a48a98c6e22a2455d00d1fca22aa471d00d1239228e451891d11c623b4478c0c1016e08d2476c8e3041e326c2dd83f901ca409c49148e3810601fc30485b491ab1a0c49a435180fe020c2da85bb0b6e14fc296900d00fa00a480b835109a6360c46f867711a9237e37d86f7228d23564a18c4512ad22fe33f894a9147228c48e48ab8cee253a451c8ab11ce01f403f81e1201a22c44988913196632b4090868b19d224c4395900d122622fc4519064917f24c4395900d12260314061892d0d861c1c7fe8f4b123122ee1b59018915701f403f81e11162403445588e70242244a455c8ab0cfe2562455d00d115619fc4a048ad8cfe2572455c72b110620448008f9d1231228e2218f6c827701f403f9287251a228c482813b117622b447688f511e63334342867303c222fc47888ab0c3232cc8c382f311a922b609d88a3115a3334467c68312a122b648283fb11760f84451928d250e)) (q (ReplayFast.packedGroup 6 0x30e4645833b08b632040fc81ff18fe3254276876b006a320c16e928501b632223b5c1ff192a1cdc27681f91f6e31fc19d82b300a6078c06780bb1bf6036c06e8c8919260eb4795877f0fca102c4fe8c8707c2092c90b836b1d7515fe101820b18fe325403b893518723a643b588530afd24d627682e1192e322419786c901be24d44da476b84163254276820318fe01dc7db81e3019e033461c80d91d32439c3b58c8e9d3340fc64b42af874e02ec06682a9239e0abc1218c87190601e419a88b710a63a6461c48b7875a322a3f7c7ef1c5201e40058c8708e218fc7f7445b992e0b4e61c82db19160eb41698c99187203640f1845b190600d43d8806518fe1d741028777192a22dc2b085631176323a22dc2d3193230e422d90e98916323a73cc20519290b4e61c80d905a631fc102903f05b6322c1d68c8b192a1cdc06c81e31c621f94204445b88b60e9c61c80d9041e090c0a38c8b03c6197478c8feb056632240cb8e3113421d5473c42d3991640fc1698c8f09d64a122bfc24319050b4e10781470332083403b903f019e30e4874802f048615fc641847f05a6197c4468de909ce495c64850e9991640fc61c928509c2139c6498c9121d2320c01a82d3075a1ec2943c6c906bd43a621b80cf018e04ec61c845b092232340268d8f21b6474432b90e908ed116e10781471916065c22d528581fe01dc0f183ad0f8540fe06780bb018e30e4053833506760cbc6438c8b191240fc10382030416320463e8fb7192a05e47598c83006a0b4c032875d0eee217c8358561191e3bc4776c49119193ace6fb840f06311dae03b8c410ed6158401b8ef11919133602883390c86390441980050999054602f813b01a63ee4193834b0682321c6428c8904823acc14880db0f561f9c24884931dda3234649868b19220544256485383fa082c640885319293a6614d8faa8ca301bc61c42cd8496321c1218c83004e008474c865d059a19446474e998496321c1218c830ac200bc013802124ee323c2b18c950a0236743a0820b1d323fa465680f8a4ef13fc23f5269891630e2924c0ef05c20cfc155806f192e0104646801d0c7e31f462e8c811f6a0b8419f813b074e05ec24684831926323c32e88651b06195c64c85610ae6160c0a98c9507721dfc64588271c8548761678c829d5f03cc757521981ba0614934520d80ba0ef43808e81021a359c2a446c78d8e325a7aac4ff0d79370e11e8c45052511a62348d979276324a168c2d1192d2e1e003814c88d30eb462e8c8102f6079c2348c85047a0adc19b808d1cd61e9c63f8daf0fc6054c20485610ac61ccc64a82050c0e4862234c3ad18ba320420181471b2e32346c682b305c232243e78469049e493c53d83091b86321a3e7c0df065a0eb412b817b03ce0c1c1928ec105e21efc3dd87c11c4e1f3c3ef87991c3e0f7c20382191eaa3d3a234cc97075a2e1c23491df8cfe2c72234c0df05660eb40f382a108d2321c6ba83e118321f8c3e08683110d11a602b83091bfe11a454951c7875a31f28d1cef71905451e3ef8408a287450c6c34d978906325a62ecd97191a325c0ca848d1926183462e5143803a01ba86fc48d19193bae7758152a0b31234649501f892211e42178c8ca037123464b4eb3827619143218c8f1d663262483c3e3034d038e64c86cb09c2038c31f832701a215844838c7d00a607cc80c8c85068a321c25288270d4e1cdc7ff501983e6014c1da80091c6e392c728800d052d0026003800920b1241e2398906a02701e412082b517f2320c15982bf1dee30e2804c327067e0d046428c8b04820ed44eac2970efa2752800cc9909d613b46478fff8ae632527fec52919253ed60f381e918fa0efc64542cd80f219746478057192e035405f80bb017a02dc7a58c3901e203b46908c931902322426e86cd06520c241668d791f4f07ac6348c949e9719746e24f37877e05bc794c10b23bd3a660778c39006a03cc64080f71926035405e81e702f23a646428f3709b613747948c91191e0aac15891c105660e9c2b080651c1a22da79bc0d501de30e40798c811d3232140bc81e7006a01e405f80bd1e96323c79b82ab05620acc1d38065111a1d7419987771916054c1dc83c10ac2454a7a5c0ef187203dc2448c929e6f00bc05f84789e53136c26e84df1922323c64a857f23813a660f3833117e13a160b881791c9b059c63e4e3d86520c247428e3c9be71ddc6f983a7077e31f40be81529be735b46e2c923191d35be2708c929ab316dc2fd45ad87e216b4105834708360ee41e08f1d0e02195c8fc4d5397e2321269dc7a71b5e0ebc0a94d39801a0a42690c05901de034a4afc3a7077e257c63e4ce987c2338e0e281ba999f03dc63a8c92999b07a41968832955707a403c8333016a2aac3f181c51d8e101c63f83e1037533061fb8adc997f01e41998e36873702a426e84db09be13846478c91192a326404191c10736250464445ab831e30e426c815f0b56324c26e8c8f19673bc463ac48f191916ae0c78c39015202cc26c815f02ba016c0b887a1191e32cc27484e309d632546488c990c0e31d404185f90be6321438d85ab077a0d3438080d320ae195428f86b88f430e9c7788cd908ee323431f871f1e3a00dc1de8c8505861e8263ac0b1016613640af815902ba0e9c6598c8b18ea320430385f90e66) (ReplayFast.packedGroup 6 0x28c64282c703aa036464081fb03f207f463e8c7f19160ed473c825f1cd61dfc6d780051c121d841ba863f1a8d07fe36a852883ab43a473c82cd192201ec0518c85058e075464a81ff03c6033c06380c1099a326416884911cfa01946468c8300660014778842f1b1e1c742b7863f0ca61c047208bf907220cc46448319190d0b4603d80a3190a1d743af87771fc2322c103820318fa3b9463f42cd9dda13248a441ff8146321416380cf017602a40ea8c9509d213946478c91086e124464684c92276367c29341d5814632140f18209041607fc63e81d519150abe18284b507c23c0a0ead0a71901028e05181d5190231740fd8e4318710a6e248848b191a323c32e8d8e83ab028c0ea81e3041e0a6c61c82e102f6325c6448c7d01be081c1008209191631fc64a8077055e324c26f85ff0d9a3974307891e855f028c14d8c3902f631f464b81710176361470e801d132a2414647429b830a028e0ea81e305361ddc1668c8905c2325c61c80a3207e01441578c8b192a1d843af879905a2320406c821d05a648642fe8c7d1926080463f807708de1b5464c8e9909da38da237c0cf017614a2168c1fb238e097a166c2d101b7037c06d819b9902317461c40a385361ddc0cd81d503c6081c10187b118fa3edc64780a3029e32641668fbc85a30a6c3bb81d503c60b443df87c10ebe1e641578c3918ba0b7c6408c971906087435d846f191d1aee2fe8c5d1902078c06780bb0f62322c3f78c950bfe1aec64986c50a511fbe104820518fa3edc79546bb80ae13a472e889f08d2318a237c5fd03aa325c14d87e903361aec31f865d08de32640518c7d040e08246458c950e6e13b419786a68d77033c06682b1005e11e2168c3530336075416886bb0fde323c17782431f7a325c2368c988fdf1aec3e7c92318711aee14d87770336075416880cd18ba0b7c6408c97190611b464c86bb190e092c6b68c8f0f62322c760830705fd1ec60f182070406082c63e8fb71aaa325214dc19b03aa0b440f1875d0f261eec1578c3918ba0b8416f8c811912320c06f821d0bfa0a6c6b28c870d770ca41848ebe85370b440ea8c9705c2322462e8c8101be033414d846f06c247d4183857f85fe321a237c0cf01761b143668ffc88db0cbc94342af992e075416882af19120b74641803506ea420c640848b03f6323c63e865d01463262157c19b03aa033c06680db0922486c646848b1906323c35d865d1de232642bd80a318f9066e0ea82a1033630e464b8491191a124c24582af19250dd603280dd0922122c6498c8d055f363c647425f83f607e463e8e1f18fd066e0ea82a1074e078c62e82e105be066c6408c8318fa028c64c825f0efe387c0a98c7f0ac2080c7e98c8b08d2323a12fc1d5014632646448c8305420e9c16887e50eaa097c64587cf1832428c64383e11ae9097e067841923f5096633b89a0844f11f4647419b83aa0b7c7ba82a1074e317464082e11912037c64182d103c6033c1038201077a0f140b2815d191631fc0f0889b130626644b39153113e26841968c8f08de11b47128e6104b2097c0cd41d583aa089c61c89d702ba02ec039422783aa07ec6408185044e07540fd8c8101b201441048c95040231fc1038c8b05a2078c05d80cd00ca1d743b1875f0f5a1d5415782a9239e08ec1218c871906428c65f82f7191213b426f830706ea326436a8c92855f0754168815d12e9089e0ea80cd018e030401a80371906323412182ab05521c7c1de816118d907560ea8227191e0abc2bf4227992e275c1d38c5d1902089c64c8c7d05a2078c61f92491912037c19786c902f63d8c0a9835f0eaa1dfa2bfc9d7074e31746408227193231f40f184eb0afe492464480df065e3d8c3f7457f81763eaa113c2271e31116e0be8c38855f31f462e824d82f63202113c0bb003601bc0eacc7d187207541578c7c83ab05f464081fd191607fc64a81f918fe03340ea82ab05523c6431f83a71932387c276833b0efe4a1441380db0afd075664081fd191607e463f82d1019e033406380c1186209341258c8707e60f8c4b9822703aa26ea157cc3905a203640bc82af19323c641218c83006a01943ae877708b6078c10182cd1f6e053a157cc3902f2036416881e30fbe0abc3d88001000600d43e18c83065e0cd422d8c891d66321a3d8c17905a20abc06c81e30f6201940038fec8f6339e402882d103c6036415787b11bf631fc19d820319153d8e4eb81470ac203347d68c8f0ac632541058c8b249e11a46418243183e3c647b14fad819e02ec83e806e93af02ec06689d685a303347f78fad1ff60b427d6c2b31fde3eb463e80bb02ba01ac01f82d185a2320a7d6d2571f5a3fba92bc2b3019a0aa400d80bb00de3fba7d6cfad054a051c64b9249242f0b5c6444fad856602ec0668fac9fdf325c16d8c389e333c647f78c8ea07f082410581ff18fa0b4c6404fef992e49a464b80bb1146265273cc185190207ec721c17d18f91f7e27584ed09ce323c3b5cc9524b632422bfce431911028e15980a303fa080c1058c8118fe32542bf807702f224d461c40a38566078c645833b014631741708c81192e32240bd86c901be0eb41af87bf0f76389c3ef8e1f081231fc39b8e788147322c1598c390ed601dc0008007014631fc0fc8c8102f20194429c75d0eee3caa3b5cc3902fa))) (q (q (ReplayFast.packedGroup 6 0x306c5ff490580560aac44d8c8f00ae042463f87eb077e322c0f783a700ee0cc44828c99123e324c26e87730fca07bc198802b1d8e101c64383e115b9247e0848c7f0fd60e9c1df8c8b1136323c01582ab120a32640ac8163003e00940518a7909ea320406980f11872061486549058566015c0f780770662007c012802b014613ac3b987e50eaa24ec649890501a63f0c07b8c8119123afc60c83071d8e0f8417e8c86920b324c0f7833109e639d464a489f8c82325a44dc10918fe1fac1df8c8b03de042c08683c50e02058c1d38077066200b432b9277238211fc64c8c9109b213c427e8c93192a16e43a580dd0b3e1cdc4a98e168fd70434085802b05621fac64788298cae197c38047eb821a042c01582b10552042463f83310fd51fbe1f083048fd7194c3e78c9909d6015c23282b300ee31741668c811912325c0f280df0ee61d5423647d1890e324a3d8c4870b93324c078926886770b843e74337803e00940788ea4866b32545088c9086630cc419b8c99066a321c85d833b0b911e7649d8c8e8d770e3c08483bf07d50cde19b84ff0cb7323c27a8d96866f0cc4193801f004a00ac05180d3066e0c1464383291912348461c8f4b0d7a0dbc1554337804a0c9c00f80a301a60cc4016801900560e4419b865305621af415586c306de10445598c888ca7195432d4337805a009400f801907220f84198832701f600ac051810d0a8e04442a18c7d096a31fc64883370c7e197464783eb0fd63b3464a43eb87ee421c1f9433785621b0c2088be7121d0cc664283370662322c64383eb190a0c9c1988c8700560c122e4c3eb191515fe19c8c99014613d465c450789f63f8a266c3390ac6191c4ea44c980a601546328c7c8907138427584e71926323c648808310c911f61a1888b06f10a6e03080f90536325a21cc17903ce03ec0018fb719c6393a1cac0e118710dd62448c8e863313fc0518343129e3482100c32b01be079c11e82910f4e38244128201192a137c4da85ff00f632446d18db90ac2166c2e442019db60802007cc85047a323c5d987a70f5638246d787f3001e0c6464a856318c50c666428c8f047a2ecc3d38daf1ca213ac19c817100aa31746408293192603740c78c6918fa38dc1d78b86801f13ac19c864702e2015462e8c8108e2002c0078319192a0a4c64980dd18d21dca18cc17120d6318a169c3431cad0b460c68e46859b0b8433242bb80f20c246bc429389e603c4303852904ce323c02c80a3192e04ec06982931932190415d8c891d1a0d9c6428665058a293a15dcc97052613cc07886070a520d4c36c429380b213cc07880a30276034c303852918ba32046348267191e0d341a4888b190a321c2fc81d50c8a38d42b085771a7631f2133cc9704ce10bc646905904ce10dc21784d51ed5099e27e8ed884bf028c193832f1a4232220f1c3b52126351a0eac2bb0582320c6c98c88815b382449e40a383c6028c64281d5192603741338c3918ba32040568c950412082c1028c7d191631fc7db8337076a01dc12f87c30a0e281212fc0ad192a099c61c825f191e033c05d81711c3a007476c40ad84ce30e40ea8c93017602b40b88e1d0082080680d8c8c815b075464982671872317464085ff09be03740518c8500aa078c0568c7d040e08046458c7f066e01dc70840ad83aa324c26f82671872317464080dd04be323c0518c85019e0a4c1018c8b066e0ed4056863f08fa3e542b08c9100f638a2149c0a3190a099c61c82cd065632246c98c83047a31fc0ea8c9318ba32042ff84df04be323c0f180cf075e3b9415b877f0f02382441482930c7e11f47ca85611922167c2e442cd98fe01dc7db81d51926137c06e80a3190a078c1d787c284cf075464980e18926325a056c0a3190a075464980dd015a078c19b825f191e0ed480c8e210ac20acc7d640ad83aa324c06e825f191e028c64280cf00f601dc0568c9118fe10dc100820318fa322c80c856108ed037606e80e10335097e6cb81d58146321464b82c504ce097c6448c9703aa30e40518c85019e02ec6c98c83139a08f4645820718fa0ebc04682931b860ce431f82d1191e326400e847d0daa01b4294426783aa30e462e8c81014632140f180cf0f4e36bc3e887e304ce31f40bd82cd1dca0ebc64a8c7f029a054c10180fb0ac2158c64583c7191e0cdc203847d1b0610241ef83e1005e10e439b8397072a196464c4267814632141038c8b066e080463f81d51872097c6448d93190608f43d387e30f461e7464b81e3017603340c78d851c3a0eac7179281003600cc2038c871a3a099a12fc1d51872325c0518c850582033c05d82d30a5217f418c825f06ea120c64586731a95120e0b885fd18ba320406f80a3190a081c1018c7d1f6e49aa1bac17118ba320406f81e324261e9a18cc0bb014632141958c970582075461c80cd1b0a387472c9281003600740198c83047a0b4414887a30f3a099c18383090afd0b4631f864505a10b4e362825e85a3361c647425f814632140ea8c39192e0b04168825f06a60b9a168cc5d1902037c0518c850656078c05d8e5902e20d7c3df8e271ca2063c63e83af16e20532166c20b0fde322a12fc0a3190a0cac64b82c103aa30e40f180bb1b1a01cc0378ef7191a05c400e8c83047a120c6478d83031e361c2b08c7d0c7e34ec14841d5992e) (ReplayFast.packedGroup 6 0x32046458d9d18ba3f6c1a58c991872322464282bf02a2323c24482d1192505460518151192d037e0848c7f005a037c2dc8c8f034a07c47708c94834b009400f80a301be034c1578c811f860edc64c8eaf191213841d880d5034a322c35d8c85021231fc03b85cf06350abe1db8c990f660aba17bc5851b050abe0848c7f03ca173c17b8c910762009400f80a301be034c06a86bb190a015403b833101f600b401580b50f0a25741578c868b9f16e464780df005a3be22dcc2f719220edc64c83b1004a007c05180df01a603540d28c8b0d7632140848c7f021a0cc4016864709d61ff464081e50f6a1f0217bc3b719320ec4012801f0146037c06980d5034a322c35d8c8500aa042463f8077066203ec01584e70b72323c32387fd1902079405a87b512ba1e1464a82f7190d16e606f802d08ee16e439983b71932139c012801f0146037c06980d50d76321402a810918fe01dc08583310ac236f464a81f10b3e02d441285ce8b730edc64c84e7004a007c05180df01a603540d28c8b0d76321402a810918fe01dc085833101f61afc64785b902c636f42128c9507c207c470c8a108b731afc64783b71932139c24d83b1004a007c05180df01a603540d28c8b0d7632140848c7f021a0cc407d802d08fe18fc2dc8d5919291afe1db8c990d763214323889a876f0edc012801f0146037c06981a519160434085802d23f61afc31f8659191e325c44d8c91095e147c3e8489b8762009400f80a301be034c06a81a519161aec642810918fe0cc407d84e30b7232543da81e519021ff65018fc28f6b01dc71083a7126116e602a807703e2388405a83a70f0a10941f08a10876f0ec4012801f0146037c06980d5034a322c35d8c8500aa042463f8077021a0cc407d802d00561d0464a81f10f82324427280b50ee61e147048a1107c20c146438ed11d350ec601280df0d763214109c3b7192d037e35d8c850b961aec64280df0762321c26c81a51916042463f80a30426323c27e84f709fe32546488c9903e21a2c3da42139b2e037c1d88c8709b202fc0d28c8b0d7632140848c7f066200942788ec309e6323c64c8c950c8e07c44ae40df8d763214084810d014603741788c9309e613bc2dc85cb01be30e406c82d11901037e63f80dd192613bc64884f3192a167c2788c9918ba07843328c5d1902037c6448c8501ba324c2788c8f0c8e2834532821305c626cc0078c828b97255c64482c3121230e21d8c10918fe0ec40f881e5192a320427e84f3183a323a1d8c019076213dc2778c8f192602fc2448c39031e38721d8c10918fe01dc19884d90d76321402a80b50f0a02fc0d28c8b01f600640158c91060a0f845088c9509fa13cc6478c93091230e449881591c390bde3f78a10834b042463f80fb005606942e5878505ee140427d87fd19290bde2e58785034a0bc40848c7f0d763214086810b004a00ac1d8863f0cb2323c64b83b705ee1cfe0f7833101f600b41f1895d0b43069c271840b8b3612d464843b781460b041638c891a4230e21d8c5cb0f0a042463f81ef01f600b4015889b076232445f38da1190e166c48343b1834a226c0848c7f03de1aec642810b021a172c3f1878501f600ac5f386c3190e1ccc39f83e308161c040d383b7076218442d0489b821231fc016810d0b961e1407d802b192a1f043fecc9114220f8c17b47c18b6612d2283c50724ed1a8e2c292768b970694178810918fe07bc35d8c8500aa01dc086810b066200b405a85cb192a1a8c26e84db191e32442c2865923811a8e016810b021a06940848c7f03de01dc19886bb190a015417880b5004a007c05184d901a6172c64a87c10f4e00ac649877b01e2322461c82bf06be1b1435e863f1c6a0bda2e5c4e9191e196478a42f1803e009405180d501ba034c27a8c92834b042463f81ef01f6007c012802b0146326417880d501ba034c64984f109e613bc6478c9519221cdc2cf81a50ffa220417bcbe7190d069606e8c9309e632542778c910b3e02a43c28825034a172c0e285fd042e36d464042f19932042463f81ef0d76321402a807706620bdc35187731c6e38243f682f10ac215ec647864708e2004474942f1821231fc03b833103de1aec64280550d461dcc704802d05e2191c23d8c8e85e31aec642802b17ce321c49e83a705e11fae6c98c388d47042c08484ed09d6139c64a8c8f192236f48e042f7993218fc17b871f05e3042463f86bb190a042c198802b17ce321c1d582f085ef18fc64c810918fe07bc20186bb190a015403b810d02160cc407d802d003200ac380861917ce321c1f9824107c61a8c17b82fb060e1a2c64887b3016a25743c282b3034e0a1c2cd8c831b42096c64a874b0e6e2dd23d9c10b021200b427684e109d632546498c8f1b7a360a351c077066203ec3d98e3b0f0a1db40d384eb09ce166c6478db919210bc60f7840300aa01dc17883e3127a0fcc58787a71ca21f8c71b86a308151aee0848c7f00ee043408583310fd60e9c0ac83bf191607bc44d8c8f00ae2414150865319321aec85d84eb190e0f8c48f87730fca3b1a48fd0bb190e006400f80250146035406e80d300d6324c2778c391922326c3458a3e920b226c64787eb077e322c0b183c5021231fc086801f004a028c48280d501ba034c64984ef09ea13cc64885b9193232543a5859f0e6e)) (q (ReplayFast.packedGroup 6 0x324c27984ef192a36c464840b58216323c06f8c7d01f6007c012802b0146053c05a80d501ba036c6498c89067e3a34169877b056213bc64c8c95074e324464b86411b6102d60cd80df18fa02d41a2834b067e321c6458c89075a0ab205ac07701be31f40f6833100a606640a7819b016a36bc0858c8f01f600ac05182b1074e0e3c49d8e4b1da6044c6498561192a151c1adc4f3066f181c2f943358e820f2a0cdc10b191e007c01280a309b213ac27484dd19323254649834d14f21dec06980f1053630e20adc0df18fa07b403b833101f61f0c3a6817b0335053e0cc80df0216053c19a8c9302b60d2c0858c8f003e009405184f503df07bc64b433582161e720adc15b192d068e0858c8f01be31f403b81ed01f60cc47258563192a1f0c0b880530eda1e0c73081a31902071475c42ad8216323c06f8c7d00ee07b407d83311c96158c64a87c302e2014c3b687831e020f8c0e28e611d7232020adcc8b0332042c64780df003e0094051814f069a056c26c84dd03df1724069415b81be042c0cc814f069a0bc463e81ed00ee323c029833101f6007c01280a3016a36bc0a88ed3192a14043d880d2829f12cc65886610df6044a085c15b02160544645410b81be31f4029814f055a0ec4642833718fe07b4198807708161dcc413876d0f06325c32e8c9903de0a7c32f86570c7e056c1d380fb005a006400f80250056028c480835b07c20e4487588290a8e069c353810b1b721ccc2fd8334881707bc15683b1190a0a7c00f80250146035406e80d3076f13c4649435b884a1ccc3a186a709fa1f9c06980d50ee90cde087811110510aee06f83af18f907be0ad80df18fa0aec0f7430186820d1c6448c8701b60afc4ae42bb857630e40a782ad02b60e9c06f8c7d00a600ac32e8e65239e0aa464c8c971912321c1a586c901b60b6464581f3094a1d548fa42bb82b6037c63e88b701be31f462e8c8103ce053c156815b074e014c19880a306020acc1ad8337192603741d88c850cba0b7c1708c99190632243638267057637f464380771ff231fa1d8c0df18fa0ebc0ad435b8c7e02f41a0829f068e32246428c8701b6404a180c15b074e037c63e8019005601bc05e82a903dd053e0ad80df18fa22dc0a78c3909b200b400f802501460c04069834f200232646c18d6e860303c41338c9309be32520a7c0df18fa0c040be814e860313640ad83a7004a00ac0518301017a325c16c82c719123a34642430185660aa464282f7858e325a0a7c0a901621364156863f01be31f419880fb005a11dc2b0814f1b5e375c64282d18cba0af63ef8c98856b322c7dc8c86855f037c63e801f004a028c15742ad805a0ab423c42af9dfe03dc6458e8d076a3212156c15b074e037c63e802b01a20ac40f7c3af1909056e0ad84fd192a037c63e84d903ea13c464980dd01f60cc427b8c9100f61f0c0b880bf0032387422d415b81be31f4198802d0032028c23b84790ac218fc0f78c9302b630e462e833701e232040378e1d03ce0acc14f81711dd632120adc15b191200b423b85430ac211e406f8c7d01f615cc64a81f502aa36bc0be80db0c7e037c63e8331244a3214414865d021e326463f84ed188107be01684771ffe037401684790c7e11dc2a1856101be31f419880fb03ea137c7258077001231fc642810f1051056e06f8c7d01f600b40ad833f06820cf46428c8b190e11dc23c85610c7e23840d2c77d1279056e01280a310ca34841ca8c9282a3037c8e3410b89fa13dc64a859f192104263c387e51e41037e19880fb005a042463f807701be05440ad8c9906860d3c1a4834d1912322c6438c8501b60f8c02a810b034a323c3518c950a0e324450884e51c31069606f815b19320d0c644834d190a0af41a78c8b0692321c78280df02b632641a68c8500aa042463f834f19160d2464383e30686322406d815101a201dc19880fb005a1e8c72887830b4238da085c0df02b632641a68c850692321c12083431912036c1a78c8b01a2042463f810d02160cc431f8659191e325c160873f0f520a420adc0df02b632241a0833d067e322c6438c85034a1e8c0f7863f075624f20f7c1a50f46037c0ad8c89067e32141a08c8b067a321c0f78c8f075621ea0f7c0df01a23af20d2c10918fe037c0ad8c890682322c19e8c8707c60cfc642824102a2034419880fb005a38ec3c182fb034e1a2c205415b81be0344086810b005a00ac0ad8c85034a323c0f7882908fe058c15641ef834a323c0ad8c8501be0344016829f08f106960d28c3905aa01440848c7f01b6054403b833109d61dcc3aa80db08da325a0d2c10918fe037c0ad8c850696322c1a28c8707c6042c1f980bd00323c1c06d835b19060b7c51d415b81be02f400c815b05660afc328415b81b6054406f80d1021231fc03b8331005a069464a84ed02b630e40b68c8f1df2036c4ae8c87068e4214645416d81b6191c15a8c8312762564649415b82a201540848c7f00ee0cc471b87ed0ee63824051815b191e191c5d98e21002200141d384711bf615840b8816c82b7037c06880a302b615ec3ca415b805a056c23b41a5805a069427084eb19260bdc64741a581b605440d28c8b02a2042463f807701be03440168ee1191e191c84241a581b60c0464b415181be034405e810918fe007c01280a3016207c40f281ef192a) (q (ReplayFast.packedGroup 6 0x10b4645868b068e321a07ac0d100a6002464a80df18fa03ec05280dd01b6324c64482af06860cf40aa8c99190e1de43fc815080a702d46428009192a042c64780a30ac2014c06e80db0016324c64480d10c0e0abc1a1833d0be632646438647127a3a2c0a840538216323c06f8c7d0ac2002464a801118fe007c012805303ce320407a814b9e72307207ac609017a03446cc81af2171014e06f8c7d016a32141d7814b1916037c63e85610012325419880fb01ea014c64c8109029e09343e1414b8216323c06f8c7d016a32140048c95076a03d40298c99021214046228331016a321401282131c41014e07a80b5190a002464a801118fe042c64780df18fa014c19880fb003e191c0a58e370f863884728817112ae0a5c644823d1d62320c64984891b7630e20a5c009192a004463f802d00f6324427c814a81eb002464a801118fe00b406880f500f6056e648814b8b5e12d207ac0f5191202f405a8c8501be31f4029833101f6006471b87c31ca205c40a58c990692321c74d82b3057e01ac61c414b8216323c198864712ae0a5207ac0b5190a042c64780df18fa014c1988343067a3264643864700f2381449e40b58012325405a8345190e0d3464c807906620cfc64480db01be31f4029834b191607cc3ba87ff02a220cc3c987730fca034407d80a301ea32040cd81f30ac217cc2fd85fd0e6608740a5840882a3004463f810b191e166c2d78881192103d605a8345190e01e4198833f1912036c06f8c7d00a60d2c64581f30eea1ffc1a68c9901a2002464a801118fe042c64781510ac2182407a8d991922166c440415198ba30e405a833f1912036c06f8c7d0696322c0f98345190e01e41a680d1017a002464a801118fe042c647833101f6028c71181710462182424481af19263cb46c540b58216323c49d80b4829f14043a08fe881eb13e493340b5801232540858c8f003e00940518c9309e607ba005c01f004a028c06a80dd01a613cc64940098216323c0158009190a002c1a580b5074e0aa407a80db0676322207ac01118fe16ec00580b5074e00ac0048c8506960ac4088810f0ca6053c64380790c7e037c63e81f50216323c2b18053066203ec00f8e230eea24ec3f98c9310f232440bd80f51901053e8288e5a816b0024642800b0696037c63e81f50216323c2b1801118fe0cc407d80b51c9601e464383f1217502d60858c8f05e202d2005c009190a042c647801f004a028c64581510016035406e80db19263224169833f016b326444f814e8017322c0858c8f01f6037c63e81511da61e043f98e27001232140fa8563002231fc0878053066200ac7258cbf0016321c23883450c7e04241588c9907963dec38d87371291002615d80b51912042c647815b1932191c0b680df18fa07d42b1833101f6053c0048e4a82db042c64780df18fa03ec19e8341190e322c1da81a51da5056e05a8c8901be31f40fa810b191e158c0088c7f066203ec051834305e204247118e4b02b605c41d383b51902322c079841b035a08ba084c01118fe00b4015807900f6321c0848c9082b702d4644834305e2037c63e81f50216323c2b1833101f6066a05ac0df18fa07d40858c8f0ac60cc407d80db016a30e462e8c8102da32640ad819b82f6388a0adc02b00f2321c0ad8adc82db036c06f8c7d03ea042c64785630662191c4ab806282b7004463f810b191e037c63e80fb07c20fc464583b51da639ec60c40b581b602d2084c4fb060a06e425a40b581be31f419881f517e1018e3f891b708e100460858c8f01be31f4029833100ee07b405a8c85055a32240cd80db0c7e018c64a856309d2439c3ba81710fe611c400884291c82323415982bf168a30e2031c16d191600941568c890212007c05181a301a6018c64c80b5190a037c0858c8f18fa1d040ad84dd12963f0c61c8c810846215a0adc063193205b46458741004a0ab46448109003e028c06d81a301a6037c63e81ed00ee0664029833101f600b400c876d0f06056c1d3842507c20e440d381130b36150c8c7415b855a322406d815a82db0ab464480b5190a037c63e83b502d90ab60318c99016a321406f8c7d03da0cc401280a306860bc40d18d2117e230e20d1c0631932042c32d419b81be31f405a8c85075e322408480b5190a042c64780df18fa007c01280a302da322c0cd84d909ba252c0698fc31872215c640419b991205b464580db00c6326406f8c7d03da01dc0858c8f066203ec0518e4b0ac2158c64a86c1195a1b7a0b6c10901b602d4642802b02da0ab40d187ef190d05b60858c8f01be31f400f80250146136426e80d3192603c47e18c3920ce3202084c0db00c6326405a8c8501be31f40f6810b191e03ec01680d1069e0d246458c87076a0f8c08485a10559018e05a8c8501be31f40f680770216323c198864709d6066c1d88c8901b605b40318c39076a0c0464543b1833603440858c8f016a321432380df18fa07b407d80a3067a0d046438c8b048240241f183b5099a158443d8063192a1e8c06e8783192641dc0d3419b8216323c05a8c850c8e037c63e819b075e053a0cdc0df18fa02d464283af00c7042c64784eb01be31f40f6833100ee014c3b98e09016a321432380fb0f86388414b8957047a322464180630fd5053e0858c8f01be31f407d801f004a028c06a80dd01a6) (ReplayFast.packedGroup 6 0x324c07880a300ae13c4069832701b60d4c1598c8302da32147eb829f190e0c940aa807906120be446b8d790d422a4a0b6cc970d920c9c06d8c5d1902190c11e82911b6e394418487bf190e221c1a38c8a82b7325c09d8059029e324c07880a300ae13c40698353069a0b9c62e8c81192e04ec02c814f192603c4051805709e2034c1a78c8b03d20d346428349190e090419382b3001239640b883ab1c5e023470a8c7f0f4e07143f18109821206ea02bc14f192603c406d82b3192e04ec62e8c8100b200240518c8f02da015c0ad8c9909ea034c1a68349069e32146438c8b00f2090471a81e917f21e9c27184e90f32324464a821b038a41d47178c7e82b7015c647814f19260acc64b8c5d19021b2419789951b0a05c41498c9503d6068c914815a80af053c6498c8f02da325c2fe805702e236144ca416d81e2325c09d8059014619143208c8519320d3472b4057991e05b463e814f192603c41598c970276016405181a700ae01e403d892b190e324427780d31fae0d2433241a789d20a4c64a405798ba32040d38c8b065a015c07880db192e33343dd81a308da1b145838c98834f015c07880db192e04ec62e8c8100b2028c4ad8ec319321904364832f09d6068c3de87bb0ff21fa441986a703d607943998c9518fe362427990810b363ee46488881190d05b606d816d1916069c16f84691905069e64583ad18ba32040f381470566325c64283c70c8a23e4842846703c505b662e8c8103ce053c64980f101b60d4c1598c9700b2028c4ad816d190a0b9c2bf8645075e25646548e2082db028c02c80f112b60acc64b813b18ba32041a5876f01a6325427a89351931053e1598c5d190205b4642814f18fa079c0bd879d192e1b3406d8c5d1902069c10e87970f36389c3aa91f5110e0d842368c8719160c1c64c824b1ada0dec4af8c7e834f317464085ff04ce32520a7cc97031e053c0cd41a59bfa32620b6cc970012028c0b68c7d090e2f8c64741a381b60d7a0b6cc9702da066e2438c8e82db317464081e70656015464b86cd01b60acc0b68e4909b6137c3b5416d80f6324427b843718ba320464b813b00b200246d18f951b6615bc31f8d710402320a0adc0db0439055662e8fa71901053e00480a3029715ec0b4410b814603d4746410987c2306207dcc871912052c6458155029e32240a58c8b030a3ed410783a701b6014403080090146042455582a101f6264c4d083e318fe06ec0e282190f361d5408541559916321c03f8c7f121e49f20a5c32900f206147da820f074e036c0308009077e0f041dc814b18fa065c3a6815518d6225415088a482ab13641d380a30eba1d843bb8799029a054c10e84390ac217f42e084110bf232520a8c2a1030a083c030815102aa322c1df8197134105561508c8902a224ac0408299053a0b540c28fb5041e0144030832d029e0bf44d08307032e16ac71241518cee325a0a7c1851f6a0e9c06d800907c20e2c60c87e10fca1d7c7188c6b078a31f20a5c2d5030a3ed410783a701b6018400483bf07820ee463e81971c621d540858c870e9e31ac3ae87610eee1e6470f88cb20f231fa085c0db23ea19cc64b410999120b5410783a701b60144030800901462aac4ba80fb8b56065a07acc9701ee02b206fcd8f1919036661c90e91872036c644833f190a0b1c1a18c990c860cf46438e350f4e20943f183411916036464080df031a0024051816902ce15842c283a7192a1cdc4fe887f11120f842cd806281bf31f406d8c89067e321416383431932190c1a08c8b01ba324c052817d03c615842489089191902d605a8485191d02d619f82a9077e028c64b9249027630e4059c865015b124c64940a991e63f7a031c1c318fd014e07b82d2802330e405480b10166014c4a780a300220d0c3bd405380ba354a008cc811872322400584d90146034c008829b1909004605480b101662fc2005c34d069e32148338c8a801300b40858c8f002231fc00484d909d2138c0ad8c948013004463f80df18fa0cc407d801f004a028c0048c9500a602b40318c9902121404069800b19263f0c75880f11902322461c817920e5002e0568009192a018c64c81090016014c06f8c7d066203ec05a8c8103ce066a031c009192a02b40058053002231fc0858c8f01be31f419880fb0032007c01280a301ea32247588c9300c60acc0a58c8103ce122461c8d2101de13e40358c9102e201ec711414b815a002464a801f002231fc07a8c891d62324c05ac10b1406323a031c0ad0012325400f801118fe03d46448eb11926042c64780b5190a191c005805301be31f4198806303ce280c64040f58216323c05a8c850c8e002464a80ad0016014c06f8c7d0662007c012895700c6079c0a58c80815b014c05a8c850216323c06f8c7d066203d4056814f1932191c80c8c8b06820d1c6448c8712ae24ec71a8c930f561fcc7f388f5192212b464640ad81a2014c05a8c85001232540858c8f01be31f407d80a501ba036c6498c89055e0d0c19e81551932321c3bf86470159053e02980b5190a037c63e833101f60d3c1a48c8b190e07cc1da8ea081eb014c05a8c85001232540088c7f01be31f419880fb0b5e324403d80f5029e32641a78c8b03e63a220a7c0f5002231fc0048c950b5e32442cd8053016a32140858c8f01be31f419886472032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c61c82bf01b6028c0a7895d01ba0ad20a7c0530166321419580db0292324403d800f1872014400580ad191e0afc051863f1b1e336464680370af637ec63e817102f2391c64040dd8016014c0598c850656003c61c82bf01b6014400480a31c82388400283a7076a37ec06e8c7c8297322c27880a303e607dc0f48c7d192a320477485851b2a182c6f685f8829302b46478f950c7e02cc0568c8f00a60524645800b190a0cac06d8da30ac240642bd8c7c829302b4647843709e2002c02f80530166321406d80a31f72321c6c18f950c7e404c2bd925b18fa07d464a400b829231f426c80ad191e017c029800f1872028c3ef8c990296325426f84e5192632447168f9500161abc75d8c8082971f7c64c814918fa02b4647805301b6003c76d8573191a406c649801112823f4a0a4c0ad191e0024051814b015a323c00480a30b5615ec0b7410b874e0024051817102923932070c18d02d102ce05980a5192503667d28c94816702cc1a28c87069a326402980db001e30e464b82d90d92036464182f90d1632444aa8eec81b3325c121800f187202cc061805d00121244646804d006210bc87440b3816602b464740b3814a324c02e80a309e2253c06940ad801e1f3a052c00f0729014e6448053192d01ce7428c8080ab017c069802908f1014e0078c39014604ec02a8073190a017408580a5191e190464c8053015902960078c3901c20eda039c0550276028c32186451932323c1a18e4480ab01540078c3900be43a202ac00f18720b6c02a8c990276003c05180a50166321433280731d2a034c64380d9068201e471a8c8b1ca2003c61c8491191a3b6c3ef8fe1192902ce0078c39016643a206ec17102cd02ce0078c39067e04ec05180b2814f37a415540a5801e30e403990e9001e407c61c40738276003c61c80a301a2122c0598c8e80ab04ec0078c390146014c1a18c9301a613fc1ba400f80aa323c0078c9700e60294649407380aa1e7202bcf37191501560398c9700ae326402a80f1192613fc053847880e7325c02b8c990632322402a80f1192604ec02c80090c7e1974642832b058201cc3df8e51052208ec11e8c83007e00c4053c42f21bd01ce02b8c990632322464b865d190a0b04195805501e2324c36681a280ab015c64c8319191213fc0078c970276317464080590146034c193834d06920d3c6428c8719160b0412080550c7e0a4472887bf2146468a02acc5d1902015c64c834f191607a41a48c8700f20c646448c97069a32141608055064e036c007807319261b3444387bf0f7639444198e9b09b6137c1da8c91192a31f421b86a280af325c02b8641191e190c642863f001e029c05e8c3f0555029e64b800f00ae18fc3208c8f0c8632140378faf116501ce078914280af01cc6498c9700ae323c00780a59b1a2652039c79d00af003c64b8057017e13c464988a321bd015e64b8057242e015c64b813b014603bc74681d51909015e64b813b0146015c6428073191203bc7464073801e015c6428c3f18ba32040528c95014e322c0f480731926138406e4073801e03c403981710525037664b86c906a61a540078c930db6234c4688dfc814f325c36483530d2a003c09d8c5d19020d2c3b782a919261b6c7da84c909c2029a052cc970d920d4c09d825f0d2a003c62e8c8100b2028c27681eb014a322c1a580d3055203c42648c930db6029e4698dfc814b13b439b88870d4e1fa43dd4057992e04ec12f8c5d1902015c64a81eb014e322c06e8c8901b61b24052888681bb015c64a80a719161cdc62e8c8103d613b464b813b04be016405180ef1d2a321c71a895d0f4e1eac06e88250fce324c35386a90d8a1a2c2948c910bfa173465240a789da325c09d8c5d1902028c4a88c890682348202bcc970276097c62e8c810146015c05881e903ca322c63f89010785015e64b813b04be015c64480db0d92068c052c055192e04ec02c80090f7e1eec7288f4105222f5c648823b190610dc01f803080af325c09d825f00b2028c0778e951a42321c1a08c8b075638d43d387e30f461fe4077800f0012028c3d2840718fe0f840e1859b0b5e3244273842b1109003e64b813b00b2028c159805719120b8c07782e1190632140a780a7014a037464980531932190c5eb87a70fc6003c278886506820d9c2948c8b0756102439b86071929003e159805719120b8c64182e1190a028c64b813b00b2053c06e8c9300a632643218bd70f4e1f8c05280a701de0b340078e951a42321c1a0836319160eac20383e118dd003e64782b300ae32241718c8305c232140518c97027601640a780dd1926014c64c864317ae1eac3f9800909de13cc6488c951fce21e42b08c7d001e05a20a7c05719120b846428c9700b2053c2bf83391926326418c819a829f325c09d80a300ae322402c814f1932014c18c819b1925053e64b813b0146015c644814f1a4213641708c8500aa0b8c64182b318ba32043218bd71ca205547d38e3682ab325c64286430d2a01ec4958c9109ee19920a7c05719120b8464282b3192e3174640832706860d0419e8c991916321c32181e90fbe257202bc2b3192e04ec02c80a301b6053c64980f100ae13c4069832702b632640b682df190a0154321815504ce11b464a87bf0eaa13b47288f430ee505b664b815b19321b2409d8059029e) (ReplayFast.packedGroup 6 0x3ef415e403380a631f40078c3902f200dc64480110016035405e80a324361d743b187ad0eaa014464390a30066322a028c7630eaa00dc644801100020034647800b01aa35b464c8c970d920d741839086800b00dc6448001001e30e40028938806f0004058805318fa002c06a800f187203dc6498035806a354a008c0010162014c63e800b01aa02fc05e80b7001e30e41d38011190a00dc0798c8102f2084c707403780020e9c0088c85006e137c64a8505001a323c00580b9001e03e42b9839a806f014c63e800b001e30e46498fc301ee320442b8c8880230e9c0068c8f0162014c63e800b01aa003c61c8011190600d46498fc301ee320464481790596486c06f8e3101f61d747db87550eee054c2b08c97006e22ec64c4037801600d464980f719123f0c640800d191e1b242768887192a16b46454035801a323c26f84e1192a326432e8fa480230034647800b000a004416e82a1006a32047e184df01b100d60078c3902a203ea008c00b017a0034647824305a20aaa006c05318fa002c00784dd09d613a46498fc3000f32640088c94800b090c00580bd001e30e415982ab000a322416c8c96800b002c05e80a301ee120c6498c9909ba19746474001801602e405b800f187200240008005190a001c159800d07720f0416a82cf1912320c12180ad016a3232006c2b3001e30e46fc921c800f014c63e800f187205f4003800c806708fc71e400d80020014642800d001603540078c3900a237ec0198037006a0294646400d801201e403b8c8718fe092c0544005801e30e40298c7d02fa172c000800d000a001e005805318fa079c6408fc303ea32540078c39091e32345018edb191d00160038c890b96014c63e800b01aa02fc0078c3900a238dc6fd905d1ca200142b0829108d618fc113400d80a631f400580d5001e30e403c80770156321c63f8fa11c1d001e0298c7d001603540078c3901e632040f38bf08003014c63e800b01aa003c61c8c8b03e6000464480f3190205e40038c8505ee19a2003c05318fa003c61c800b000232240798c8102f2018c64580d51bee320c01a800d111a01940038852801b003c61c8df724390006031800f1872000416582bf0166320c1218c848003002c06a800f187201440298c7d191607cc0008e371ca2389c41987930eba018c05f8073191a01ec64283b51c42023406d863f001a12244708c8f0ac23b3a03dc06300a631f464581f3001e30e4028800b01aa0004419875d00e6323403d8033006a02966418243001602e405b800f18720024018842f1b8901ee0298c7d191607cc0078c3900a2002c06a80010ea501ce0078c39006e01ca000c0631916014c63e800b0172003c61c800900f201ec0008007190e32440528c83048a412c64680b300e61d743bb817d1e5502361da808c8167002c05e800f18720acc15f82a9190901ce00580d5001e30e400480a3091e01947e18072814b322c0078c3900a631f40be800f1872001c0298c7d03e6002c06a83ad01bd018e0298c7d191607cc00580d50172003c61c8009074e018c64280b300f201ec0038c871922092c06e8c8d2096320c0528c931f8603dc6408c8902f2037e0a68e0d24350376005800f1872037464480f7091e324a06ec0b300ee31fc00383a700a631f40f9800b001e30e400480a320363f0c6408179029a2ba43bf81c50fca042206dc05318fa07cc00580d5001e30e402880090146324c7e180f7190232247298e6118fe33a446540b380a631f40f9800f18720e9c02b874d191102b61218c6c80c7014c14683c680af002c00780f51871014e029800f1872371400480a3001602fc0078c3901c23bc402b8ccf01f1015e00480a302d205c40b7800b01aa02fc05c800f187203dc3d08c891b06336465c832d0c3e1c7c02b8c848017002405180ad191e002c03184fd192a07ac0fa8c8118fa02cc07040638166018c64980ad191e003c6598c388167002c0568c8f00a631f40fa8ffe80a702b42bd8c8e8017018c649800f187231d40568c8f085e037c643808100c6324c0568c8f00be014c051800b08f23ee4069847719160d24071400b801602b4647800f1872014c0598c85057e036c27b8c9100f6042c23d863f01ba0c6c645410b80a602cc642832b01b6003c61c8051001602b464784f7192201ec15f8063192613fc64c86cb1af20c1c06880df190e15bc2bc924c81bf018c649800b015a323c02980b3190a0cac0078c39057e036c028807912ba18fc2478c8d085e3c540d24063801602b4647805f00a602cc642832b001e30e415f80db014613c40318c970276034c1a48c870216257431f849101bd042e03180ad191e017c27880a3192e04ec069834f0295018e0568c8f09e2017c0078c3900a602cc64282bf01b6028c0a7814b1f72321c031863f1b1e323401b81490ff61d7c728806502163a6a0a4c0ad191e13c4031863f08f2109c66c814919223264051805f029e052c7dc8c870d16002c00490b10942166c25b8edf02aa32540f581f1190231fc0eb81bc82ab16143058cb680c705246488c99015a323c27880a300be053c0a58fb9190e1a2c0598c850482002c029832b001e30e415f80091c6a1e8c3d58e3b0ff21f9c17d86a507c21b1429384b70946166c0d08062829f0524648807b015a323c278800b00be014c0598c850656)) (q (ReplayFast.packedGroup 6 0x67408791d10602071406680bb012e0dec28286d709ae0de4825832486f7214443e882d10de1f4c30087370e6a0f9c7cd8b52855f1a545bd819923fa448c10091650d32214443e882d0fa6294c36c86d7055e14147b8860106fa1cdc1f38a3a86370c6c1e341b58a7e45242d841098a7e16c41ff83f71e5e161c8a483ff07ee3cbc82181670a7e2dec1bd81b50b62161c21b805f0e460ec41cd8395217e21a4441883b102204221cdc53f0e4616c41ff83f71e5e161c02f843706f606d482183b109360fec566839b200e0dac36c869522722b221cdc53f07f62b341cd85b0876322bc30c85f1209618da1cdc49b07ee0ffc0b383fb22fa401c0ff80090d3244e4185884e86f714fc2d883ff07ee3cbc2c384f700be126c0b3872307f60674380861106f62dec56690430cb20d148be81ff0d32208a1bdc3f707fe059c5bd837b072b0fec197916886f714fc1fb83ff033a1c04797904310d2220c30c883b1022042485f41678bca427438c8747064e059a1bac851105a11142858f6d0c0a073481b436d99ee3e4467f4361833a372c0dd435f93a20f6c4b3435d9d8a2d148ec84d6868b0d9436c433fa18e2b2219dc51b0dbd0c9e29f85e51d6a427419385b109f63cbc7e08f7e866320a41e641678406059a197c58b13cd0cb682b85b08657155480781e88653403c1cf43278a7e179484e87190e8e44dc18dc20303390c3e187904280c311142858499238a1554030905a863327c40908b92861f15dc7978f98861b284c564430b919e2f1a184c5ed1f890c0637e86f90dfe094485d8add0cc50bf608781c085f71c2c3828b3485f3049c099803085ef121c26042f1895649ca165c70711990b1e01582ca858b1bec16341fb858a37b20fbc0f703ed056e1df815a800703dc00140e183f60382170c74122dd0b6e38e90bc85b31c64931409d81d6027216ac0291d450b4e1c29130828336fc0a042d180b235c2167c38f23c10b3639586d0859700648f742c78a8a43b2162cc4310910b063828ae4857f1c8483642bd8c362c2a15dc38d08250ade33f9134856b01246ec416b9e163d140b542b18dee4292157c3ed1cd10ab622590c28537219c7a888390dc6410214bc83b10ee44443174295a16a3d42149c83720821ba442842918e0e212a145c2ab1fd6187431c42678cde3d4212fc5e91e2d09567a887270dd24152126c741079109161528254848340b4393423f853a0a8435e423da1fe0faa11dc19f221d089e240822684633b5c83242278c2619c4324421d8126129a10dc53905163b52109c6ff07160e340dd8bda8403431456641ff959e0f4c59141f789ea07fa0fac3dd07b2267c7be8ac883e72e6c09089f883e31c6c1e49259079907be660832483db012c93d41e987020e7a0f3c3cb079a0d2c05341e586960ac20f1c3852405075e2f29044821311242a640f5821203d208ec119023a27a20eac72b21810716868921e83871c5c2ef81af8d6a1d0a0d6c7111de619320d3cddd111e1f5440f918507cd02ae27c80aa834b12e468541a39e3a11da00dc01b005604f20d0c0bd0f91066e2b3819b023604844c4419b935e04645734047808e3bd20b7c72f10a105b638b874682cf3b243a3415b840e0d2c20d41558c7219e20a9c8670dd218aa0a8c107222d053e235909b1bc1053634687d907c9052e1c292272315052678e847a821716fc74b85a482130b1440b40fb8d0619fc33b8c2681eb205c16182b718cd00ce019867f1005038e0c990b281bf00ac00c828680e300fc03840dd8a1e1b3a06dc5370a76062a06cc36724c102d6225862a816711542af40a3870a04c41d2407b9756028c03d87090f3e2e72058c6e50dc23dba057c3f5084102b61c28de280f701ec05140a9870a18649018fe4814b0fd48ee40a38e0a2ed203dc0a3014a1aac03d80a9175502ae21884b481531ad435b86950e1602a458c8f0d0b12176c37286e10832247448d8b8f0b1a266c0558f5d011a27b2055cb8f1236247428285150d9e2e0456940a98e122e72052c707175d028e38487070e161b9c09d868300f61aac35986b1166e30444a68bfd182e176c786914f080610645b780d30a42346c553836d0dbd023608d8f6e80f7026460940798bde46ba03bc07713fe04645704077823604744e94073810601741a6917680cb020c27c8fd4800b00146648cbd0612330a031c55f0b29015e37b86ff0795014e235864e80a3017405640378d2e2bfa01ac2f3246100ce33f8632802300c46b39188801f133c26a800d81d6026a005c6fd0dea0f22004c2771fc9001e1a78fd8800b00146a6830d1a7d0016187830b1a79000e1a186d506ed0006001800f1872015c64480011b89000e0078fee800300041968c8b0652321c1978c9906563214057805318fa002c06a80bf016e003c61c80090cba35b41dc83c122a605f42b08c6b1be61d72000c05318fa002c06a800f187200040588005000600d47e14005806e32240078c39057e001464240038002003c01b800b01f2001c6488c81001a323c0298c7d187200cc64280030eba1ddc70d8da31f2a158431f8d3910bd001e0298c7d001e139c2728006800732040198c8500a631f40078c3902f200dc00580f919120044000800d191e03540328073000632346c790890c7e15849128daf10bd00ce0088001001a323c0198c830486) (ReplayFast.packedGroup 6 0xfec0858982802b005400f805900b608e40cb858b0285042e1fd83f7157201840da810907f6004c08c919f22c6067c2c591692022202440e810b20061c648be41198b1604241fd8ac5036a1c840308013033e042e1fd8ac7158240444048811103a1f4c43b90d3200602162dd8ad10e8e042c20192210e4d01861fd83ff13a1004e1ff83fb0026274404281cd038e060410781a70e4204640da810907f60ffc009811507ee2b1c5628ac11306057c14d819700c22b4480185bf1042207c87e8871105a437481e406187f614c447388e5158e042c0e88acb1bc221bc43a88771016207c3fb883120f616a42d280610886126c2dd8abf099e1d1c3a180f10832222c58341d187f607445648449138e2b320e8c3fb11ce2394563800915b600ec5678511195e36348e9410b87f6239c47282970cfe19dc56480091595021608c83fb036a004c198810905ea2b1c5628ac1033e14c40858ad1010a19dc3418acb03f62b3a042c01307f6042456281b5158e0cc40cf8119158214c40858ad111ca0bd4042904f1596074456d8ace83a31cbc87a408590de21dc3c5881f106207442d491c50c0a021424d9175157d03b60768ef685eb004c1fd88e685370bf40df82031ee10a5e1fd8a2f15b619dc3448a2c834f069c1fd8013156d04661fb83fb07fe04240da81150026046429b855f08862b3456482378cfe271a08fc67f053504662c58233046e14dc2af910518b2116419788b5023d004e0d3811502120ffc1fd83f7052e004c29b855f0b16441422c82f51fa2047c4ee811913190bd645881191141047e29b91d1209a1ebc7af837b037e033c102811788f246ba009c331036a04241ff831917222e3c4f4811f022e0e5400981a7162a1c843978edd033e1cbc7d98403077235ec2d140138a6a0ffc4f4819f121a24441c0872f0b3a2e5c24f8edd1f660fa417a90270026084410b8cbe872b0c64198829707020e548c39004877316ec2df874717350e5630883950c321c1c5ca43958e5e218218cc3ff052e0cc41c0872f021204844f6853107b226f4004827713e61c1c6f0886f1016218c83d861121f50a5e08483ff072a152c090831913da14c41ce867f155a11244078811052d0e561ff83950b160ee44cf811913e10ee61ff81150b1614dc2af84430cfe271c4d1811913e90e565c9839d0cfe45045cb433187ee0ffc1fd8330834f0fdc1fd83ff034e0cc64f18ab9024204645a583258b16264a0d3c3fb07fe06d41ca81a702121c2c1d3919f22c60f4c4e88deb220216fc8be871910ee20c443787d502422b1c562819f2422100c6f341a7836a04241ff83fb072a0c941d38121158e2b145678531066245f420285bf034d0cc60cf870b0772100c90883310fae16ec43890531bc22b2a1dcc7191bda1d1c5658acd0b76185c6e74395874e0e521dbd11d15890ed613b836b0c7a1b640f7c5f10dbe027604e81ee876310841a0913c869f0d3c210439b805a00740a1437b8dfa1bec0b18112869719fc52643458cfe2eb2198c7db24210c961e989d0863726f434289f6834f067c0d341b58b1a06d2180c05706960ac20e2c0c323a20712157c26904ea00c20facdbf115507163908e07117d01de03b89ab024226120dac58902120ffc1fd83f7036a0d7c2c481c5224204848d883db0e32176c3a3899b1326100c8088381033e41c440441c58b122b1456089830e5a14c404641b587f60ffc1af81b5158a2b044c188e9102221dc8fe8de1207a2b2c33f8009159106d61af872907b6266c4cb8531021f04847b7410987fe0fdc08492231e5e174429f83fb0b1a279c8fe87211efe410c19882a10635042608487210e3a1c0c37a83f707fe059c1fd917d0e52401c43e87d3021e38cc2dd8f99033206d455c8855156d06d61e98fb31619043e1fd83f722fa1ca4428886f19d6459c8c3830a82130fdc1ff83fb0212043c0b38ad116b61cbc5cd81f310ce3db40588dc908863d440f482570c5218f45e3410f82120fdc1ff816707f6162c8d841098e5214fc08485b30bce178c2dd83ff0e460fec382810f036a2144433882d111e37244068c4f0d2a226430081c51f76141436b8b99159e27dc090855503d2110c12b86290c7a2f120e2c72907ee21444478c4f0d2a23fc38288991f760d145ac41b5821e1c14394853f021216cc2f385e30b761c8c1fd81b511ca214444c888f1f76313c5678695068906d6087853f021216cc1ed87050e5216ec4288899105a223c7dd8601189e141434a86d70b162692087c3f707fe0fec5a88ac707b626742c589ef0e522e44433889902423724406855503d2110c31482570c7a2eda084c3f707fe043c08485bb10e6100c2f3819d1e5e0fec0da8ab9080a0f2c55b41b5821e04242dd83f707fe1ca4428888f189e1a5443984030e0a179c0dd802d0032007c0ce85e31e5e14fc39181b507a622647dd88bf068a2c8a0dac40316a210141e58b1a821f0ffc1fb816716b60fdc1ff81090bce0674797819902ce0fec397887d0fa62b447d9840307a60f2c59240d781ae01d2084c53f02120ffc1fb8f2f208616c42c3843700be126c39183fb036a0cc437e819d038a080c1e382a10402043c0fa9139149907d689c81f4821f0ffc1fb8f2f033a080c1e382a102ce0fec15783fb22ca0fdc1ff816722461a545bd853f05760664391837d0dfa))) (q (q (ReplayFast.packedGroup 6 0x17402d826711ee0f1c7c48f6508421aac33542678246017c02e80590e160f5446282eb1d0e099a091c05d00b21c0c09189290e3e23dc89483d511ca231487982eb04cf249412b867f22f224ba091c2df0246099c2cb80c70172016c02c83fd046a3d82133c1230e061bd438c8721126e23dc39483d5118a099c80e892485bf0b7c48b872111ee0f5c2c6889c85bf19dc02e805b05be1c6c1e3893708061a4c34f892e85bf11ac33b805f00ba23dc6a4846b0cee017c02d83af1a210b5e34b86ce8513184c336862a843f079463d8d571ab907a637e86f90dfe199c54b8cb083cb426417b8c7883c3114c83441b9837210020e6c69b0a121b3a0cec61d048618e2088c41921b103fe23185a681fb2bcc0f48af481db19fc341868914d500ee7f284608073016401f824305be01bc0f280b7017a02fc60f80390cae03b421791d103b611da01cc243007e0b7c0f2806f017a307c1928655007200fc0378059016e0e1438f83b90e02359c07880bf007603b45008f1a81db00fc06ac6371c2501d67d48121065100e602c803f04860b7c0f2806f016e02f460f83250caa0a241c08075050a0fdc01c408ba2ba134a03ac45123d500e612182df0076364c01f806f01e202f460f8325050a0a241c0818100b2079403880b70e3e19541f38307074e03b407f803900ea332c68a886b1a6901d618383a700ea0b5c17e407585ae34aa01cc03f050a0c1c0388171074e01bc06a80bb017a364c076803b0116044467f8d31197603f401c819d00ea1da4713906b135234dc7658d2e833b12dc25d83171a65022e01f8285060e0a240388171074e01bc06a80b71b2603b401d805901160446243832f0662340a045c3a7011617f4288850b0b22076c8e8844f1711022e04580fd2411022e65081cd043e022a07fc24305be00ec01f806f01e202f460f8325050a0a241c0818100b2079403880b70e3e19541f383a701aa03b4088819903c20c6c0c98591033a17f467b8cd701fe482218dc03f00de03c406a80ed00e2064c18d42d78d060b5a18dc17119aa33d42c880ff0bfa28120f0c24305be00fc0e9c013050906760f084870ece0c6a088c24305be00fc03780f1017a307c192838103ca02dc38f8655033a01647408c6d0e02074c08883e8833b00fc03780f1050a02ec05b805923a20ffc0ce839b07d33384673848719c90f9e1de815f07724832192c243007e0b7c0f2806f017a0c9460f43319a5233140c98330815f030405743e39a5a33240e48d2485f71c2417d43e19ace157a0edcc0b03b50f1658b83d5148d0f0e0df811287830e141e543b98e020e7e2a3854500610e5658e83d514990e0601f82890c32475a199c43d244d069625c81a5193a12fc689433190d633f2197c6cd05af0b5c529432b83fa08d2192c243212e3aac1fd828886330f5459142fd9a0a21ac66342f580d208b407c429b934a0f6c56742978a421b72131c29905c908e682f83f2842335d470183c8841f06e42a3811283df080c1f7819c83d32c042e28aee83cb01bc05e82a883a7016401e925483a30efc0f241c78a361b7c26980e9034d02d62258265016906d637c86fd0cc5069e269907f099d06067f2831d0dbd05b66e087f50929050e33886131969042e38d85d50e8d042629985bd0de5035e1c78eac803f0dac00f86d880c31cb43978aba803f0ffc13b81ef21ed004e08483ff07f6004c00f806113da0f644de80d7001227c41af858b22c227a206bc9f31bc221bc1af880b0b1640444f440618212007c030872f0026042c0a180d7033e05b40e78bae82db042400f801300c2042c0a183db01ae067c4cd83d90e5e069c2c58b8f0233112414a40d7803e004c030810b0212050c1ed83d907f6035c8b1899b149204645d781a7054246cc201858b1f662e3c54a87d682331cbc0e740d7803e004c030810b0212050c1ed83d907020c1c08c80d702de20b44378727207a37843818bcd134206d43ee83e70806379c0c040d781ae05bc43740d7870205b40f482630e5e047c1ed83d3207a37844d081b50f221f746ef81d307ce3d3c10880d70666451c3b241b5902640442c58b9482db1cbc3e341198026007c030810b0212050c1fd81b511321cbc08c816d08063b747d9416d8e5e05b42dd823b0dca3d4208cd17d23620a848d9858b08062e6c08c8fb2836b06d4009801f00c2042c1ec81090286408c2c590050a6220f452841b58212004c00f806107fe042c0a183f7036a002449289270e3a42fc509829b0542339c895819300920baa0dac013003e01841ec8a4d1fca186412b86370886408c195858b1489050e1c086830cee1a2433f8181034e067c0a141a7975a0024524418187fe293c5e583b51781050e09d8143118a0d2c5298fe515b6095c18e8a55073e1b643e286950e71050e0048bc503f60dac5e386df0db216fc28286950c021ce4415410b80c2007c00981b502120fec5d5819f021619dc344867f1772292c0048bb682172eac08583db15f245944ce82a12366100c2c58fb3172204663eb880d2021042e1ed8bab133a2ee4383858b172214c479a40858e3210bc184847880c3018408483f700262d3c5a5872d130d01861fb801f07b60c9200fc06107f606d4009810907ee007c0b889e715722b1c5628721042a067c6ef878d0f121e4443887d3106a37947c68084803f) (ReplayFast.packedGroup 6 0x41947f2804d0c321c7c09d854b0b2108d605f80cf0469014604390651fca013430c813b0706162c1a2808700a241947f2804d219a11747bc82db08e6452c15391a524763df40e9454b825a151e56f82a5097d0e0e2cc812d0a6e108a028c13b20ca3f94026844f07ce186438f87af237e01441c183cc8a8b371c08244678e361064233440b881614d621e85210dbd132e26589a0893b127481045338cee2f0228aca810a3623f40e3450f8cfe3082284cc151849036606c813b02220b64283c43d01a6147c36f44f99b8e46fa043c6770cfe021c5e044f782760d9436f44ef805e007414344b38e5e12ca275c5370b0d138e84884f909bd13860cb88a30abd137e29c908e89bb1ab423a866089b70de4380420d82ca0832266c5390e01132601e855e897f0de421144b98e52170c43e8883102a204429791811b8112b60c683cc881b05741e343eb81be15221a5c40d081e034a16ac01d05a90cc609c84be858b0e2c855833107d5011e267804709a5021e04386890695021e2538087068a137c1a282a1070a0b143559053212a1992232c67f133d0e0e37d858124650ad615a855e868b0a8438f813b02be378c21a91b31f1206d403386ab0d5e0bac8d48049032d021e25384e9010e137c162c2a10e3e1332043c4a709d213742568345010e0b1457884e305421194562434589d6146436b42c5872e137c25384e109d2136c1cb84dd054211941a282c5010e19942758da309fa16c2043c6af0d5a1324150813b058a021c2eb84b90705021e2d885b3010e449a275c2a10e3e2d82274c2a10e3e139e355905309cb198c332861f1dcd1376150871f09ba133426f44e38cfe2c12270c67f1741137e33f830c89bb136c33f84a70992100c26c4011825e004226dc67f178d13663948bb7174238fc39e44cd870a0fd41e483cd23ba081c733919689930a8438f813b079249e41e381b509fe057435780d3097310f40348caa895b0a8438f822102760e1413c84ac8383040c0e044658a661c7c25c85c50dfa1192260c0991469129e33f84a688cb1c1438f92330cc6119434a85651122313a25fc12b006112ee297808c8973171429983c9079a100c0a38da684430e3c110439f873e052a25bc7290e5630aa259c72b16e512b621b92331e3a062a253c68317891296167920689470a6413582ea84f309e405144a18a360c4a24fc251060512661c58209040a0fac1e84495817a149210ec5df0439124e21583a489231ae43a244898e2e10dc3804483826a3dd223fc403001511f609183c688f702cc018430f8bca0c3a238c36306d2034a236c0bf019e08ba234c5ed01a5119e2f08746835f1c642f681ae88c7105c5944011826e004222dc2eb1dfa0b9a225c2eb05ce010477e40db8df6036a1f0c2e71a420baa00ac01507c10ee600a83b8873f00541cf41db802a076a15ac01505690abe00a82ae85f3005417c41c5802a0712109c015042510f600a8a7c815300540544065802a01920a8c01502a110e600a8f5c886f00548454435802a44aa0a5c015029510b600a8e2c885700546364429802a11f2003c015000d004600a8010884f005445f4425802a23b2211c01523d9106e00a8f5e88270054875440b802a4992204c0150869101e00a888a880b005486d42d3802a0b4a1f8c015243d078e00a81e287df00547ad43ed802a476a1f4c0150a290f9e00a91d0875f00548bf4391802a0e421d6c015115d0b5600a82d486cb00541b243ab802a3cfa1cdc0151e910e0e00a8d9c870300546c040d3802a034a018c01500610de600a8d66868f10447864331a3920f2a197c38b08223dc2194c5d5233a34342da430f8e320c3a192c0150e361d1c20c8f5a86373c942da42ad88960ab437186e50e9218aa183c257060b04547ba42f7802a0bda10ec015202e146c2f083650dba087444542fda3361b6217bcadb250637b216fc30515ba0d1c3a242b1802a1c6c54f8eff0e850a3e83d8dd3051d09ce34a85bb20a1099e0159156833308b411141858baa1d0a0bec72d1af905ee88086831f92327a0a6c10102d1048e79481688193185c6a040c798ae061467f40b982fa05ec63040b58dc21bac79a405f823602d202ecf791efd016e35e874280b3174482140218e5a219a00ac02100b6005405c80c900ba0164176837704ee249412b812311ca017c89480c71eca48cc494412380b6017402c801501720324091827312c9048e00a80c90172017402c82e507f60dda063c0150cf624ca02dc015019202e402e8059118a0de47e7402180ba016417580f51189005606480c700b6099c4948677002a23dc89488e507ea23fc20d8021126e101468382671252005489488e511ee0fd447f8021126e101406380c9083619dc02e83af1a85008600a88f704ce24a489488e507ea23fc1c180c70192106c091805d00b600843a28695125e0c1430b83fb11b20bcc0a683ad0756340200ac2671252048c06480c700ba016c1e683c71dde0df41c58fd1084223fc0cc8743125e1cbc02d805d078e100c30b82b10bb6005468d83ff11b10ac62dd891712421bcc2ea85331235066602e805b02460f341c588ff0e5e03241e380c708423bbc472840306fa0ac413389290e0e19dc02f86950e8224bc2c38617122e248423586490ea2210429987d512363ecc0cc919c84cf048c06480c700be)) (q (ReplayFast.packedGroup 6 0x27453887290b56110c31b863d027e1bec30e8f3d0662157a09fc12d027618dc37d86f505690276096813b0e3e41947f28619009a16242a34077810e008c04e83b5010e0144011809d0296078403b81770dbe3fac28a827d027e18dc6df81bd078e273c36b86c3019e05a40c686d7139e1b0c280860e837b021c0288023013a052c28a81e10dae273c361850109f63de413f413f810e04ec37a841b0442165203bc09d02ee021c02881e10dbe0b8c4e786d70046052c28a827d0142167c36180cf09f613fc2808f270b1a43940de813f00ed07860438051004602740a5851502ee09f40f086d903fa14648fd86c3019a0a7415f8dbf078e05a40c782ec857f002c31b41fd8a32148409d85b902be07f470e8259a4be034a0f0c519010e09f42cf813b1fd60b8c21e81fd04b218dc0fa81e1077a165212cc6fd0dea106c0b083cc83fb05942dc4177810e0144011809d0296145431e916b008205dc36f86d905d2146491f4177810e18e40288023013a052c28a8f7902ee1b5c38a90570a0207f412c925104ff100c2d88ad910a20c4c1a242598e2a18f46df80cf02d21b5c280818d0c1d08c63b3848b090e30ec62541fd80a2027404386d70046052c38a85150c72415c31e85f522d601042cf81f5206216fc793858d21fe01de2368ad911be0d7c8d8876700ee122c2438c4a82ef021c04e836706de18f40288023029614548b580410c72167c0fa8f79027614646c780d3057e078492783bd03fa05dc12c41e182ba16520c0c40102c20d2c928414b8e3e419430c82a10462113c26e8ade813b052c04e86df063a0144043809d0296008c0c081e114e2296c2f885af0c7a18e422183fb04fe11fc189880b23cd09fe2c691fc813b01440a58087004606040f085f10b5e3de428c83410db2027412b827f05020f3c2218dbf080a29c43948a5b07ee004c7718530879f04ec31b86f5083647ec88a409d8be2027431e434182960c7402885190276052c1b28087004606040f085f10b5e18e400582070ae507860438f790be204ec38f90651fca186491c8dbf03ea01340f085a11f1e10bc8a58e87212e00e435683410dbe148424e80d31dc648348fe83bd844a065a1a0cced010d0606540833b0a36060447e851b0642134a0c0c51b0301052e04383410c3618dc22183cf004601441de814b14e21ca42e485c10dbd172604383410c3618dc22183cf00a2008c1de814b14e21ca48a287150b8314142d5c6890cee289c4e2903914b10d06043802300a20ef40a583cf0276168437e86f50c3a16bc2b983410dbe1b642908ec307910d060438023077a01440a583cf0b4215cc30e85af0276002c1a085ab1e121b5a2d5c5210a323c3a1e7c08700a2008c1de8515029704ec8328fe5009a0f3c0168433029637c21e7d0651fca013430c871f02762b7c2d083e7054a2a0419d81c707721ab44c5837e877b021c02880230b560ef41e786d71e121b7a2dac3dd07b646e21e7c08700a2008c2d5813b0a3616d486683cf003a186c8b581e305090f3e043802300a216ac1de851b0b4216d437e90cd0b5e0594290813b0a32034c0af8163079d16d60b28521027614640698087077a058c0af86370dfa18742d783cf8b6a1b6476183ce8b6b0d041e743bd8e42186426e82db0a820ef438045ab810e008c02885b50b721b5c2d585f50b7f16e438a85150bb201722dcc51b0a323de43038f7f08f2363c7b345b58e423f9430c81e109ba11cc2a0914b1be2161c1c2923b1ef513767f2849d0dbe262c832804d0e42186426e813b0b420fc479d81c6893b18640f0872109ba04ec28d85211ef216840698473057d01de0cd896d093a01da2d9c16303cd16be15591cb0dd916b630e82ab001516ae2b986368b5341ec2aa8dc1022a083c5ce45319fe614c42978aed0de214c429780751411159e09d857302b2106a0f0c71f0d5e0a9c3314051810e07842b380510b3f1e3c09d838504f6364431c83a50c360cc455a40518b3e01442d3c6770995167e028834500a2167c0f0858b0cee1ca45d18bb923d22e122d2c42f0c6d168e09d83850811167e043805103c2008c1a287290b3d168631b8efb0c71167e33b89f3172a2ee41ba8b848b3b155c38043b38bf20ecc748456780a2159a2b9c6fd0ae5166e09d863d0c72116420d454d827615322c0c5810af1161609d841b085618da2c0c3dd237515fe1d081011ee915e6344867712ed158631e86370dfa1bd430e856107a115ce37a85648a9b00c420d845d889e18da1d6c3810c36078a1d0c13b05bb18f422783ac8417091c31c41e188ba01440438023027616642cb812d08a614dc0f087210c7a18dc30180490742106c0b190e503ce1c841e5820b027607141e6851705ba1b7a22ec08708ba15342c8432b86de0caa2b3c689237515961e683cb033a47fa2b1c5170dbd15868e58feb0db1153609d854b825a114c0f086370c3a0be222ec58b010e014409d845d089e115c1f3854d0f1e378c018829d1ee2150c2b091a50416145c2a586d68ac3363c78a86d68a9b04ec043845d089e115c1f38051240206746f1445d82be1c840288087027618f431b86fb0dfa186c22e8de307960a7416e91f3234a082c28b86db0a9714048fd45178a3e145c069445d810e18dc37e863d0492014490043838d1219dc53343458cee2f32028c051010e) (q (ReplayFast.packedGroup 6 0x4fe15a8087048e3cf402e80510e3604fc176c6350b390ad602e80870c7a11647f285670c710ac6397872b1509080e37d85d5065a0612082c2b50405036609d850680bb017402880d90516041415f428b88ce1c6c09d8285863a22b413fc53501a501a61b4806905dd08c621e920484130824358831d0e3604ec31c88e30dfa034c109c41912c1052e0e98636820b014402e80870e360a8401d81d3029503be082813c80bb017407741d38c323a1c2178ade81df1a0c17f405d80ba03bc09d8051010e07ec38d82710b5e0a0c1c28585005a05dc2c040f3937a28ec0cf8a4880bb03bc02e804d00a20824358813b00761c6c07990cd050a074c3a38419080e13dc290859083a703bc02e804d0276014407990cd050a0824358831d03a6119c1cd84f683a7014438d805d01de013409d81fb007603cc78d90cd050a16bc6df81d304121ac42f983ff0425074e02882090bd6427a02ec0510412074c3a0805c841304ec36b82b10db1074e02880ef0276021c0fd803b01e63de402e84190c6e1bf438d8da50b5e1d0c20380d90a421654256860e80bb04ec028808703f6017431b40f3807604ec028808703f60c7438d81d30c6a013422783e70e02082420c85170dbe1b5c214874101e62ac42c84209863a1c6c54f874712d608242a4802b0b5e46b2104c13b0bd6145c20386df01d2134a0e9c31d03a6106418f41d3863a04ec0fd871b0e8e1584104831e81df021c028803b027607ec31e91990c7218742d7861b0dfa0c7438d80d908ce22b406985210dbe1b5c07980e901de088c1bf84d3156a36fc11884110e82482c19281d28463442402841d38d1208c44de40d98076164202ec31d0b5900ee01d80d904fe021a01dc08701b2014401d805d0276044416c831d24a610f409680d307ce1b7c82680f1051618d417740d9810e00ec02e858b0b01017629b813b0c320c4a01dc05d010e074c01d80d905da09ec10142ed81b200ec04381d300ba014410185a30b3e18e42bf863d08ae113c37d81c50b32176c17640d98076021c0e9805d00a204ec08882d9087a03641a086df0a0a0a2c2cf8f79088602145668cf90e5616ec2f288671cfe2034571403b810e074c09d8619054246fc01d41fd8e3612440fe8744849b1cbc3958b5683a7074c0af834b0b01074e1b3805106960604043871b049a159409d80870c6a078c1c681d2849b0b6431b86fb0dfa186c30e847904990d9e028834b0302021c02e813b0c7a18e430e85af06ce057c0b18b45083603d40258f7523710d9e31c861d0dfa1bec31e8085049b3dfc2ed824c869701740288087027618640fd91bf145e0eb47f242ed8e361d0c7aa8f7e83fb0d341e8408b8dfa079a02ec1fd00ba162c15a805d010e0bb422c813b00a211441f3904d0c6a022c1a2c11105b20c741a1c8e301a50cd62f29042856b0f6c15a867313410176043808b03fa014438d813b05da0cd478685db010a439402e826d04b210ac2a083bb1efd01762c690e5074201741df844a868304ec16c840a866b0cd40fe82be866b166402882d9022204ec18e80d30116021c06c8f7903fa0bb40428cf9087a1b643a086df1cee1794078815f032e238c7b8811504ae0df41c588b91e210bb6043808b03fa014415f828b8e3604ec08882d90c6e42b421e86fd0c36106c36c91f302c60cd4872408b811607f42c583970679022e17681fd0682021c1cb808b219a074c31c86fd049b48042cc41d3809a074a045c1fd00a206041a0808505b2044409d831d01a6021c38d8457089e145c1f386df0dae0a2c074824d0c6a0fc4045424d82760c7408885170dae1c6c1d0824d21c90d0604381fd0c6e187437e839724020cf62da8578863f04ec28b86df063e135a18ec4170d662a7a0fec087027618640fe853706270aec081c63708a2040a0fec0870c3246fc09d81fd054200ee16d82591f0600ec02082ea85ff1a2452941fd827601440fd83d903f90bb62c6902285c709ec7ba855d1b21080e34182ec8197163c318409f8c320a8404f8e8680a31a0c028409f8b4a062a028c09f00a20ad204fc2e304060144043813b0e3e18641508b471d0e032c04f84ff01a648ac1a1847d0e3e0a8474386190276088417385a504b10bb633b8b0885d31ca43958c2e85c7080c043805104ff09fc15fc683056b19dc5e5427f8c320a8416d91bf02763f9412cc78f04fa00c20b0c13b025a0582101c68900a207f63418a5283c3186c30e833083031a24341867714dd05de110838082c32b7c15281030c6d052e83280868207186422c84be813b11b43074077a2422b02028c087013a007c043805100ee0274081858f0b01040e081813b0be20de4096814a813b01dc043802300a2027436f86d702c20dbc0bb8515037a167c0c041bd819e14043864181820604b409d878f00621b7c1b789cf0302034a0bbc10302761e3c1bc812d02ed05860288087013a273c36f813b00ee04b408183e706e2374430785890b1e463c29c87af0b01040e00c8459027e166a04ec08700a2008c03b85210a32027428d859f025a494c09d878f06f205dc01883e70206163c70e81bd019a058436181130db2080c92841bd82760962081c51903c2148409d8103037a243c20041e185fe3aa419e86d8837b0d2c20041778276052e30c8422813b014428d80870046141403b812d0276) (ReplayFast.packedGroup 6 0x39cc7a8403596f621f43e983d7006a269a046c70b0dca2cac4c7808d13bd0766397872b056230cc4f2808916bd072e38b83b883670c6452941ab9e1a3d5c3cf41818112067c7df41618d02328c0e58d1682271c1c0894157963e0f4c56540fd8726083a01ac98d134625e401a8992800703f41fd83fd000504fe397872b16ed044e384870b1665000e00180fd0276044c096815704f6494c3c783ed06620e92001c13f01fa05840c081ab0cee1a240018a5b144e271452c8a6d088a1cac8b689db1fe6126c532852f1e4e29820c0c161027e19dc33f800317e628545578bdf088a30943958bdf22da3fcc24d85090a5e3c9c6004161800604fc0b080fd030206ae13d86390dfa3644883916a830319dc344800314b60e0c4e28a59030229b20b0c6770cfe2fcc50a8c2517be0604287413f827e044c33b80fd000604ec0ab81ab0f1e15341c4840907ae26820abc6770d12000c527413f822619dc34480fd000600ec5968a39168206ac13d8d910f1e1cac433854d088620341c4911a822719fc0018532820b1bd410140fd8cee000c56580030cee00ec38940d98a7a0e0202ec05d1645021e2ea808680bb0f5c4d240038d121a0c0018a530cfe2f14879805c81a3463c307408783de1d1a02ec683000600ec0ff4003800600ec0ab8104800f224c6398c71091a31da001c68900ba00ec08290651fca021c2c481e90d5e3d34001827b0b1e48ba001c03b200e04ec096906508b200ec0fd80231fca16240f486ad08023adc357878f04b20de42c7865301a202ec0d9919707e6000c74f80070c1d034609d827e810f041401d80d101b2021c2cb40d981a200ec4f340d181a20fd401d813b020a07ec30c805d01a204b483284591d6e12f40ec811315b203641e980fd10a220b48cf8a1b22e1036609d810503f62b6430c805d01a204b483284591d6e12f422181d91fca008c344803b02c2036435681e881b304ec02e812d20ca116475b8fe504b21e3c17c8379027e186425e803b01b21abc329823101a504fe0d988a881b33f940f4906481a304ec08281fb00ba04b430c81d91fca1a2401d8b7b027e09ec138808705f6034423b82050d2a295401d8e3f01b1081630c8d091baa125415440d181a21ab48a282a90db613c43324161946e28744dc84c5146504fe09d82090209044e832853902261ab409f85b109e613f46ea413fa29245446ea411399f614e42d885b7040a0eca082c05d020a163c09f4105820a04ec0fd8113027f19fc09f411380ba162c01d867f07ea0c2c26c8bc680bb091c02e81130d121a0c0b0827b14a5091e02e803b0d0607fa0e3c72f0e562de20c0c72b06e905867f2811280bb044c01d805d02af002491c900680bb044c7f2805d007645a413d86891489021e7f2827104f64194026813b0c321c7404387010a8610aa03ac6eb0a9d01760898fe500ba09ec8328443027607ec011803b00ea055c1e2852f07ea2dec7f941579fca09c413d81c720ca013430c813b0e3a021c16d8103077206042d0407580ba0fd403a859081b3473439d40758276044c0fd8b7b00763f9402e827b20ca013422186190e3a058202ec2470276044c0fd802300ba01d4123813b022607ec7f29065009a186401d917d13ce16340f486950d5a1abc7a687290076279c392844301b20c5c7bc88510516223c8e18c4e80eb1e3c7f2825720ca013409d81fb00760a7c0f486950d5a1abc7a6803b05f6110c8be89e7233e1ca406c91710a1601d43788ff281b31e3c221813b089e153406c83910366055c1f990250b510a7e09d81fb1fca095c832804d0886186401d871d08263a0422e82db06fa37dc36f850500eb45f48cf91710e5201d41e9837513a101d64ee8075207229ca145c9db22c5091e09d8113041307ec011840083d31b646fb86d7211219920e3cdf724ba0aa20c0c44f096a071a0b0c0871fe614b438041138cfe1a0c5e28181094e044c33f81e907f605820f4c03b1639044e08283f5022619fc08281e900760c2c5488bc311aa2d4a0f4c4b700760bec5988b3f165614bc25c8b3903d20fd418541e990a23fcc2508445164d044e341867f178a044c0c0c13b03f5044e009811282c30f4c564413f80762c741eb8464817b02f414f9196822719fc5e3810507ea19fc0898a910cfe2f0c33f902b16a5044e01d91de820b19fc01d918c82071ab423a8664810f04ec0f4847307d9017601d900680a3090c155403b810e017408982e302060584082805d010e00ec028871b027d0586043805d02260b8c0818051027607ec2d3411380a2021c38d803b00ba044c0c0813f8c320582089c11302060174028871b010e04ec096813f070a09c4141833106f21c0431a8014827f04ec02881fb0679044e0438fe50b02040e043810300ba00ec028813b027e04b413e826d06f21c6c12c83e705f2163c089413f8206021c02e803b1fca014415f871b0276494c104828b025a1e3c1f3858506f20be4089c1590e020f2c0898635083210447c38631037d040e02e808702760ad41238103070a09c414183790f5e0602081c24700ba021c09d81810c3204fc2f88102848f0ad402e80510e36021c09d81fb025a091c09d817704e216ba123c13b00a20174043812d063a07ec15a871b027e17c414083ff06f20be41f385850e02056431a85ad02263e1c20c8411037d))))) (q (q (q (ReplayFast.packedGroup 6 0x76016801d0279087e2918ff5057d03fe07f9014800f001c10f430b891e121468743098dfa110217fc83f1011099608d844904ca412217dcfa508810bde21e86de859b106c1f3904c84df356c25a8da108da2ac2075c0eb18bd087628d821d0c1d03ae9478453220a36a4022801504de026c05f80eb096a20ba0c2c4670e3609cc2ea8185063613ec2578329005a06ea139c4110215091e38d818483ff16ec2e985d71ad610f43dc419988ce070c23183e90332034a0f7c38b05e20f9a0d9cfb1086e108a0bec7070e122e8a0abc709059902c60588f5081bb091c59081ef01ba16341238b170e1205f2089d28f18be3dcc09381330835037606e815702260fec123872b000629ec43482951ea222643db84430e0e2c9458f8619006a10741fa863b146206cc586825706ae0c4206ec1ef01ba055c089824701b22c52089c1570e562144433886f10720bec2618113048e2c520abc72b0006044c0ff91691ea20a54383844320ca055a0ffc1130006463457e91688227091c39581ef00063d44384858b162d037606e824700062c4c58a84450e560a5458a40dd83de0bdc00180dd0e563d442c58709078a00d408940dd8e56467c8b8886710e221a43ab8899209e45f40ab841d03fe0374139902885f7091c0018395006a413c59e42f7848e1cac434883b1626185458e40d9a51e04d406c424785ee091a0a9c86f10e220dc0a942f78e16000c1fa82e5849a3d42123c24723290b8e1b286dc839718640e542d388863e1a166c617029d0b1e204827b0dfa18e206cc45303c2081406c855e857f081c1c082dc851714e48f8909083df0a2c4c6828b03de0f74518428b83de0a2a15ac61909790ac622883ec823b438408e899685170f54916425d84ba19f412d8a7483df07bc59081ef0006279c01a872b039e2c7a0f7c24703dd0226044828a82872fd40a18bd48553151409e42a38e563d420bec72b02f90a7e3cf81ab09ea11b468c428b8a1a131a13fc97907b629d2123c72b0e1605f211dc51117b9089e2f7846883c33dcc94781e118bd00de34b8227006d083e1078fc0846f103c24c421d8baa0872042c0852331021e37c80868463146c26b420f8e320c220d4c1a903f5082601682c6840f186c22e42058a764622101c72f047507a63908434829f19dc0a741d58df60b4a0e3c707234d059e1c2920081931c44064410d972e3e745d240bd89be12bc067814509c500d61fd803481330d8c17340878dfe021c8ce405d8e2e07a201ad0f3006a0e1438f82a100ba02646f184e7040502661c2871f05420f241e6820701320fd42108e670179026638f82a10d56414c332909509c900d61fa803500ba0bdc086403580ba00d417b824d0006162c17d8f5080db1bfc29e853b075e0e9201ac05d00da0fd4001803511322c92036c3f505ed0176036805d0132080c42681c7070a1c7c15083c90806378c001887d0fa63d443738709154a2dac90a8c0c813301b41fa81c700063d443858b2280bb01741c2871f05420f241e6820700da000c04c8169094a0fd40808611038e3dd412b8f5110d21c2441d862d1809026602e81d500ba0e1438f82a1079201b40018411038e059c04c8f5082cf059c02ec06d00b907a621b84da811b187c896406d80da02340f48203870a1c7c15083c9079a081c10183f51eea399c0c382e4840709e438f82a104420e141e480af086e0f3410383af1e3a0fd410140af818602ba101c34f0cd507a6046806d0406000c44c41d587ea0e1438f82a107920f341038e6723ba10840ea80c303d1080e00183f5070a1c7c15083c9079a081c73391dd0842030c0ea825703d2048c3088bc71752491c31641e9870a1c7c15083cd02c645ec1d741d59eea382c172417d80063d42046c08d00da0fd400182fb02d72dec7a8408d811a01b42c483f502190236036808d07ea162c086cb7b000622647a886e50e160a8c597883d167d023603683f5000622645bd8f510e162c444c88b3b0a2238ac1fe89e080db1c5c04682a100da04341c283c90822100c1e681e904ae06247ba410d8e2e0234036817d070a0a841e48411079a000c0f891c9020204347ba919d04ae22e40b5417d80da02341c2871705420f242088403079a165c101800302fa07a47a8886704ae1b94384880d1eea04540c3855105ca2fac5f7835303a9080e04683850e2e0a841e4841100da165c20181351eea095c0f4c003211a12cc7a886e70e122da45518d1b180505ae7a8908d0e122e82036c08d070a1c5c15083c90832105c1e6816322f607a40e1816b002e02dc036835083d302340b3c2a1070a1c5c1e4841107fa059c1c2871705420f24208917b0832105c0d781e91f960c520f4c385079a058c0b5c3af07c102361fa808d000609340f4408d87ea02342c5816b02fb000c39786e10e5612cc39390e316cd05ae0018f510dca1c2c58e8b21107a2c52046c3f502d60ff4001824d10ce3d4441c870b011a2c542618b2082d70fd41fe8003049a05ac57d8b2082d7000c126816b1ea21c2c47d416b800609342c485370e2e21447a888590dca1c2c58e8237023e4504102844304ae1a5410186fd07122c4c10484731bde0bc4335849b02d613ac2dd817d163105ae0ad816a84130e1c19880b307d9081636782cd0a2229fa101c537097a0ea41d2861f066107be1eb89a283d3) (ReplayFast.packedGroup 6 0xc2036c27b1eea04940568299006236b40d58fca804b09ec7ba804b070a0f5438d81e107fa0afc09e802502020f2c20c809d00da0b641a1409d84f607842ca408f805e3644017827b01ba3dd40478135009645aa047c02f04f603747ba83fd194e00bc13d80dd1eea012c1fa83fd08a204ac05e863900f30c5420d406d8df61c6c0808599041e05d44778d18808f3a04837402f806a0fd406e838500f201b404e8047005e009c1ed402f8b160ff4390838501d204e4095808f216600bc2518030811f03a40958139011e0ff4390838502ca00be017830482cb1c841c2803105320f240b283cc81d308140c3408f87fa1c841c2831d05b2044418784f91ed2034c21e851709a6133c71c808f089a00c41d78262808f01e406e806d013a03a41fe90170a360e142c6804704ca007400d83d704dd03a61fe80e90b31011e3908385030e258c02341879eea13e41d7413f802e0f82074c09d01ba02b414c829d01d2061c7ba812502a103a606e838500da0274056829907ae09e4390807905b204447b48ef507c20a7428b84ce813b01e403680dd027e0ff4135858f060e027409c826501d208c204ec0dd07fa01e428d8307034e405c2c7803b1eea0db412b86d70886027434a81bd0d86068455881ff058200cc6158c2902ae301a183d0170e36119c456843d067509ae1358596860b04e4095830684d7037409f806d007609ac165cb7b05823d42135c135040a03747ba826b0c460db41c2871b0b3907662338406834f0dbc0d340e9813603a40d3413f81ba00ec1828727209e1b943848c0917da20f4600406d81ba01b409f416582ca0ec2036c0dd00da0ff418788b900763d441c88f51023e1c1c5c2406d81ba0ff401d83ed00d9050e23582ca80db03741c281431eea01b41fe812b07a622e401d83bc80db03740a18385026a3dd438d826b074209e403688b904ae00ec7a886e30e1244fc4a3418784d63df4056815f053a00e48d4819709f205420a1c3fd01ba061c12b803b0d2207647a8814307210fb634881d904ae3d4437187090e0e44fc6004187830e04fc06e41518e420e1413c8f7d02be02bc91d81db02a200c421d8586830f03747ba811507fa061c193803b11720e4e4418f5110221b943838392830f03741c28f750e360ff40c3801b0552007400c86230e0215240c28592830f03741c28f750e360fb41e6818705d50fb606e8f75070a0ff403c88e30e360c7414c859108ce061445680d30052188c6cd43e3815e002a1f0c02908c223aa1edc0290c4641321ebc2f10c463f1a02dc5f300b50f5638d84171cbd01e601a83f501ba01e409fc03b16f604fa183c3bb0c4600c4380855b11d504fe1838f5080f30fd406e871b027e0ff401d838500f2095c13583d5076901b603680150e02371c24943d58a7213341d09159211d0e8680684cd1f0e371c215407981ba1c6c1c2813f1eea01e401380290c461564380407981ba0e1409f83fd1eea04ac09a83d3027200ec03c83a0877711344a2800e80f322e438d803b10ce0eec7a88839209e1b8c373817d0c5614dc8268443041e047c22d807905320a748ac849108060efc27585ed01a60f5491e84d487ab2f8454d8d1b16b90f4e38d830f099a137c0f8829922b10f3e38d8379002a10ac0ac8ead079610640df43c58e121c1c60043bd82fa3d421ddc86f1172214209fc3fd027d0ed67f883a186823d441c8c707178104fe01a83f5027e037401d83bb060f22643838bcc827f00d41fa83a101ba04fc01d830710de413c39386e110ce20341c842d7883e0b5a1d9c7271ea221d4374872f016a21143258b6487430fd401a83b3076a03741d082c1077700ec3938305860a21ba1dac035027e0ece06e803b070a0c1c437904f0e4e1b8c37086e510ce20e44068393022a0ed41d243938aa22e52183c83710162144374872f068218b41838392827f037401d830510de413c393813f0dc61b943848867107220341d983b584ae18b45e043b39eea0454193855117d90c1601d883710a21ba4397872b096618b45b38257060a02d21d0cf7d015a0a7491d91271f310e5e08584670baa091c20b8f4706350e4e39686eb0aa22d8a1c8cbaf172a268447489f2863325f4808897a834f475414b40e79f2a3a448fc8fcd1f45034600385830b29027604e81a709a6039c068417982f20c6462643899fa6336436b436d91d60db21c3c4d71c720c7a132c55d003a09921c1c5591bd10ac6308913e81571164158409d88622554055809d09690db6036855e8697111c1a5436789ae135423780f108590d4e78e8dad22a50c4630f83110cc10c2637f83088287219c8a08dab107211240a14351930242344bf434f816a02c21a5c44916f90bee1a5860f09620bea1a5ccd9222611021a0c72d0e5e2db219ec3e313923542185c57107990b0e0c4858682ff05fc0034161987a0b0c0b041c9825a0e020bfc55d194d05e61b6817f02f2335a0bac79f09ea06aa0b9c30b02ea316c0b9834a80031d9c61e848514d200041a081c919bd05d60ba833d06810d2e6238c4a868333bc2428cf0867b05fc0bc8cd1090a334a196c183000a031a18fc4cf1f2a001a18ccf9118ad0c5e30680068627149c003430b98a20c2c62a8c5286231bdc22040c7818e25c215fc04b01dd09960258460818f289451489b704ca288205cc0b9018d)) (q (ReplayFast.packedGroup 6 0x118c01a83730e36018c37d861100e203b402e8fcf002e0114074805e80d7037400e802f0c32018e1c2857d1eed00d606e871b070a009415a853700ba04e4031401b87f60074012810b042601ac01780dd003a0e147bb8163027a010c4e5801b004a00d4181837301da0cb2035c3fb01ba00bc00e8385209a188429b808d0e36009424f821302720cc405b919b00d604ec03e8168806b00bc06e8385003a0ad430c871b0306084a00ec0dd004a007401a8079848621748e58a9e806b037401a801d0e360094109801b047500d6012801d005e037438d8385209a14dc12782630461007601a83a300f2166401780dd017a044418e82d9006a1c6c03c80f70552005c069804b007a006c00e8623070a148406840f780f200d406e802f0e360e141e68163027a012c31e40f58162291203cc3fb00f2037438d80bd005e14dc0c382d9070a0c740888035004a0f3407a919b06e2348407b855d0af6001a07ac0dd063a00bc088871b070a03d418280270ac503d601292431caa0adc07a80f3800a287a03cc0dd005e0c3c01a813902560e1482681e100f102f61fd80350746037401a802f0e360e1405e80f3003a006c311857d079903ce01780bd004a19e401a830f0b12070472a81bd01e605d205ec035005e02f414f8598817b00bc06e8385004a41342c4812b0272078415e8e55043e05fa01ac3fb042600bc012803509de037438d83850616068201ac0350b3200bc06e8327042600bc10680dd017a405c18a420f970a2e545d7880517710836109825701ba00bc1c28025041a19e410783b51f8e09241eb420f804a084c10680df04ae03740178385041e3f1c2f282511d6a106482b81bb24e9083e33c83b4841b084c06e820d005d02f61c283ad017a078a106c71b070a0f241e684170aee058c3a1820f075900d61fd8034817b1c6c1bd8163037e10641e84035805e14dc06e8385209a00941098249006a0a1c031c0b308bd00d6017853701ba0e1482686350abd00be1fa80dd005e0c740318025006a006c05e82ab03e30fec08540bd817a00d42c9405f948a29344ba8a4300be26f201ac0dd005e018c1c2812b027200d40f8859707f603741c2871b0776009480b8031054a09bc6f4403580c6037438d8385006a09ec16a820d054a0cc41fd831484f7018c06e871b005e0c74012820d07060aaa106c0dd070a1c6c031812b240d00be0178594817b037405e806283070afc31d40bd8e360e1423380bc805f0fec017859682d300140c1902e80bb009476a402f81ba0e1438d80630ab200941b98139025605a41d487af00ba00bc14380ed00fa05ce00288da82d3018c012812b01ba119c0b485590e360e140f3406387ea018a091c71b019a1064248410b8d560bf40fd40eb89de0faa031c59707f6042c109806301d6048c2ca802509de070c06e846308ce1bec38d83850aae01c40d18adf000e3aac00b83e88247084c01280eb01be13bc03180dd024606142a4412384261a4406e8467004a03ac06f81bb0e36018c37d81230216070c12b83850a72155c03881a3041a414c3048337000205cc4b3420d81da0c5c0e4c17900020832075c0eb00c6084c08581c3035207242ca42798e122e320e4c0250a76155c29e81c908ee01c405b83128217165c1fd82790426037438d8385004a037c13d810b10ba481a13dc27b042609e401280df09de0374031826f0a9109ee06e8467042609e401280df037613bc38d80630df6048c1c28691030a15242ab82b7029201c418b800102f2259a13cc0630426037438d86fb08ce048c13886fb070a00942528301055509be233871b0aae23ac1ae831f04d7181c1f484170e8d02ee05d85f306e20314212406380c61652131c02504c502ee05d8ea684a31c6c1e88e710e8d018e03180dd0e36157c1288f7484c7194c8e54251804a36940268c2c8477472c118d1ff0e8903ae075859480c703741c2871b0e02084c31a806284273dd406e420f818a1af2106c969211a25ba0ffc523000d06f61b98182835704940988030834f08d46cc41a19b4a3c8a0c3c25105bd02ae8068619015613320c0d19314bd05d611982b91a4503ae7c280ea82cb29744df8a6314ae060451e41518e5a1cbc541414da20a13ba083c3a50e02095c158410199b606640c240e987d2134a05fc71b042502f60a683cc813b011c31d409b81a6089c20c820c811f143411d40858e36119c456843d01a6148417a406d89f61d0a01ac0bd128a137a017cd771c061d12012c3fb006a00bc6c88025005e09ec04780dd07ea3dd4025844f00da0214092815f015a071414c8150810b00ec165406d805e023c13d802503c20ff403685150b3101b6017827b01ba3dd404781e100960ff409e8101004a0fd4036924f23ba3c7c2fb406d804a00bc13d80dd1eea023c0f0804b07fa04f408383f516f600ec8fb83bc804b00bc0128d90801b36a4021800d0136133c05f910c804b0374017827b07ea1c6c04781e11eea04541fe803b0886012c042802500da18e447182c70df6026c04180e5202e134c2828591058616ec04e8727209e1b947b78942813b21bc43b880b10621554300893e80db00bc13d80dd1eea00ec04783f5070a1c6c1088025024a113c025844307aa078408a83fd00da027420d807d016e03941bb80051eda237204ec71b0e0215241cb8fcb2496) (ReplayFast.packedGroup 6 0x45445c80030725001e1fd800100be0fec06e8001003a001c012802f01be1c6c1c2831d00a20f3401a821b0b2100d62ea818501c22ac2017c0dd0e360034000801d1eea0e1405f81451eb2097c2ea832903222ac200ec00d0002001c00e803501ba1c6c1c28025063a01441e684ef01be02fc0df818f01761d0c34a915d24ee06842a48557056e00bc7998fcf008600f44758516807b22e4348919302c900d606e871b070a009427780df0b1e012a00ec0dd070a003438d8f7500d600f2003c0dd001a000418e8025000e014400e803501ba1c6c1c283cd031216441768f86806b007406e8001000e009418e805101ba1c6c1c2800d079a06242c8838504e20a0c06c8315079d007600383a301ba00341c2871b000222b405f8025063a001c0288221037612b400e85d515620ca200ec00d01ba1c6c1c2802500020c740038051079a063c2568045115a051c13882830442161405f81bb003a00d48cd898b14ee0e0420d837f09aa183c17d85bb0a5a0172037c4451b99017602e806f02c20594511406f9412282c6bf89fa80bb1c2412040358e360e141e6818f095a088401a40458b1e0032003c00101ba003418e8025000e06741554043944e28a40ab8a22800f03741c28f750e3600f2000c3fb001a000402180dd015a057c2c682a5070a0094022805d00720a1c098804d032e08d487c800680bb00040068043008a03741c2808d015a0a947ba81ab016e04940518dad0b1a064c0f68529000f001c2b78828808b03741c28001001a010c056815f0b1a162c3d78fe50a5a14fc01c81d5117223c40cb81151ede244a021c3fb0002037438d800d0086011402e81010b2101760128135043602ac7c3404587f6010c1d1804300ba00e400080dd001a1c6c1c2802500de194c32a865d22ba0114075805d000203741c2800d008600e403786530e36195432e915d008a22e4296863708863fcc01d88b9008d011601c802500e22864022804d09aa163c0ff407185da18da037c71b153e1d0c0ad81970c12069a02ec05d0746010a02ec0dd001a1c6c110804300020e14012806f00e213bc2a48079002e017203cc0dd070a0004006871b044201bc012804300e213bc2a488b906e60b447e78003020e0602038c619003a18da037c0dd0086000438d802500de009c00b8e130c32052a037c02501ba00341c28043029a000438d822115be1bec310842b0abd010e00080dd001a00947ba80a3024a0fec1b9804300de0a946ba8071073d01be06e800d1eea0e1403c404381ba00340218f591ee9011e13c8f5080870fec04d8d75004a0dcc038800d000203747ba8135070a028c09283fb0086026c0e182a5004a1c6c21b81ab008e22e407681a306660c4434a819303ca01bc7a8409b81ba0e1400680011eea01e60c48f7680871c6c30c809d0c763c6c08082111f9609140e540018002037438d8025070a00340af81e70b16059c85b80ad049e05547ba8115051a15b43a1869507261b841d9400181ba0094000807901ba0034000806b1eea04d4021406fa0161302035cf75026a1c6c012806b02b61d148e582671bd101ae1c280250782079c13391fe80c7093c20d80c3055500f60c483cc8003037438d8385001a0f340c480dd0002010c012800d01ba0fec7ba803d09de00041c2871b0442012e2a481a0807b000406e803d00870e5c2c8403f88360ee201ec0dd070a1c6c00682211eea000400e83fb004a0dcc1e684ad031e00d67ba828304e20fec0128fcf01aa106c45388c0803b18d4023400181ba0fec7ba871b070a009400084cd043618d47c3400181ba00341c2802507f60dcc7ba80bf0e3608840dd801d0cf200d401f8045009a3f3c256858f0292079400089bf138614ac4e04035804a007406e800d070a3dd41fd814d0e3602fc1e6805d0b1e00d43a18f130be613cc017403581ba003401283850e360f2420b8f7507f6007402e814d079a49dc35e84f5005f063c2ab8006803b009406e800d070a3dd41fd814d0e3608840bb82710506036405b80c506a6149c03782ed000d00361fa801d001a006e01281f0801b0fec06e802f003a006c031806b004a45cc01780dd064e018c0e0802501ba0dcc00e801b054e00bc0d780bd0466003401e8043006a005c07c809a806b018c0068043005e03741c2801d011a012c6d480bd0a45003606e802f003a006c031806b070a02346ba8035117202f4434883b11062044119802506e6045438d80ef027a18440b18003018e00140508e39001a02e42218f6d0c5626b2063c31907ba03d205ec02f003a03741c2801b1aea1c6c0d78f6900c6070401a802506e601ac15384670f3e3c3432a815b04ca03bc72a80ed002e010c068800501d2391c063833d01720b241a84035804a03741b9801b1aea018c00e82a5005e0e140468331006a01c603e813b02e501ae38d83850c320ad407782bf050618ea031c3fb00d6018c2cc406b8426006c012806b1d56013402280df0072095c03180dd003a00bc1c284670f3e3c340dd86550cba056c07680d11c8e0722035c06301ba006c00e802f070a1ebc109803903aa166406080b7045e04ec786815b02f22282031c01d005e084c1fd803480370fec00e801b00bf0094085401b80be00bc00e801b006a166202fc02f0036009403580df01ba119c0dd8385003a02342ed81c31fc6))) (q (q (ReplayFast.packedGroup 6 0x4554393829310dd01b62c883ff007601b41b580bf181e21bc41b80e3202a411c12b844305de025c07fcad910a1038e01d8c0f10ea21140a38ba5051a050c5e440bf80da0dac01d831d07121b7c36c85050d2a04f428b815d083202fc02b924f229a0e3c2f580ff009e0bbc1f380e3040903fe12b82af089a110424d80ff17762ec42958ba480db05f401d872710de20dc036813d02460a6413482e705d6051c1b1904708860c841b34123807601b409e83f702fa048c1788063088649c45e88bcf02622f22091c03b00da2b640a9406d8e3601b41c6829904d20f340c782ea80db1c6c0a680690162013c1bc806707ee05ac0188205089a048c0c9831f05de0d6c0fb874280cf01b40f783d5017e034a027c067009d05ae1c78159024e02fc1e1414d807605320b4c70522b5036606c91e2828f00ec607814710d9059e07591b081bf037c46f4165981e21bc864809c82c30a840a281c308c6056e1f480d308e2024c17a40cd819a033c361415780ce0f9a0aac03b07ee09340a9ce63181d053e2c7884d004a093401d8fcb029e03e20a8c53905e20aec17c847a829f2134126803b10d23fc47a8883b029e1b8c29c82f10c560aec2218062829f0934159803b10d200bc3ab86e50e122e7c5d28ba713d624545a68b9d0a2243d40e6819f04063e4c0f582171bfe3d4a0a6c257228242345e7414b8162052612b803b1fe1025e0c98f86809f025c0998455009d051e40a8d6902fa2f445dd8ba517921cf42e1846b0806460c2b541458832103209ec0ef016104e633d8b94823b04741a74135882242aa015c02b071a0a64903406d8a7201b2098d03d10ea1d5c422886f106e1c143098d1f16061a74240864880db17a42ee406580ca01b2095c85119ba0184130815081df095c7f840b1800603bc5c1800301de02c401283950002042e0758bc6816302c407780030216049601d8ba123261cac5e1411f960a2bdc1398abc822b163c5c9410b800603bc8c640b18216009405880ef000604542418394822b000c077810b004a043652683dd133d042e058858b000603bc18640b1800603bc0858001178e1ca40128b93072a3dd401d81150161042e00180ef231a00ec0038b928213004c20040ef821203740778001007622645c5410981ba00ec0778109157e2dfc384872710de3fc40b78261150e2d22084c0ef11be162c07780dd00762df4083c449003903e68c98ac281eb03d47a840f7a0662b1a07ac72d076d03be06e80ed8076037a075c03b113103a6581848120c503861308ff081bf111c0a987270dc2047a06cc4490eb103568808f5110de1cb4397834120762d8a065c58b019503460128166818f009485b40bd8e5a042205dc719066902e6384814e80e30e2c6b187ae80073f940014007888a0072001c00701ba006c00191fd11be4a24265870700e20a6c0bd869701374464566407180461c6c18e83450b2e119c03840038136001c2c5817d000602ae1fc82e4813718f4221800700060fe41268f510e0e00745ca408b88a2116480683e70412106c2664071915a0fbc1cd82f6800f037400d8003000e026c05c80ab09961c1c827886f005e05bc038808b16b2093414840ab81ba026c00d91fd251202e405583450b2d02e604d801b000646c4382809c8157001c06e80030b1205f40558185005d02ae003858902fa000c04e409b800e0374001809b0156162c0be82e5007f1c6c1c5841124fe42ac1e5803f047902ae001858b014705f404e40a1949e0f64565409d9ea222643958bd08137163c003408d91ce0f64464408b88220e2c38d84cd087e4724927403f871600fa044c71b0716104454f81fd092205641a4823880f31c6c1c5927f0822453c54f82370a0217cc01fc539225e13345f2803f0c3611640314071861e17947988a0f20ae442a031cf8705f2165a003c01b0006001c0be803480b34684567404b8546080200ec01d10de1c9c37090b4803b202c00e40078026001a020c695221500f60f98ad0800f006c0038077000600f4395896d016900f67a880b10e0e066a01acf510e4e1cac4378acd101627d44d8810c800f001c06e8003006a00f40eb8590807b39b47a88707041e2f2201ac1850b1a05f4017ce6d1ea1001e001802f000e226401a86e10e0e2aa450b8bf706ea308a01ac727007a3d44437803505d1001e001801b005e018c7cb80590582001c8b5863d00820bac0e8804a80b303740af802f00c618f4025c01b0006110c0fa807122d60104025832b032d00be06e8003005e1c840af805915b23d4438291b480eb2b647a8402f805e0b0401ec72710de3d4401e844517f5001e003912280c701d431e405f8dea1bf41e4805f02b2018a03ac0dd0006110c0178f7107162dec7a8886711321b94406854f173501c68f191230e520a52035c3d914e900be160872710de202c01786eb1ea1017e37d808a80bb116422882cc80970bbc8b580410c7901162b9863880870f54248403d90a222643958be8806b202c400885111321bac2a78aa1140e02245ec402f8a9e22645cd401d80ea214200dcfe507ea000406e801d003618e200ec00d0e0a000c000816a8037187430d80251eea028c09281ab00c60f8a006c001004a295400083dd134d001e3948f5080030ff41fa80010036009406e800d000e162c85b838502be1c6c0f38f750a7e) (ReplayFast.packedGroup 6 0x10f411386db01e232aa019c5110e5246f2013c71b0269005e0338017012649ba00bc04f07ce1c6c29c8067034201a2006c033001a015402b80610c4a005c013828700fa020401d919b0009018645e83dd112d015e02a800d004a4a2202ac00d002e009c019862500aa0a1c0468483027e02c202ac00d007601542c789130c4a04fc156890a80ab0034012803b00f6015403089190e1200d202ac00d004a00ec03d8913055a242c06780db123201541978903023101560af80830182031406180b700fe3a3c73791b300ae3e04150805481b71c24393886f1f16036622188ea819f020c03f8e0112320fe405ec24d232501ee006900d00f621bc01d87270e12162c48c407b8066003401d80ff24fe04aa008c2a11eed0036008807b01d6003205cc71b08220b1204cc52119e501ee008803b00f602e42c480988173004405c835f00f600ec05e8077023a260c561811b016a12ea05ec03304fe47f401d86251fe2038444c8257158646c4058870901ea14e4936871b08ce021c1398247233a0d8479786ab047e3dda05cc011017a01ec2c48011006609fc01d80e115862d0c437816f07f22ae203dc01100f602e407b803304fe0d7c01d80e11132260c8d8821501b20edc07a872d0e0e409c87a80ce81b31794798849b01361a3c89c82f30d2a442c55c40cf899616ec829829a8173004405c80bd80ee00ec08340b9802202e41db872d00f614dc019827f23fa00ec44c91b101c2219c4ec8f5101da20e426586e311be18ac42682bb026e110c55c809b002a0bcc094868f091200c424d8473061102e6019801104fe01ec01d88991fe246c413083f91e622ae404d849b05e61a3a04cc10700ed01ee2cb801180660264008807b000200ec44c8ff104b62a6203dc02507fa02b47be8001007603bc1fa8f75014a483c6ba81b701e501ae0358a1e80c300cc01d806101720cbc45c811900f502e639081d7213a0a844268221028a06ea04cc0110066162c01d810700f72b040708a8880c322647f888071132041c57540118022018404b803b0e4e21bc019807b0132096c7f84099a0762a2203dc001004a3d4444c872f07ea2902030c0110292120a008c01100c2479401d80d880c30044019803b00f605f4393886f106e202c03080b91595018604c844900c101ee05e85fd0022052c019803b019e0664426812b10de1c9c384807b22c22e32067c03b181e21bc067903b1581033e019803b181e21bc405883700c211240b4803b00662a241309179172d01860308632817b00442c840b99582112468f4099972a3e7c5444061813218aa008c011006600ec0678ff08023163c01d806102fa0acc7f8802f007600cc008814b02e20e9c05c813303de039c06d8261159602f456140db95262a2c05ec46b186a464a030c0330022052c01d871f0542088405980bd01c200ec03080f8817b2a2c546872d2325018656c884d00c102ce29c81510166452c15d82f8816714e40a880b3071606ca008c0330076037c0a5858f025e05c4019803b074e0acc0088ff1017305f43938875108a21bc41b80bd15962b0c1ef861308d602e43e6864d0672386c85040bd84c22a4c3098d1f05a602f2008c12f040a1c7c15080db03160884310801081bf479438480cf22f20802067c62504b902f6130839915262a2c54780bd151902663778261073a154c5444097800205a2019c3fb006501b62b5828d230500ce0098032806f071406740338066165401991fd006e0a8406d806d08960bac264845a80db00ec01991fd006e037c036928902ce119c0e1846306460fa42388a0119561dc4111403780da00cc2658613006e00cc94491fd00760dac19d86df0db2237c29081d9088e457c8d840378066132c0be829b220621bc43a8837108a1d5c1448037013501b62cb8033802601b48f2803b0066163c06c403380da479401d80d907fe00ec03691e50e121c9c4378837011a00cc04c82a5012e006409380150886411c100409780660264152806d0076479438480970e4e21bc41b808d0402411c221802f0a7205448a58062813300ec03691e50e12025c04680330e3e08840aa802f026a0542036c03300da0dac01d82a101de0b9a036c0330e3e0a8411082b302e200ec312806d02be163416d91b31bc606d48548475013201fc040801700fa020c05b852905c2162c09e84d112160d2c0d28d451a9e3a746934099855e050a036c06d006600ec312814b0b1e04fc0b0816480db0ffc2c8814b0066053c0aa4033802600cc036817d0b1e478c91a8200806701b4019836b0676052a019c17d00da00ec01991e50e4e21bc405858f026100ce0368625028e00cc2c7813e806705f401d814d0066303c4378875101621143ab809904aa189c2248b9b172a03a45cc409982fa02646b990d5174d026609c8b98806701b40a3871b08ce00cc04c815b07d2177c3a1860f09f60654269832105dd00ce036814702fa095c0ab815d088600ca0aec32309ad055e233871b04d5054e28e809306d20bd2027c275009d05362c7806c828f01b42c780b104ae05f41a5803280db004c03641439bc6055c175411789a2242a04cc29d0131033e210923b019e045a09ece8308c210cc7c0406d80da0fdc0be803b01ca3d42098d0d523c501b603682010e564794091c03b2325038e018837902d502fe1108030812f)) (q (ReplayFast.packedGroup 6 0x345d08033176d00462de8bac801f002c00782770006003c2ca800b04ee114c31e400f801a0c32005c00f00421634010800f001a004419f91e50e12009c00591550056008c2c781a9064a478c05085bb08d601ba015c011001a0cfc0058003001e009c075912303520c74028803e8017003c013800d00220cfc010851b001608a4011860f005a1c6c233831d115a02640694027802201648f287090042003c880886f1016009c8aa90ef0b1e478a013c01100b24794384910110ea2114010800f001608a4036802d0402018406480a080170034008833f0042003c015800b0332009a015c06d0023003c008802b0082013401b402b804200ec007800d009600345d080210022003c384803b00561c6c233831d115a02141d5802d005d00ae006803b178e303c3948e62802300ac008803b008605f405540378076028a008c02b004200ec0078011016209f4136858f006e1c6c01e803b008e018c0328f510e12001c56a40658e5a001c56b4063803a46445c0872d1ea2043c8994047971e1cb4023403d820a021c1dc4037981e21bc44c8851173600f405a4011805600ec04f817d00220272015c0210076003c006802b0096003c0108229001a2e84384803b006e00b40d88bac80972e0c0038114805700344f88ba10e1200ec007872710de202c0158b9310a2435c0b788990e5a047a015c0210b1e003a010c03b001e059c38d846700421624786834700ee105c025800711bd0086007800d061a059c8fe8041053600ec01588df0a1a008437080db02f9008601d872702f621c434a8021048e0eda015c00f001a0c340b391fd013e00ac2ca40578e5200ec7a84055802a2b32013c40107161044013823d00e1002e38d84010a9610441398027153e0d34053800b04160f22025c5db07d2042468c84390456077403284d280831c6c23382848023004420040358a1a05b2015c71b005600d4229815709ae025402b403f804e100201ac45302ae0e1a016c1570445005639388750eae0b5a008c71b0059003e00a9165002a00ec008800d01ee2edc5de8035083a003c197824d1ea21c1c5dc400f801a00545db803501ee003c03c8590801f00540068bb701ee003c01ac00d002a2edc07b803b006a010403a8899184500d62c8803b181e21bc0068015176e01343c780f724a604b401882f90596056407e80fe802b0044031801500b207ec050803b0e0e012a00ac063007e0c740fd801505b2044421e80d30dbe147c01a872b049a0cbc04d4035807600d42c58f510e0e2e540038b84806b073c265401580c600fc02a81fb007605f400a80350171005602a80630b2e003e2c8878f0e36494c007812d0116038c00a8002807f01540318011053600fc020829b02be00ec05d802f0e0e2f2a01fc01105360154031803b174e1c24039803587f200fc01a407380222e9c01d80bc80ab018c008800d061a2f1403d8055065e2f04383807280f700340088bc500c600ec27483c517821c9c43a884500e610440138a9f051a1a54029864b0c2e300a039c03b05c9018e031806d81d6448a031c06d007600dc0318073179a01d6383809c80c7018c7f240738e0a01ca031c27d00c501b601d807500f60134160872710ea21b44228d69102a448c8f280a10e7a11ac2e1840300da06b203dc00d067e01d62c8807f006e013401d82c10e4e21dc418878f0046494c0968031011601d403d912f059501ee46f850b00f501d601b804d00760b0403a408b8a96165a01bc03b001a00da03fc011146a01ce01d809c80c70a8416d83e70aea0962026c71f20ca01cc38f90651fca074c026911e801f494c007812d0f1e0a2c0318031011606e2039c2a103a501ae0668072801f14e4229859720c23e1c06580630266003a008c0110566459428880110d0e0acc03583570da6216c43887270dc240d2008c01122ca004407b807f007600345db804117721c1c44c8bbf065e49045a8407f80762e7c3848f5111324404374872f177e21d45a88845109a009c5dc828d08d6071a020cfe5054209f40f44011802247f402091e5143e2a74891832f00fe00ec0b885111f2639fc8058f5121ea0d541ac8a2b118e230c27686e503d620cc2c5879323c6043c10c4041807614443848deb0e4e16ec2e1886f10ea448c3ab816f0d9e010451d4015825e441400a83e705d9027e30c82070315003e255800e80871c7c04f401180861c6c01d85110022035437086e70e0e036c265817d0e62402c73f832f0fba1a542dd8b550e96100c63783e481b749145a340d5807614446f587270b7621d43ab86cf0d2a442c17240118086003418680db065e057c2c580d5054200448d9837d08062a445e18d1b16a50356006830d065e00ec5e0870703ae035206dc00d0076036c426824d23262e8206dc511178205f47a88c3719b230d42358ba0808700ec288800d006e010c38f8619168e3f9415092330d2a09b413e82cf0d9e00c442d847310e2303a021c03b014600ec44c91b1179a1c1c6f58f510b76411456c403791322f1a016c38b0822010a00cc019005a058c2a18037084d029e1558267014d033e227845707cd024615383bf246d02063ad880880ff1cbc51d407b8c0a18048d5884280d30e3c28140678ba612a418d406188ce118c1f481c301a60244500405783be005202ac2a10206044482986ab063a) (q (ReplayFast.packedGroup 5 0xa3a009c00323ca003c00a91e30a5e448c3948011001a00ac001833f0c32002c31b84431fca0a042f8870f0e3e081c06780230772056489283cb0b8a41ec20180808023094c8aa400f801200ac2c6803b001e000c004802b002a478c05091e50e2211ac00580110e36119c456831d06ca034c100822d052e185c10e869522aa192417f90ee8023003c004800323ca00548f180a10e2211ac005912307ee00440099155088a37346fa816c80271c448f18ab10b76312400988188023000c89180a10e2200448aa90ef101e004e42287cb04010046004802b044a002c001851b076208b489180a10e22063430483c704021f2c423881b1bb6449418d806700d60b8a007c003005600548f180a123ca11ac006833f0016016433a800f0be2110c00991230e36004401a9154802719d400940158012163c01540138d3a14bc23587111b8237340b6880f1012171c28987f7108a35a440a849700a63f748788568801f17c400a863d0c6e47fc140805e8013002c1ff8009001617c400740098016004c2c8800f0016002430c90cf0c6e186422884be802b18dc30d80268013002c009800b0006003c01580090b21004622780cf08ae0082004c011002a04b42a5803107ce0be406b815903ce011438d83f7005e0024016402f832e138401c91dd078d00b611a8fe903f242bc792402b800647f200bc6fb0c36005a013c6370c7a1bd414080be804717c4018828105b900860188159044247fc1e540178e420f9c2d98030801317c409680150062058c00481c50555005614084590c79004637d90cf06f1003e001800d067d000e00580130005002639080688007002c001801f001a0492001c00b002200240be803b00060a8c5d240038016004413b8009001e005c0018113004e05f401d801517322f4c01084430eb1008638d800904ee18ec37e8020802b09dc00181130076002400a802305c90056393886f10162e6c5e68dc1088600545e8402782fa015a011c46704e60222010c15308ce0ffc1ea80d307d20fdc26783970bbe45743a140178b22002c0088277001e044c0014011802e00440068ba117262e0c222803b0eb10046007858f0b22003400b8523178a2e845db808f00662f1c008884d0966048a008cba101f62f042358d5d23823e8c74880111abd005e010800d001e002c00b8023004e05840854027801a2e845e280fb17821c444f88b930a5e1d6479a844302420152011c00f0b1e005a010c3ff0015005e00583ff001a2f142c8800d176e2e84007851100422f1c38d801705420884059803b0045005e0068021178e2edc288800b001e013c5d080fb002e008e2958bac8043) (ReplayFast.packedGroup 4 0x6e8003000a001c0048f7d000202ba004c00b000f0014004858b000604ec4898007003a036448540098006023400689270052105400280090b1e000c09d808300fa05f448c89130e4e21bc43a880b0fee43bc4858ff709aa14142218d61125900260018009011a000c0068927003e01342c88003001a249c09d928f001e49fc07283bc801f000c06280b70a4a030c36186d68013000c0468009000604ec06280b7010601f4294891912261d642218445022d00260018029001a002438f82a1124e186456f40098006403406280c3018200dc38d805a800b000c002802511420f744644005a512000e002800f000602a40078003070a00148bd80091efa02b415281ab07ea00041d28039012100160078003000a0044063801a8023000c0078005002a0044012804900250056001800f000a00441fa80010e4218f400c82dd00ba0502009c271002e078a008c385004a0e941388283002e076a002c00f00060094006800907fa03440638f7d015a092c1fa8f7507f62a4400080a5241e06dc15b800480130024001400f8006002e00083f516f600ec04b8f5080130094006810c8007002c1ff802b00121634001800900564794007800b002a478c297801308ce118c08081c3224a034c396822d00220fa4049860f09a6135c2dd849b0886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h94 h96 h100 h108 h116 h117 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5802,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z909,Z5216,Z909,Z909⟩,⟨(R u36 Z1819 36),Z6886,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u60 Z2681 60)⟩,⟨⟨(R u65 Z415 65),(R (R Z4372 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1073 u117 117),Z5402,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),Z7215,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z558 28),Z4781,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u57 Z1242 57),(R (R Z5600 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2230,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z5063,Z785,Z785⟩,⟨(R Z1603 u96 96),Z5838,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2548 121)⟩,⟨⟨Z298,(R (R Z4000 u32 32) u96 96),Z298,Z298⟩,⟨Z952,Z5276,Z952,Z952⟩,⟨Z1894,(R Z6915 u116 116),Z1894,Z1894⟩,Z2837⟩,⟨⟨Z459,(R (R Z4442 u32 32) u96 96),Z459,Z459⟩,⟨(R u94 Z1116 94),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2076,Z7301,Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨Z615,(R (R Z4833 u32 32) u96 96),Z615,Z615⟩,⟨Z1322,(R (R Z5619 u32 32) u96 96),Z1322,Z1322⟩,Z2313,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z5114,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6732,Z1706,Z1706⟩,Z2619⟩,⟨⟨(R u71 Z324 71),Z4136,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z977,(R (R Z5342 u32 32) u96 96),Z977,Z977⟩,⟨(R (R Z1945 u46 46) u54 54),Z6976,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2876⟩,⟨⟨Z490,Z4568,Z490,Z490⟩,⟨(R u71 Z1163 71),(R Z5499 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z7586 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3257⟩,⟨⟨Z650,Z4913,Z650,Z650⟩,⟨Z1385,(R (R Z5638 u32 32) u96 96),Z1385,Z1385⟩,Z2406,Z3548⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z882,Z5160,Z882,Z882⟩,⟨(R Z1762 u100 100),(R Z6791 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u7 Z343 7),Z4242,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1002,Z5374,Z1002,Z1002⟩,⟨(R u7 Z1987 7),Z7061,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z531,Z4700,Z531,Z531⟩,⟨(R Z1208 u32 32),Z5542,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2189,Z3355⟩,⟨⟨(R Z700 u110 110),Z4965,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1447,(R Z5743 u117 117),Z1447,Z1447⟩,Z2437,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z5021,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u32 32),(R Z5807 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u108 Z2487 108)⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z914,(R (R Z5237 u32 32) u96 96),Z914,Z914⟩,⟨(R u36 Z1825 36),Z6890,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u60 (R u36 Z2686 36) 60)⟩,⟨⟨(R u65 Z424 65),Z4412,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨(R u36 Z2036 36),Z7265,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨(R u108 Z576 108),Z4794,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u121 Z1271 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2269 108),Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z797,(R Z5069 u117 117),Z797,Z797⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576⟩,⟨⟨(R u7 Z306 7),Z4056,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z964,(R Z5288 u117 117),Z964,Z964⟩,⟨Z1899,Z6924,Z1899,Z1899⟩,Z2851⟩,⟨⟨Z473,(R (R Z4450 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1132 7),Z5464,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),Z7437,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z626,Z4856,Z626,Z626⟩,⟨(R u28 Z1344 28),(R (R Z5624 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2320 u46 46),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R (R Z5119 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1726 36),Z6741,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2634⟩,⟨⟨(R u71 Z328 71),(R (R Z4140 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z981 28),(R (R Z5346 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R Z6990 u116 116),Z1951,Z1951⟩,Z2885⟩,⟨⟨Z499,Z4619,Z499,Z499⟩,⟨(R u71 Z1171 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,(R Z7616 u116 116),Z2131,Z2131⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R Z1389 u92 92),(R (R (R Z5643 u32 32) u96 96) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2423,Z3569⟩⟩,⟨⟨⟨Z184,Z3840,Z184,Z184⟩,⟨Z891,Z5178,Z891,Z891⟩,⟨(R u36 Z1771 36),Z6807,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z363 71),Z4272,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1019 u116 116),(R Z5378 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1995 7),Z7067,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z541,Z4745,Z541,Z541⟩,⟨Z1220,Z5553,Z1220,Z1220⟩,(R Z2213 u44 44),Z3375⟩,⟨⟨(R u7 Z713 7),(R (R Z4981 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1472 u30 30),(R Z5749 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2441,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z762,Z5033,Z762,Z762⟩,⟨Z1592,Z5818,Z1592,Z1592⟩,Z2507⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨Z940,(R (R Z5241 u32 32) u96 96),Z940,Z940⟩,⟨(R u36 Z1834 36),Z6895,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2743 u54 54)⟩,⟨⟨(R u65 Z431 65),(R (R Z4431 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5430,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z2047 36),(R Z7276 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u108 Z585 108),Z4812,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u121 Z1279 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z806,(R (R Z5089 u32 32) u96 96),Z806,Z806⟩,⟨(R u65 Z1692 65),Z6031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 Z315 7),(R (R Z4072 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z969,(R Z5299 u117 117),Z969,Z969⟩,⟨(R Z1921 u117 117),Z6933,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2859⟩,⟨⟨Z480,(R (R (R Z4456 u32 32) u96 96) u117 117),Z480,Z480⟩,⟨(R u7 Z1141 7),Z5475,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7472 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z635,(R Z4864 u117 117),Z635,Z635⟩,⟨Z1352,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1352,Z1352⟩,(R (R Z2342 u110 110) u125 125),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R (R Z5123 u32 32) u96 96) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6756,Z1746,Z1746⟩,Z2639⟩,⟨⟨(R u71 Z332 71),Z4177,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z985 28),(R (R Z5351 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1973 u118 118),Z7045,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z517,Z4640,Z517,Z517⟩,⟨Z1177,(R (R Z5514 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7710 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4939 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1393,(R (R (R Z5649 u32 32) u96 96) u117 117),Z1393,Z1393⟩,Z2428,Z3585⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3860,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z899,Z5186,Z899,Z899⟩,⟨Z1791,Z6856,Z1791,Z1791⟩,(R u36 Z2669 36)⟩,⟨⟨(R u71 Z367 71),Z4296,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1023,Z5384,Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z7075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z546,Z4751,Z546,Z546⟩,⟨(R Z1229 u96 96),(R Z5562 u117 117),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u108 Z2219 108),Z3386⟩,⟨⟨(R u7 Z720 7),(R (R Z4985 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5765,Z1487,Z1487⟩,Z2448,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),(R Z5051 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1598,Z5829,Z1598,Z1598⟩,(R u121 Z2535 121)⟩,⟨⟨Z293,Z3986,Z293,Z293⟩,⟨Z945,(R (R Z5246 u32 32) u96 96),Z945,Z945⟩,⟨(R (R u36 Z1844 36) u44 44),Z6900,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z2827⟩,⟨⟨Z452,(R (R Z4436 u32 32) u96 96),Z452,Z452⟩,⟨Z1103,(R (R Z5435 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2064,Z7295,Z2064,Z2064⟩,(R u121 Z3056 121)⟩,⟨⟨Z599,(R (R Z4829 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1290 28),(R (R Z5614 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z5097,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z319 71),(R Z4108 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z973,(R (R Z5327 u32 32) u96 96),Z973,Z973⟩,⟨Z1925,Z6940,Z1925,Z1925⟩,(R Z2872 u117 117)⟩,⟨⟨Z486,(R (R Z4468 u32 32) u96 96),Z486,Z486⟩,⟨(R u7 Z1148 7),Z5488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z7490,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z644,Z4906,Z644,Z644⟩,⟨Z1378,(R (R Z5633 u32 32) u96 96),Z1378,Z1378⟩,(R Z2347 u125 125),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,Z5143,Z869,Z869⟩,⟨Z1758,Z6764,Z1758,Z1758⟩,Z2656⟩,⟨⟨(R u7 Z339 7),(R (R Z4202 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z989,Z5367,Z989,Z989⟩,⟨Z1977,Z7055,Z1977,Z1977⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z522,(R Z4680 u117 117),Z522,Z522⟩,⟨Z1198,(R (R Z5518 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u108 Z2166 108),Z7818,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3337⟩,⟨⟨(R u94 Z684 94),(R Z4948 u117 117),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u60 (R u28 Z1409 28) 60),Z5716,(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,Z2432,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z904,(R Z5204 u117 117),Z904,Z904⟩,⟨(R Z1814 u100 100),(R Z6867 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u60 Z2675 60)⟩,⟨⟨Z386,(R (R Z4319 u32 32) u96 96),Z386,Z386⟩,⟨Z1046,(R Z5393 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z7081,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z551,(R (R Z4771 u32 32) u96 96),Z551,Z551⟩,⟨(R Z1233 u96 96),(R Z5581 u117 117),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u108 Z2223 108),Z3424⟩,⟨⟨(R u71 Z733 71),(R (R Z4990 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5783 u117 117),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2452,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5803 u117 117),Z1553,Z1553⟩,(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,Z5227,Z910,Z910⟩,⟨(R u36 Z1821 36),Z6887,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u60 (R u36 Z2683 36) 60)⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1074 u117 117),(R Z5404 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2024,Z7241,Z2024,Z2024⟩,Z3018⟩,⟨⟨(R u28 Z560 28),(R (R Z4786 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u57 Z1248 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2232,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z5064,Z788,Z788⟩,⟨(R Z1604 u96 96),Z5846,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2556 u117 117)⟩,⟨⟨(R u7 Z302 7),Z4028,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z954,Z5279,Z954,Z954⟩,⟨Z1895,Z6919,Z1895,Z1895⟩,Z2839⟩,⟨⟨Z467,(R (R Z4444 u32 32) u96 96),Z467,Z467⟩,⟨(R u94 Z1119 94),(R (R Z5440 u32 32) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2077 u100 100),(R Z7305 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3069 u124 124)⟩,⟨⟨Z620,(R (R (R Z4834 u32 32) u96 96) u117 117),Z620,Z620⟩,⟨(R u94 Z1331 94),(R (R Z5620 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2316 u46 46),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R (R Z5116 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6733,Z1712,Z1712⟩,Z2620⟩,⟨⟨(R u71 Z325 71),(R (R Z4137 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z978 28),(R (R Z5343 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6980 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2877 u117 117)⟩,⟨⟨Z491,Z4572,Z491,Z491⟩,⟨(R u71 Z1165 71),Z5502,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z7603 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z651,Z4914,Z651,Z651⟩,⟨Z1386,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1386,Z1386⟩,Z2407,Z3550⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3835,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z884,(R Z5161 u117 117),Z884,Z884⟩,⟨(R Z1764 u100 100),Z6793,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u7 Z344 7),Z4244,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1008,Z5375,Z1008,Z1008⟩,⟨(R u7 Z1990 7),Z7062,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z535,(R Z4710 u117 117),Z535,Z535⟩,⟨Z1209,Z5543,Z1209,Z1209⟩,Z2207,Z3357⟩,⟨⟨Z705,(R (R Z4966 u32 32) u96 96),Z705,Z705⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,Z2438,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z5025 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,Z5810,Z1579,Z1579⟩,Z2489⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z915,(R (R Z5238 u32 32) u96 96),Z915,Z915⟩,⟨(R u36 Z1828 36),Z6892,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2735⟩,⟨⟨(R u65 Z427 65),(R (R Z4428 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,(R Z5414 u117 117),Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z7266,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u60 (R u57 Z3022 57) 60)⟩,⟨⟨Z577,(R Z4795 u117 117),Z577,Z577⟩,⟨(R u121 Z1274 121),(R (R Z5607 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2272 108),Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,(R (R Z5075 u32 32) u96 96),Z799,Z799⟩,⟨(R u1 Z1666 1),(R Z5859 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u7 Z308 7),Z4060,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z966,Z5289,Z966,Z966⟩,⟨Z1902,Z6925,Z1902,Z1902⟩,Z2856⟩,⟨⟨Z476,(R (R Z4451 u32 32) u96 96),Z476,Z476⟩,⟨(R u7 Z1135 7),Z5467,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),Z7439,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z629,Z4860,Z629,Z629⟩,⟨(R u28 Z1346 28),(R (R Z5625 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2332,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R (R Z5120 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z6743,Z1729,Z1729⟩,Z2635⟩,⟨⟨(R u71 Z329 71),Z4160,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z982,(R (R Z5347 u32 32) u96 96),Z982,Z982⟩,⟨Z1957,(R Z7029 u116 116),Z1957,Z1957⟩,Z2888⟩,⟨⟨Z503,Z4628,Z503,Z503⟩,⟨(R u71 Z1172 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z7622,Z2136,Z2136⟩,(R Z3263 u125 125)⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨(R Z1390 u92 92),(R (R Z5644 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2425,Z3570⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,⟨Z892,Z5180,Z892,Z892⟩,⟨(R u36 Z1773 36),(R Z6816 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2665⟩,⟨⟨(R u71 Z364 71),Z4276,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5381,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z7069,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z543,Z4746,Z543,Z543⟩,⟨Z1221,Z5556,Z1221,Z1221⟩,(R Z2214 u44 44),Z3382⟩,⟨⟨(R u7 Z714 7),(R (R Z4982 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1475 94),Z5754,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2443,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z769,(R Z5038 u117 117),Z769,Z769⟩,⟨Z1594,Z5820,Z1594,Z1594⟩,(R u57 Z2509 57)⟩,⟨⟨Z289,Z3976,Z289,Z289⟩,⟨Z941,(R (R Z5242 u32 32) u96 96),Z941,Z941⟩,⟨(R u36 Z1837 36),Z6896,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2744 u54 54)⟩,⟨⟨Z436,(R (R Z4432 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5432 u32 32) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u36 Z2049 36),Z7278,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u108 Z587 108),(R (R Z4813 u32 32) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u121 Z1280 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u108 Z2291 108) u124 124),Z3469⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R Z807 u96 96),Z5091,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1694 65),(R Z6095 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z970,Z5304,Z970,Z970⟩,⟨(R Z1922 u117 117),Z6934,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2860⟩,⟨⟨Z481,(R (R Z4458 u32 32) u96 96),Z481,Z481⟩,⟨(R u7 Z1143 7),Z5476,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z7477 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨Z637,Z4878,Z637,Z637⟩,⟨Z1355,(R (R Z5629 u32 32) u96 96),Z1355,Z1355⟩,(R (R Z2344 u110 110) u125 125),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5124 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z6757,Z1755,Z1755⟩,Z2651⟩,⟨⟨(R u71 Z333 71),Z4179,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z986,Z5363,Z986,Z986⟩,⟨(R (R Z1974 u110 110) u118 118),Z7046,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z518,Z4645,Z518,Z518⟩,⟨Z1182,(R (R Z5515 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z7798,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3322⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4944,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u60 (R u28 Z1398 28) 60),(R (R Z5651 u32 32) u96 96),(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,Z2429,Z3589⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3861,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z901,Z5193,Z901,Z901⟩,⟨Z1805,Z6858,Z1805,Z1805⟩,(R u60 Z2671 60)⟩,⟨⟨(R u71 Z368 71),(R Z4300 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1032,Z5389,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z7076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨Z547,Z4754,Z547,Z547⟩,⟨(R Z1230 u96 96),(R Z5573 u117 117),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u108 Z2220 108),Z3388⟩,⟨⟨(R u7 Z722 7),(R (R Z4986 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5774,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2449,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z782 u32 32),(R Z5053 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1600 u96 96),Z5831,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2541 121)⟩,⟨⟨Z294,(R (R Z3997 u32 32) u96 96),Z294,Z294⟩,⟨Z947,Z5263,Z947,Z947⟩,⟨Z1871,Z6909,Z1871,Z1871⟩,Z2828⟩,⟨⟨Z453,(R (R Z4438 u32 32) u96 96),Z453,Z453⟩,⟨(R u94 Z1107 94),(R (R Z5436 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2070,Z7298,Z2070,Z2070⟩,(R u121 Z3057 121)⟩,⟨⟨Z602,(R (R Z4830 u32 32) u96 96),Z602,Z602⟩,⟨(R u28 Z1291 28),(R (R Z5616 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2295,Z3473⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R Z5102 u32 32) u96 96),Z811,Z811⟩,⟨(R u65 Z1701 65),Z6715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u71 Z320 71),Z4112,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z974,Z5332,Z974,Z974⟩,⟨Z1928,(R Z6944 u116 116),Z1928,Z1928⟩,(R Z2873 u117 117)⟩,⟨⟨Z487,Z4536,Z487,Z487⟩,⟨(R u7 Z1149 7),Z5493,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z7499 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z646,Z4907,Z646,Z646⟩,⟨Z1379,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1379,Z1379⟩,Z2401,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,Z5152,Z877,Z877⟩,⟨(R Z1759 u100 100),Z6785,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2657⟩,⟨⟨(R u7 Z340 7),(R (R Z4204 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z990 28),Z5368,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1981 7),Z7056,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z523,Z4684,Z523,Z523⟩,⟨(R Z1203 u32 32),(R (R Z5520 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2171,Z7822,Z2171,Z2171⟩,Z3341⟩,⟨⟨(R u94 Z686 94),Z4951,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u60 (R u28 Z1410 28) 60),(R Z5728 u117 117),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,Z2433,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z905,(R (R Z5209 u32 32) u96 96),Z905,Z905⟩,⟨(R Z1815 u100 100),(R Z6876 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u36 Z2676 36)⟩,⟨⟨Z387,(R (R Z4320 u32 32) u96 96),Z387,Z387⟩,⟨Z1049,Z5396,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z7087,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z552 28),Z4774,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1234 u96 96),(R Z5583 u117 117),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u108 Z2224 108),Z3425⟩,⟨⟨(R u71 Z736 71),Z5003,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5785 u117 117),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2453,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z5017 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,Z5804,Z1566,Z1566⟩,(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z911,(R Z5231 u117 117),Z911,Z911⟩,⟨(R u36 Z1822 36),Z6888,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u60 Z2684 60)⟩,⟨⟨(R u65 Z421 65),Z4400,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1075 u117 117),Z5407,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,Z7243,Z2030,Z2030⟩,(R u60 (R u57 Z3019 57) 60)⟩,⟨⟨(R u28 Z563 28),Z4791,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1265 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2233,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z791,Z5067,Z791,Z791⟩,⟨Z1605,(R Z5853 u117 117),Z1605,Z1605⟩,Z2560⟩,⟨⟨(R u7 Z304 7),Z4032,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,Z5282,Z958,Z958⟩,⟨Z1897,Z6920,Z1897,Z1897⟩,Z2848⟩,⟨⟨Z469,(R (R Z4446 u32 32) u96 96),Z469,Z469⟩,⟨(R Z1125 u118 118),(R (R Z5442 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2078 u100 100),(R Z7351 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u60 (R u28 Z3080 28) 60)⟩,⟨⟨Z621,(R (R Z4835 u32 32) u96 96),Z621,Z621⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z2318 u46 46),Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R (R Z5117 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1723 36),Z6736,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2623⟩,⟨⟨(R u71 Z326 71),(R (R Z4138 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z979 28),(R (R Z5344 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6985,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2878⟩,⟨⟨Z492,Z4580,Z492,Z492⟩,⟨(R u71 Z1167 71),(R Z5503 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z7610 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z652,Z4916,Z652,Z652⟩,⟨Z1387,(R (R Z5640 u32 32) u96 96),Z1387,Z1387⟩,Z2413,Z3563⟩⟩,⟨⟨⟨Z162,Z3837,Z162,Z162⟩,⟨Z885,Z5167,Z885,Z885⟩,⟨Z1765,Z6795,Z1765,Z1765⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z361 71),(R (R Z4262 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1017 u92 92),Z5376,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1992 7),Z7063,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z538,(R Z4712 u117 117),Z538,Z538⟩,⟨Z1212,Z5546,Z1212,Z1212⟩,(R Z2210 u44 44),Z3372⟩,⟨⟨(R u7 Z707 7),(R Z4975 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1469 u30 30),Z5746,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2439,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z5031,Z754,Z754⟩,⟨Z1590,(R Z5811 u117 117),Z1590,Z1590⟩,(R u108 Z2498 108)⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z917,(R (R Z5239 u32 32) u96 96),Z917,Z917⟩,⟨(R u36 Z1830 36),Z6893,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u65 Z428 65),(R (R Z4429 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,(R (R Z5418 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u36 Z2042 36),Z7267,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u108 Z579 108),(R (R Z4800 u32 32) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u121 Z1276 121),(R (R Z5608 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2275 108),Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z5083,Z802,Z802⟩,⟨(R u1 Z1672 1),(R Z5863 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u7 Z309 7),Z4068,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z967,(R Z5294 u117 117),Z967,Z967⟩,⟨Z1919,Z6926,Z1919,Z1919⟩,Z2857⟩,⟨⟨Z478,(R (R Z4452 u32 32) u96 96),Z478,Z478⟩,⟨(R u7 Z1137 7),Z5468,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z7442 u116 116),Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z631,Z4862,Z631,Z631⟩,⟨(R u28 Z1347 28),(R (R Z5626 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2334,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R (R Z5121 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z6746 u116 116),Z1743,Z1743⟩,Z2637⟩,⟨⟨(R u71 Z330 71),Z4164,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z983,(R (R (R Z5348 u32 32) u96 96) u117 117),Z983,Z983⟩,⟨Z1963,Z7038,Z1963,Z1963⟩,Z2897⟩,⟨⟨Z514,Z4630,Z514,Z514⟩,⟨(R u71 Z1174 71),(R (R Z5512 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,(R Z7641 u116 116),Z2145,Z2145⟩,Z3318⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R Z1391 u92 92),(R (R Z5646 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2426,Z3581⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3858,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z894,(R Z5183 u117 117),Z894,Z894⟩,⟨Z1779,Z6823,Z1779,Z1779⟩,Z2667⟩,⟨⟨(R u71 Z365 71),Z4284,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5382,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z7070,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z544,(R Z4747 u117 117),Z544,Z544⟩,⟨Z1224,Z5560,Z1224,Z1224⟩,(R u108 Z2216 108),Z3384⟩,⟨⟨(R u7 Z716 7),(R (R Z4983 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1476 94),Z5756,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2444,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z5042,Z771,Z771⟩,⟨Z1595,Z5823,Z1595,Z1595⟩,(R u57 Z2512 57)⟩,⟨⟨Z291,Z3980,Z291,Z291⟩,⟨Z942,(R (R (R Z5243 u32 32) u96 96) u117 117),Z942,Z942⟩,⟨(R (R u36 Z1839 36) u44 44),Z6898,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,Z2825⟩,⟨⟨Z440,(R (R Z4433 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5433 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,(R Z7285 u116 116),Z2058,Z2058⟩,(R u57 Z3034 57)⟩,⟨⟨(R u108 Z590 108),(R (R Z4827 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1282,(R (R Z5612 u32 32) u96 96),Z1282,Z1282⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3470⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u96 96),Z5092,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),(R Z6647 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596⟩,⟨⟨(R u7 Z317 7),Z4100,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z971,(R Z5309 u117 117),Z971,Z971⟩,⟨(R Z1923 u117 117),Z6938,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2868⟩,⟨⟨Z482,(R (R Z4460 u32 32) u96 96),Z482,Z482⟩,⟨(R u7 Z1145 7),Z5480,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R Z7481 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3228⟩,⟨⟨Z638,Z4880,Z638,Z638⟩,⟨Z1358,(R (R Z5631 u32 32) u96 96),Z1358,Z1358⟩,(R (R Z2345 u110 110) u125 125),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R (R Z5126 u32 32) u96 96),Z859,Z859⟩,⟨Z1756,Z6759,Z1756,Z1756⟩,Z2652⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨(R u28 Z987 28),Z5364,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7048,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2914⟩,⟨⟨Z519,Z4652,Z519,Z519⟩,⟨Z1186,(R (R Z5516 u32 32) u96 96),Z1186,Z1186⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7801 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4946,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u60 (R u28 Z1403 28) 60),(R Z5713 u117 117),(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,Z2430,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z902,(R (R Z5195 u32 32) u96 96),Z902,Z902⟩,⟨Z1808,(R Z6861 u116 116),Z1808,Z1808⟩,(R u36 Z2672 36)⟩,⟨⟨(R u71 Z369 71),Z4304,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1041,Z5390,Z1041,Z1041⟩,⟨(R u71 Z2013 71),Z7077,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z548,(R (R Z4755 u32 32) u96 96),Z548,Z548⟩,⟨Z1231,Z5576,Z1231,Z1231⟩,(R u108 Z2221 108),Z3390⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5779 u117 117),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2450,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),Z5058,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1601 u96 96),(R Z5832 u117 117),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 Z2542 121)⟩,⟨⟨Z295,(R (R Z3998 u32 32) u96 96),Z295,Z295⟩,⟨Z948,(R Z5264 u117 117),Z948,Z948⟩,⟨Z1879,Z6911,Z1879,Z1879⟩,Z2830⟩,⟨⟨Z456,(R (R Z4440 u32 32) u96 96),Z456,Z456⟩,⟨(R u94 Z1113 94),(R (R Z5437 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2071,Z7299,Z2071,Z2071⟩,(R u121 Z3058 121)⟩,⟨⟨Z605,(R (R Z4831 u32 32) u96 96),Z605,Z605⟩,⟨(R u28 Z1302 28),(R (R Z5617 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2306,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5106,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z321 71),Z4124,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),Z5334,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1931,(R Z6957 u116 116),Z1931,Z1931⟩,(R Z2874 u117 117)⟩,⟨⟨Z488,Z4544,Z488,Z488⟩,⟨(R u71 Z1158 71),Z5494,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z7510 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z647,(R (R Z4908 u32 32) u96 96),Z647,Z647⟩,⟨Z1381,(R (R Z5635 u32 32) u96 96),Z1381,Z1381⟩,Z2402,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,Z5157,Z879,Z879⟩,⟨(R Z1760 u100 100),Z6786,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658⟩,⟨⟨(R u7 Z341 7),Z4216,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z997,(R Z5369 u117 117),Z997,Z997⟩,⟨(R u7 Z1984 7),Z7059,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z525,Z4692,Z525,Z525⟩,⟨Z1205,Z5537,Z1205,Z1205⟩,⟨(R u108 Z2177 108),(R Z7825 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3351⟩,⟨⟨(R u94 Z692 94),(R (R Z4953 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z5732,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,Z2434,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z906,Z5211,Z906,Z906⟩,⟨(R Z1816 u100 100),Z6884,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u60 Z2677 60)⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1070,Z5397,Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z7121,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z554 28),Z4776,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1235,(R (R Z5598 u32 32) u96 96),Z1235,Z1235⟩,(R u108 Z2225 108),Z3427⟩,⟨⟨(R u71 Z739 71),Z5009,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5791,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2454,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z5020,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u32 32),Z5806,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u108 Z2485 108)⟩,⟨⟨Z265,Z3878,Z265,Z265⟩,⟨Z913,(R (R Z5236 u32 32) u96 96),Z913,Z913⟩,⟨(R u36 Z1824 36),Z6889,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u36 Z2685 36)⟩,⟨⟨(R u65 Z422 65),(R Z4408 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,(R Z5408 u117 117),Z1076,Z1076⟩,⟨(R u36 Z2035 36),(R Z7263 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨Z574,Z4793,Z574,Z574⟩,⟨(R u121 Z1270 121),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2241,Z3447⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,Z5068,Z795,Z795⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,Z2570⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,Z5287,Z961,Z961⟩,⟨Z1898,Z6923,Z1898,Z1898⟩,Z2850⟩,⟨⟨Z470,(R (R Z4448 u32 32) u96 96),Z470,Z470⟩,⟨Z1129,Z5458,Z1129,Z1129⟩,⟨(R Z2079 u100 100),(R Z7375 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u60 (R (R Z3092 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z625,(R (R Z4837 u32 32) u96 96),Z625,Z625⟩,⟨Z1341,(R (R Z5622 u32 32) u96 96),Z1341,Z1341⟩,(R Z2319 u46 46),Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R (R Z5118 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1724 36),Z6740,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2632⟩,⟨⟨(R u71 Z327 71),(R (R Z4139 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z980,(R (R Z5345 u32 32) u96 96),Z980,Z980⟩,⟨(R (R Z1950 u46 46) u54 54),Z6987,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2884⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R u71 Z1169 71),(R Z5505 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z7612,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z653,(R (R Z4924 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1388 u92 92),(R (R Z5642 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2420,Z3566⟩⟩,⟨⟨⟨Z181,Z3839,Z181,Z181⟩,⟨Z887,Z5173,Z887,Z887⟩,⟨(R u36 Z1770 36),(R Z6804 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z362 71),(R (R Z4264 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5377,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),(R Z7066 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z540,(R (R Z4738 u32 32) u96 96),Z540,Z540⟩,⟨Z1215,(R Z5547 u117 117),Z1215,Z1215⟩,(R Z2212 u44 44),Z3373⟩,⟨⟨(R u7 Z710 7),(R (R Z4980 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1470 u30 30),(R Z5747 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2440,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R Z5032 u117 117),Z758,Z758⟩,⟨Z1591,Z5815,Z1591,Z1591⟩,(R (R Z2504 u110 110) u128 128)⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z938,(R (R Z5240 u32 32) u96 96),Z938,Z938⟩,⟨(R u36 Z1831 36),Z6894,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2741 u54 54)⟩,⟨⟨(R u65 Z430 65),(R (R Z4430 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,(R Z5427 u117 117),Z1088,Z1088⟩,⟨Z2044,Z7273,Z2044,Z2044⟩,(R u57 Z3030 57)⟩,⟨⟨(R u108 Z581 108),Z4807,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 Z1277 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2281 108),Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z805 u96 96),Z5085,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1689 65),(R Z5870 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2584 u58 58)⟩,⟨⟨(R u7 Z314 7),(R (R Z4070 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z968,Z5298,Z968,Z968⟩,⟨(R Z1920 u117 117),Z6927,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2858⟩,⟨⟨Z479,(R (R (R Z4454 u32 32) u96 96) u117 117),Z479,Z479⟩,⟨(R u7 Z1139 7),Z5472,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z7459 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z632,Z4863,Z632,Z632⟩,⟨(R u28 Z1349 28),(R (R Z5627 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2336,Z3519⟩⟩,⟨⟨⟨Z87,Z3806,Z87,Z87⟩,⟨(R u65 Z853 65),(R (R Z5122 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6749,Z1744,Z1744⟩,Z2638⟩,⟨⟨(R u71 Z331 71),(R Z4176 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z984 28),(R (R Z5349 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7041,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z515,Z4632,Z515,Z515⟩,⟨(R u71 Z1175 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7665 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4933 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1392 u92 92),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2427,Z3583⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3859,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z897,Z5184,Z897,Z897⟩,⟨Z1782,(R Z6837 u116 116),Z1782,Z1782⟩,(R u60 Z2668 60)⟩,⟨⟨(R u71 Z366 71),Z4292,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5383,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2007 71),Z7074,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z545,Z4748,Z545,Z545⟩,⟨Z1227,Z5561,Z1227,Z1227⟩,(R u108 Z2217 108),Z3385⟩,⟨⟨(R u7 Z719 7),(R (R Z4984 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z5757 u117 117),Z1485,Z1485⟩,Z2446,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z773,Z5050,Z773,Z773⟩,⟨Z1597,(R Z5828 u117 117),Z1597,Z1597⟩,(R u57 Z2518 57)⟩,⟨⟨Z292,Z3984,Z292,Z292⟩,⟨Z943,(R (R Z5244 u32 32) u96 96),Z943,Z943⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z6899 u116 116),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,Z2826⟩,⟨⟨Z446,(R (R Z4434 u32 32) u96 96),Z446,Z446⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5434 u32 32) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2059,Z7294,Z2059,Z2059⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z593 u92 92),(R (R Z4828 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1288,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1288,Z1288⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z5095,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1698 65),(R Z6683 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z318 71),Z4104,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z972 28),(R (R Z5314 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z6939,Z1924,Z1924⟩,Z2869⟩,⟨⟨Z484,(R (R Z4466 u32 32) u96 96),Z484,Z484⟩,⟨(R u7 Z1146 7),Z5483,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z7486 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231⟩,⟨⟨Z641,Z4904,Z641,Z641⟩,⟨Z1359,(R (R Z5632 u32 32) u96 96),Z1359,Z1359⟩,(R (R Z2346 u110 110) u125 125),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5139,Z864,Z864⟩,⟨Z1757,(R Z6762 u116 116),Z1757,Z1757⟩,Z2655⟩,⟨⟨(R u7 Z336 7),(R (R Z4201 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z988 28),Z5365,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7051 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z520,Z4656,Z520,Z520⟩,⟨Z1195,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1195,Z1195⟩,⟨(R u108 Z2164 108),(R Z7810 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3335⟩,⟨⟨(R u94 Z681 94),Z4947,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z5714,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,Z2431,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z903,Z5202,Z903,Z903⟩,⟨(R Z1813 u100 100),Z6864,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u60 (R u36 Z2674 36) 60)⟩,⟨⟨(R u71 Z370 71),(R (R Z4318 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1044,Z5391,Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R Z7080 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z549 28),Z4763,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1232 u96 96),(R Z5577 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u108 Z2222 108),Z3422⟩,⟨⟨(R u7 Z725 7),(R (R Z4988 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5782,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2451,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u32 32),(R (R Z5060 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1602 u96 96),(R Z5834 u117 117),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u121 Z2547 121)⟩,⟨⟨Z296,(R (R Z3999 u32 32) u96 96),Z296,Z296⟩,⟨Z950,Z5265,Z950,Z950⟩,⟨Z1885,Z6912,Z1885,Z1885⟩,Z2836⟩,⟨⟨Z457,(R (R Z4441 u32 32) u96 96),Z457,Z457⟩,⟨Z1114,(R (R Z5438 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2072,Z7300,Z2072,Z2072⟩,(R u121 Z3059 121)⟩,⟨⟨Z609,(R (R Z4832 u32 32) u96 96),Z609,Z609⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5618 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2310,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z5111 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R (R Z5341 u32 32) u96 96),Z976,Z976⟩,⟨Z1937,Z6971,Z1937,Z1937⟩,(R Z2875 u117 117)⟩,⟨⟨Z489,Z4564,Z489,Z489⟩,⟨(R u71 Z1161 71),Z5498,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z7520 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3254⟩,⟨⟨Z649,Z4912,Z649,Z649⟩,⟨Z1384,(R (R Z5637 u32 32) u96 96),Z1384,Z1384⟩,Z2404,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z881,Z5159,Z881,Z881⟩,⟨(R Z1761 u100 100),Z6788,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2659⟩,⟨⟨(R u7 Z342 7),Z4236,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z999,Z5372,Z999,Z999⟩,⟨(R u7 Z1986 7),Z7060,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z529,(R Z4696 u117 117),Z529,Z529⟩,⟨(R Z1207 u32 32),(R Z5538 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7846 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3353⟩,⟨⟨(R u94 Z695 94),Z4960,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5738,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2435,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨Z1817,Z6885,Z1817,Z1817⟩,(R u60 (R u36 Z2680 36) 60)⟩,⟨⟨(R u1 Z398 1),(R (R Z4370 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1072 u117 117),(R Z5399 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R Z7200 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z557,Z4778,Z557,Z557⟩,⟨(R u57 Z1239 57),(R (R Z5599 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2226,Z3428⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5795,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2463,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
