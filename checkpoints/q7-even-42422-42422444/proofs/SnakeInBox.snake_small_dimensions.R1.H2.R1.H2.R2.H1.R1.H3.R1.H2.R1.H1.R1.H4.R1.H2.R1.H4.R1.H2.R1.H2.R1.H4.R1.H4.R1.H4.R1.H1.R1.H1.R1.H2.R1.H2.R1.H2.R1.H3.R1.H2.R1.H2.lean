import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s40664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 1044949472826228758) (lf 90117)) (node (lf 18143888236565) (lf 116557561659476) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 981879284283686956) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 101166881873968) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 1044942876830105638) (lf 7379382255801213173892)) (node (lf 11476983971) (lf 8412553050711841521688) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 8043681238323460374586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 1044923083607244808) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 702645113813434392) (lf 1044949476047454278) (lf 9731940489)) (node (lf 164929965760524) (lf 954848890963263516) (lf 164929965760524) (lf 164929965760524)) (node (lf 936861435992506508) (lf 109959216627784) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007699) (lf 8781316788803793485836) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546408279781031942) (lf 837769595577647158) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 1053958868151468072) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 1044923084412551188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3506497) (lf 127555698114586) (lf 1204359)) (node (lf 2214846491) (lf 126452897726560) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 8043618185729653817398) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967038111) (lf 127557308473424) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 882806693846089776) (lf 81000833945388945089052676)) (node (lf 56628003282983) (lf 963853891194765336) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 954865383637680186) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 828759097586614280) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3422740499) (lf 85770966990876) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 1035913683719208988) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 963882478497087564) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 6493974566855176880140) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 963872583899070522) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8053850152) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 8053981280) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227925) (lf 1044942875622146068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 7453277327278972731424) (lf 9463472261)) (node (lf 14966579355) (lf 125353386246244) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 954863183003811894) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3506547) (lf 8191291214212866113584) (lf 647185)) (node (lf 1035927981531652230) (lf 837755296490520604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1026922977138868282) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139946) (lf 7674701293364533772296) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46731190509573) (lf 85769423388683) (lf 46731190509573) (lf 46731190509573)) (node (lf 7583703085) (lf 963870381587218472) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 963886876543598676) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924212) (lf 855785093665898508) (lf 25233924212) (lf 25233924212))) (node (node (lf 12416393367) (lf 963880280480464968) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276715) (lf 819749697698054188) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 101164197519368) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375389) (lf 7674566193072293806102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3359063) (lf 8191246169420499304480) (lf 1237127)) (node (lf 88521357631641) (lf 702645112806801432) (lf 88521357631641) (lf 88521357631641)) (node (lf 47834058006599) (lf 1026920777310273590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 3473789) (lf 936859785516154954) (lf 1695879)) (node (lf 102815948431523) (lf 7527109337371195686940) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 8486457146985404858440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 1044957168468213768) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295441557) (lf 9329115176) (lf 14295441557) (lf 14295441557)) (node (lf 1466515) (lf 102262634922024) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 8634058128869695373398) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 1044917586854330388) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 1053954472319729740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325111) (lf 918828890037256236) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 720658412006014998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 936849887629803542) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 6493974574551758274586) (lf 155659)) (node (lf 1279039888305635348) (lf 1035945568885194763) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 94565516967980) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 936845487368699952) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1138699) (lf 3424613) (lf 1044946175365038118) (lf 1138699)) (node (lf 15235113123) (lf 8412616101106624823320) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 900822187572265018) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 828753600028393480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 837753102634795032) (lf 1044957173300052048) (lf 10805715081)) (node (lf 96768634470540) (lf 8412697168098940895260) (lf 96768634470540) (lf 96768634470540)) (node (lf 114362968211596) (lf 1026930674257133640) (lf 114362968211596) (lf 114362968211596)) (node (lf 679987) (lf 7305586270103599759372) (lf 679987) (lf 679987))) (node (node (lf 100615985504407) (lf 981884783385329718) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 1026938369496236072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287650685304900) (lf 1053962167089184858) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244301) (lf 1044926382947483668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8191246166121964421146) (lf 1335435)) (node (lf 2080595991) (lf 128649974775819) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 8633913996089433210934) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818464) (lf 6124949611188743929864) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 112711552868493) (lf 3309935) (lf 127555698294832) (lf 112711552868493)) (node (lf 56628540203047) (lf 1026904284635856920) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 981886979791339578) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076801099) (lf 8191147077034557440008) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013707411) (lf 900805696441352220) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 85769960947740) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1053954470105055308) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 1053944574500093959) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 125352379449384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1053967664647323748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 1044943975133790228) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 8781442900588476366880) (lf 10000375941)) (node (lf 8191210140627843104918) (lf 126451354222603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 954863184077553718) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 7231790284410349322248) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 3408249) (lf 882809992917844030) (lf 647215)) (node (lf 162730472685576) (lf 1053928081825529884) (lf 162730472685576) (lf 162730472685576)) (node (lf 99740291233317385855918090) (lf 1035930176930496570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 94567060045864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 100063074762792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843385361) (lf 981901275053113428) (lf 62127843385361) (lf 62127843385361)) (node (lf 25502367860) (lf 7305793435686459179020) (lf 25502367860) (lf 25502367860))) (node (node (lf 101715631349897) (lf 981894679258415176) (lf 101715631349897) (lf 101715631349897)) (node (lf 104466155454634) (lf 837764095133827116) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804116066455) (lf 127552476635144) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 828759099599880230) (lf 22541666164741)) (node (lf 88521290514584) (lf 1053925882802274328) (lf 88521290514584) (lf 88521290514584)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 6125012661583527231496) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7600842271574581133446) (lf 83571943604235) (lf 127558248497246) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 8633913981795782049820) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 8412679177889687191624) (lf 1679437) (lf 1679437)) (node (lf 202317723713616) (lf 5903624713299868942348) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14295408773) (lf 963864887317676076) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 1053952271081603112) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 8634103164865969160278) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 7010456383720266088468) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 963886877818667092) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 8412670155297269645356) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844702937114) (lf 792721503602212896) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244331) (lf 7674701301061115166742) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 7305631313796454940698) (lf 548883)) (node (lf 88521223397517) (lf 119855827910746) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1026915281094344748) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 127555160989744) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 614411) (lf 3408231) (lf 936849888971980842) (lf 614411)) (node (lf 1417349) (lf 8633995044390051610648) (lf 1417349) (lf 1417349)) (node (lf 44535120437257) (lf 8633995063081749282874) (lf 44535120437257) (lf 44535120437257)) (node (lf 8781695141208057757862) (lf 7453232278088559411208) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 981868290710913048) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 1035913683048071196) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1053952271484534856) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 1053942377423388726) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 1026940568519524392) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 1053967664244621408) (lf 14295916741) (lf 14295916741)) (node (lf 3162383) (lf 891813891221798932) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7674593220167616217120) (lf 1597603)) (node (lf 6375596055) (lf 8053850119) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552966797) (lf 3457393) (lf 7674728336952530599984) (lf 112711552966797)) (node (lf 88859811120685952419553286) (lf 83570937561112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 981886980865081402) (lf 13490495625) (lf 13490495625)) (node (lf 13355992209000575549482) (lf 891813890416492552) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 981879282806915112) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1026932872743518284) (lf 16040714439) (lf 16040714439)) (node (lf 2023639) (lf 1044926382410612748) (lf 2023639) (lf 2023639))) (node (node (lf 84122774184073) (lf 102263642062906) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 128650914381864) (lf 12416639129) (lf 12416639129)) (node (lf 14430134471) (lf 126451891175526) (lf 14430134471) (lf 14430134471)) (node (lf 3490073) (lf 828747003898052630) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 936849888300892192) (lf 13221666949)) (node (lf 6509830175) (lf 128651921129578) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172896167502018) (lf 8412679167994082541622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603345245797105732) (lf 8191020976244990836744) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1302673) (lf 3506553) (lf 127556101013566) (lf 1302673)) (node (lf 58827831894059) (lf 8633850931400998748188) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 8043699260418551283784) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897103) (lf 8191246156226359771144) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876947) (lf 109960223064104) (lf 10268876947) (lf 10268876947)) (node (lf 97318457409680) (lf 954865381221548072) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 8634103163766457532500) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958111) (lf 8191246158425383026700) (lf 1958111) (lf 1958111))) (node (node (lf 6789122479188201341064) (lf 1035937872303685643) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 837764096744439852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14430052505) (lf 720652914447876108) (lf 14430052505) (lf 14430052505)) (node (lf 3162407) (lf 828759098526138390) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 882806693175001126) (lf 40134926016521)) (node (lf 1335331) (lf 819738701508034584) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 8634112154473037873206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 1044919785072312328) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 109960223064075) (lf 1044957172092092478) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 8486403079600620503068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007733) (lf 828743704692031500) (lf 1007733) (lf 1007733))) (node (node (lf 30238650343447) (lf 1035922479140667403) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466517) (lf 112156629106728) (lf 1466517) (lf 1466517)) (node (lf 14430150867) (lf 1053959968602800214) (lf 14430150867) (lf 14430150867)) (node (lf 3482023) (lf 6272613642368306118676) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 116557293027412) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475344432) (lf 8412679162496524402732) (lf 21475344432) (lf 21475344432)) (node (lf 122610245001371) (lf 127554087247904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7674728322658879438870) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7305703371390492999706) (lf 1138821)) (node (lf 87971467575436) (lf 119856096542810) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 1053936878858616876) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 15570763893) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1663115) (lf 3359083) (lf 7674737340853250474026) (lf 1663115)) (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8412670162993851039802) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 7231889363602151653384) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 1035911486239457304) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 954875278705459276) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 7231817308207136849932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7895918115861830975622) (lf 100064887242806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 125351037239336) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 126451354222688) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 1044939577087213588) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 7305676353091263610912) (lf 4630585349)) (node (lf 12819112095) (lf 1053967666190827620) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 1044912088490803208) (lf 7181459523) (lf 7181459523))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 8191246178216592326704) (lf 7527046286980775231620)) (node (lf 127005875364007) (lf 1053925883205468184) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 1053944574500405306) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411962027) (lf 127555697967112) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 1035913683047514123) (lf 1220629) (lf 1220629)) (node (lf 3288719401) (lf 94566053412904) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434569) (lf 1053954470507790412) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 7305703363693911605260) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349911) (lf 954873077803057159) (lf 101715631349911) (lf 101715631349911)) (node (lf 32439015923739) (lf 8043600165833586163756) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038103) (lf 675614718748180488) (lf 14967038103) (lf 14967038103)) (node (lf 3244315) (lf 6493974572352735019030) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3424597) (lf 1044939577892519968) (lf 188423)) (node (lf 6509830173) (lf 702645107438092312) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 8412697182392592056374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241507) (lf 6493929528659879837704) (lf 15638241507) (lf 15638241507))) (node (node (lf 1433739) (lf 3375485) (lf 127556503666756) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 8633895967397272535068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509461699) (lf 918844282663174216) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 1044946173351772168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 125353386082344) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 1026922976333217832) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 1035944470581657684) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577847487) (lf 828744804740546580) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738740763) (lf 109960223457352) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 900814490990870572) (lf 4228309039) (lf 4228309039)) (node (lf 117661972889752) (lf 127552745070604) (lf 117661972889752) (lf 117661972889752)) (node (lf 3309863) (lf 1044931880639922198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 127555698212902) (lf 79791760605864921497911300)) (node (lf 1368227) (lf 7527109335172172431384) (lf 1368227) (lf 1368227)) (node (lf 127007486189767) (lf 1053942376416755766) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 7231844327605877866504) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 9060483083) (lf 1044946177378304068) (lf 5435957257)) (node (lf 1351106279510458380) (lf 7896125283639350624284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 981894677983346760) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 94567329038380) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680295) (lf 112158239719464) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698602707) (lf 1053962166686449754) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 7231844334202947633172) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 1053958870366240852) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475229728) (lf 981879283209945132) (lf 21475229728) (lf 21475229728)) (node (lf 122060489179290) (lf 936839989810561062) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 8191246163922941165590) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 1071984264730230806) (lf 155653)) (node (lf 18143888236557) (lf 117656804655190) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 981879284820557868) (lf 5570617411) (lf 5570617411)) (node (lf 53332690034767) (lf 101166881923120) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 900799099506311300) (lf 3514795) (lf 7674737338654227218470) (lf 900799099506311300)) (node (lf 12013854883) (lf 8486340027006813945880) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 900822186498523194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127008828350631) (lf 8781370829800298774536) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 83571943735320) (lf 1044957172628963398) (lf 10805715085)) (node (lf 11879686315) (lf 8412679153700431380508) (lf 11879686315) (lf 11879686315)) (node (lf 936861435992506508) (lf 8486529204579442917448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007667) (lf 5682272791614206427148) (lf 1007667) (lf 1007667))) (node (node (lf 87421443301523) (lf 900819990092513334) (lf 87421443301523) (lf 87421443301523)) (node (lf 65425170161687) (lf 116555749425192) (lf 65425170161687) (lf 65425170161687)) (node (lf 8043744303020015894674) (lf 1026940569861783642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3522881) (lf 7305793443383040573466) (lf 1335431)) (node (lf 2214846487) (lf 126450683084811) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 837769592691966006) (lf 55530505150531) (lf 55530505150531)) (node (lf 1004422578034032798) (lf 5460866824533992112136) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 891813893100847152) (lf 81000834017446539126980612)) (node (lf 56628540153895) (lf 8412697165899917639704) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 8412679170193105797178) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249672) (lf 7231916385199915925512) (lf 15638249672) (lf 15638249672))) (node (node (lf 5570224147) (lf 819740903148535836) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 1035913684256079900) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 8634058123372137234508) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 981886982677020730) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 1035953265466703912) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 8634112179761805312100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 7453376399873705295892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 7674638256163890004000) (lf 10000343173)) (node (lf 12819095703) (lf 125352379449355) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8412670160794827784246) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772475619) (lf 6493920521460625080328) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 3539315) (lf 1044949474571059248) (lf 253963)) (node (lf 8486322024707295297670) (lf 918820090991149084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174300739) (lf 1026922977675739194) (lf 58829174300739) (lf 58829174300739)) (node (lf 130857655943338) (lf 1044939576281907208) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10182728842672787832836) (lf 85771236016156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288670225) (lf 100062001020968) (lf 3288670225) (lf 3288670225)) (node (lf 62127843418129) (lf 8412697198885266473044) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007723) (lf 936849886958714892) (lf 1007723) (lf 1007723))) (node (node (lf 10805780629) (lf 981894675969933319) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 819749698234925100) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068487) (lf 101164197568520) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 8191075027137100775446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3408215) (lf 1044943975939096608) (lf 1368199)) (node (lf 88521223381137) (lf 837753097467265048) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630151028807) (lf 1053942375477149750) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 3506557) (lf 999913478834339920) (lf 1433759)) (node (lf 129204227498147) (lf 8043618171436002656284) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 8634031099575349706824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 1071984263790706696) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 900814492534374444) (lf 10537312389) (lf 10537312389)) (node (lf 12550856883) (lf 981894675969933352) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 981902374564741206) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 6125012668180596998164) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 112159246647372) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 7896161321232462676012) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 909811795379175450) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 999900282413105174) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 828750302701420570) (lf 286731)) (node (lf 1279039888305635340) (lf 117656804786262) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 94566053838892) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 999895882152001584) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 106507) (lf 3457381) (lf 1044949473899970598) (lf 106507)) (node (lf 1417379) (lf 8633977029991542095896) (lf 1417379) (lf 1417379)) (node (lf 44535120453701) (lf 900822188109135930) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 7010510420318724866056) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 900803497418096664) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 8634058096983858167836) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8634112164368642523208) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7453160222693544607756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 981884783653765174) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512780695877238806) (lf 117655261069352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531287650685304852) (lf 1053962167626055770) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260685) (lf 7305703368091958116372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3227973) (lf 6494001599448057430048) (lf 1597579)) (node (lf 4228112411) (lf 128652189450336) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 837769593765707830) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556703776) (lf 6493884492663606050824) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 95118293049477) (lf 3342703) (lf 7305766433879904206896) (lf 95118293049477)) (node (lf 88858040197222780681601030) (lf 1035911484024815640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 8412697184591615311930) (lf 14027399365) (lf 14027399365)) (node (lf 61030076604459) (lf 1044931879700398088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 900805696709787676) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 837764092583575592) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 112157703012428) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1044923083875680268) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261025489527685140) (lf 1053944576715079738) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 126451354222632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1053967665184194660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 8781541973183208931348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3457357) (lf 855785095008075808) (lf 1155205)) (node (lf 1318945) (lf 126452897874022) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 954863184614424630) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 891817192172601406) (lf 81605370723245044590002182)) (node (lf 162730942472200) (lf 85769423487004) (lf 162730942472200) (lf 162730942472200)) (node (lf 99740291233317385788735498) (lf 1053944574903140410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 1044942874816839688) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981046450943836164) (lf 94567328481320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 100063611633704) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 1053958868151566420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023663) (lf 7674728317161321299980) (lf 2023663) (lf 2023663))) (node (node (lf 10805780617) (lf 109960223260744) (lf 10805780617) (lf 10805780617)) (node (lf 104466155454618) (lf 8412553061706957799468) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798001593970114710) (lf 666609718516678668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 7305703377987562766374) (lf 40133852209157)) (node (lf 88521290514576) (lf 83570937102360) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 8634103147273783115830) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 7231817306008113594376) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187857) (lf 85770966892555) (lf 7453376422963449479230) (lf 1187857)) (node (lf 129205167022243) (lf 837755300114546716) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8634040106774604464200) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713584) (lf 6124985642184786214924) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7822122132367603810436) (lf 981879285827190828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 109958679560232) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1026938370301657174) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7231817312605183361044) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 981901273039798279) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 8634031084182186917932) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765696388194831515674) (lf 891800695404544032) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260715) (lf 1044939577221431318) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 7305658335394219212826) (lf 548899)) (node (lf 86322065875085) (lf 1035947767908483083) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1035922479812231212) (lf 14161600707) (lf 14161600707)) (node (lf 12913148743045081579550) (lf 107764488560708) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155211) (lf 3424615) (lf 127555698245674) (lf 1155211)) (node (lf 1876141) (lf 918817894920978456) (lf 1876141) (lf 1876141)) (node (lf 1477224663142154308) (lf 918836586081779770) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076843046387410583718) (lf 7674593206973476683784) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 83571944194072) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 1053928081825988636) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1053952272021405768) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 100063074762759) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 1053962166686400552) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916693) (lf 125351842578528) (lf 14295916693) (lf 14295916693)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 1044926383752790048) (lf 7158066364012550996100)) (node (lf 6375858207) (lf 9060679776) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 8486403093894271664182) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 1044942877501194288) (lf 6346382602072256233604)) (node (lf 88859811120685952352403462) (lf 8634103130781108699160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 981886981401952314) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355992209000575352874) (lf 909828288926007304) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 12013756563) (lf 963856091224653852) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 94564442800168) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1026932873280389196) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 7305676342096147333132) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462613) (lf 102263910498362) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416630936) (lf 8053981224) (lf 12416630936) (lf 12416630936)) (node (lf 14430134423) (lf 128650914431082) (lf 14430134423) (lf 14430134423)) (node (lf 3522841) (lf 7305604289999667413014) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1613957) (lf 3244369) (lf 999900283084193824) (lf 1613957)) (node (lf 2214830105) (lf 128652189565034) (lf 2214830105) (lf 2214830105)) (node (lf 7822338331541218279556) (lf 8486466144289054965814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195720855199842) (lf 1044916486537379848) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 1433745) (lf 3539321) (lf 891820490707484740) (lf 1433745)) (node (lf 58827831861283) (lf 774704905331245084) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206375243971) (lf 8412634141893413404744) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 1044943974328483848) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 116557292929064) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879694480) (lf 963872580610506792) (lf 11879694480) (lf 11879694480)) (node (lf 114912724066449) (lf 1026937270790029396) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958079) (lf 1044949472155140108) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1053952271081603083) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8043681230626878980140) (lf 1564735) (lf 1564735)) (node (lf 14295834777) (lf 792710508485935116) (lf 14295834777) (lf 14295834777)) (node (lf 3211559) (lf 7231916392896497319958) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 891813892429758502) (lf 40134926082057)) (node (lf 2886000675) (lf 8633895965198249279512) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1035927977370370102) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726957799) (lf 6125039683181291503624) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 112159246352395) (lf 7674737355146901635140) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 8633977032190565351452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104516) (lf 8486484168583169130568) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958563) (lf 7010429357724455305228) (lf 958563) (lf 958563))) (node (node (lf 47830836387863) (lf 1053936877918584839) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515669) (lf 1026932871938015272) (lf 1515669) (lf 1515669)) (node (lf 14698586323) (lf 117655798153302) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 6493974571253223391252) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 116557561462868) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475344416) (lf 8634040091381441675308) (lf 21475344416) (lf 21475344416)) (node (lf 120410684874907) (lf 1071944680499691552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 1044942875756363798) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1044931880908357658) (lf 1204357)) (node (lf 86321998758028) (lf 125351037239303) (lf 86321998758028) (lf 86321998758028)) (node (lf 8338874188302428700867) (lf 94566053969964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 15570763899) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 3391851) (lf 1044943976610185258) (lf 1155085)) (node (lf 30239321546787) (lf 8634031073187070640152) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 8486457139288823463994) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 7305676339897124077576) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 83571944325144) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8634103132980131954716) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 954875279242330188) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 7305604284502109274124) (lf 991349) (lf 991349))) (node (node (lf 7896026202252887867526) (lf 900822189115768890) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 126450683084840) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 126451891093600) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7305793440084505690132) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1044928582776078368) (lf 1409392645)) (node (lf 14966595743) (lf 1053967666459263076) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 8486421108292781178934) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779))) (node (node (lf 139275) (lf 3391859) (lf 1044943977012838448) (lf 139275)) (node (lf 819750800901554310) (lf 1053925883742339096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012041) (lf 102262098362426) (lf 15638012041) (lf 15638012041)) (node (lf 131407411765419) (lf 1071957875511640072) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190509587) (lf 1053928083772227612) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695688745) (lf 837769590141796392) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 1053954471044661324) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161204) (lf 7453277316283856453644) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805780631) (lf 954873081225707592) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909034) (lf 819749696624312364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577650887) (lf 675614719150833672) (lf 16577650887) (lf 16577650887)) (node (lf 3277083) (lf 828750302432985110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3473749) (lf 7305793446681575456800) (lf 319495)) (node (lf 6509830169) (lf 8412417942723020161048) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172896167501956) (lf 8634058111277509328950) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789637) (lf 828744803935240200) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695883) (lf 3391869) (lf 936857586492899398) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 819740901605031964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 918844283200045128) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 8191291192222633558024) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537345173) (lf 126452897726504) (lf 10537345173) (lf 10537345173)) (node (lf 1499315) (lf 1035930175722176552) (lf 1499315) (lf 1499315)) (node (lf 114912791199888) (lf 1053958868554301524) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577716415) (lf 7305586274501646270484) (lf 16577716415) (lf 16577716415))) (node (node (lf 50031738707987) (lf 963882479503720524) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309023) (lf 900814491527741484) (lf 4228309023) (lf 4228309023)) (node (lf 14362935448) (lf 792714906532446228) (lf 14362935448) (lf 14362935448)) (node (lf 3326247) (lf 855785094336987158) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014209030) (lf 3375457) (lf 1044939578295173158) (lf 79791760605869320014209030)) (node (lf 1400995) (lf 7822257240352062128152) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 100063612108854) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 7305631303900850290696) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 126452897726475) (lf 1044949475913236548) (lf 3288604689)) (node (lf 164929965760554) (lf 8633995046589074866204) (lf 164929965760554) (lf 164929965760554)) (node (lf 114912724082829) (lf 1026930672914923592) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 94567060668460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 981901273039798312) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134467) (lf 119854284406874) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7305631310497920057364) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 116557293158484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 8412697176895033917484) (lf 1597507) (lf 1597507)) (node (lf 120410617757850) (lf 127554489851942) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244337) (lf 1044943975268007958) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 6125039693076896153626) (lf 286725)) (node (lf 15944730714125) (lf 1026938371845161046) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 1026915279752134700) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034719) (lf 855780694075883568) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 900803497552822404) (lf 3375461) (lf 8191246172719034187814) (lf 900803497552822404)) (node (lf 15235080355) (lf 8633913979596758794264) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 8412616119798322495546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941383) (lf 6272640657369000624136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 774702707851493400) (lf 1071984267951456326) (lf 11879456909)) (node (lf 11611234445) (lf 8634040082585348653084) (lf 11611234445) (lf 11611234445)) (node (lf 114362968260748) (lf 8634103157169387765832) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 828744804203675660) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 954863185621057590) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 116556286296104) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1035947768579670106) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 7305658332095684329492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7453376403172240179226) (lf 1597575)) (node (lf 4228128799) (lf 128649974775815) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8412553067204515938358) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 5682227753418909384712) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293082253) (lf 3260783) (lf 936849889374634032) (lf 95118293082253)) (node (lf 30239724199971) (lf 8634058094784834912280) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012103) (lf 8634040099078023069754) (lf 15638012103) (lf 15638012103)) (node (lf 15638233288) (lf 7305703361494888349704) (lf 15638233288) (lf 15638233288))) (node (node (lf 10134659219) (lf 819740903416971292) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 1053928082228723740) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 981896876469731404) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 102263910301754) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 1053967664244621352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 1035953266137808996) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162391) (lf 7674737328758622568468) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122437) (lf 3342667) (lf 8191147090228696973344) (lf 1122437)) (node (lf 14966579351) (lf 1053968763756265483) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 8486457137089800208438) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3252619) (lf 1044957171152568368) (lf 385055)) (node (lf 26940786663433) (lf 85768349745180) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 8634112156672061128762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 7453367386077380771848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83418980732527781374738436) (lf 85770967646236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703081) (lf 1035927976698888232) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 8634058127770183745620) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007707) (lf 7305766414088694906892) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 981894678989979720) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 7379535393577343860780) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 891787500862357512) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440925) (lf 1044923084546768918) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3424599) (lf 1044949473497317408) (lf 1630343)) (node (lf 725166411895472272) (lf 83569326489624) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687899719) (lf 100063075106870) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1044917586049024008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3539325) (lf 127557308973136) (lf 1695903)) (node (lf 129205167038635) (lf 837755299040804892) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 954873079682203720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 5534689831825006821388) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670533) (lf 900814492802809900) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1053959967663194198) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 112159515148364) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 8043735273822407524396) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844703002698) (lf 747685507328426016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162411) (lf 127555698081814) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 7010483408616565243930) (lf 548875)) (node (lf 1279039888305586188) (lf 117656804851798) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 8634103141776224976940) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 999895882554654768) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 221195) (lf 3506533) (lf 7305703380186586021930) (lf 221195)) (node (lf 15369347235) (lf 900803495874592792) (lf 15369347235) (lf 15369347235)) (node (lf 40136939708425) (lf 7896125300132025040954) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 7231871349203642138632) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 954846692946640920) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 981870488727535644) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1035937872975020104) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 100064618610742) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 117655797940264) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 119854821408858) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293453) (lf 7674638249566820237332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3162439) (lf 828753601639006240) (lf 1335443)) (node (lf 6375596059) (lf 9060614240) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 837769594302578742) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859683) (lf 828739306377019400) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3408241) (lf 1044939578966261808) (lf 112710479093893)) (node (lf 88859811084653856798556166) (lf 1053925882802733080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 8486484160886587736122) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 918820094950866972) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 954857684640038952) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 112158239883340) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 6494001588452941152268) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685128) (lf 102262098051079) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 126451891093544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419007622332438) (lf 125352379547748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 882806692772347936) (lf 13221601413)) (node (lf 2214846493) (lf 126451891093515) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311429) (lf 8043744286519220420662) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 7453151213295266594824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 3449251) (lf 936853188446388286) (lf 1187979)) (node (lf 1400875) (lf 85769960357916) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1053944575440011322) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929871) (lf 7453376393276635529224) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182981046451145187332) (lf 100064618266664) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11879694508) (lf 900822184887795752) (lf 11879694508) (lf 11879694508)) (node (lf 101553901283135817486237712) (lf 116555749523540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023647) (lf 1044942875085275148) (lf 2023647) (lf 2023647))) (node (node (lf 12416458905) (lf 1026930675263766600) (lf 12416458905) (lf 12416458905)) (node (lf 104466155389082) (lf 8633913990591875072044) (lf 104466155389082) (lf 104466155389082)) (node (lf 14430150857) (lf 666609718919331852) (lf 14430150857) (lf 14430150857)) (node (lf 3211553) (lf 7674593214670058078230) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134925950981) (lf 3440987) (lf 8191147093527231856678) (lf 40134925950981)) (node (lf 88521290481808) (lf 8633850929201975492632) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 1026920778115612726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 7305604282303086018568) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 9060024331) (lf 7674737351848366751806) (lf 1140957193)) (node (lf 6862972516324592599178) (lf 837755300651417628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 963880278936961096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 6272559594774731063308) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 94567060471852) (lf 1237015) (lf 1237015)) (node (lf 1515699) (lf 109959216431144) (lf 1515699) (lf 1515699)) (node (lf 5839151171) (lf 1026938370838528086) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 7305604288900155785236) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 981901276059746388) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228259873) (lf 954857686519414828) (lf 4228259873) (lf 4228259873)) (node (lf 122610245066955) (lf 936836691678330912) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 7305793441184017317910) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 6494019610548032061466) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 119855828041818) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 1035922480349102124) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 114361558278224) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1269899) (lf 3457383) (lf 1044942877098541098) (lf 1269899)) (node (lf 1876101) (lf 8043735262827291246616) (lf 1876101) (lf 1876101)) (node (lf 1477220814650114056) (lf 918836586618650682) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870068535266164902) (lf 8191102041038283653128) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 83572212629528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 85769423945756) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 109959216758856) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763))) (node (node (lf 118209782210711) (lf 100063074762763) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 119854284357672) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 125352379449440) (lf 14295802005) (lf 14295802005)) (node (lf 3244303) (lf 127555698065428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3293511) (lf 6494019613846566944800) (lf 872488965)) (node (lf 10805829787) (lf 8053850123) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 8633977046484216512566) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024067) (lf 7674476113383164837896) (lf 6913024067) (lf 6913024067))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 7453376415266868084784) (lf 7526974222789667537028)) (node (lf 127005338427555) (lf 1026904285978066968) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 1026922976333529146) (lf 15638077641) (lf 15638077641)) (node (lf 13355992207350703931434) (lf 936849886690279432) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14161240211) (lf 981870490002604060) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 1026915279751708712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1035940071998275660) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 918844284206678088) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 7379517379178834346028) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 666607519493423112) (lf 14967038151) (lf 14967038151)) (node (lf 3162395) (lf 1044919786011836438) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3342673) (lf 127555698163744) (lf 1105927)) (node (lf 53328528777241) (lf 9060679792) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 8634040096878999814198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195720855199812) (lf 8781316786604770230280) (lf 195720855199812) (lf 195720855199812))) (node (node (lf 1695889) (lf 3187075) (lf 936856486981271620) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 774704905868115996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 8486421118188385828936) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143666798638) (lf 8781541966586139164680) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10537312403) (lf 117656804573224) (lf 10537312403) (lf 10537312403)) (node (lf 11879678096) (lf 981886979388424232) (lf 11879678096) (lf 11879678096)) (node (lf 114912791199944) (lf 1026937271326900308) (lf 114912791199944) (lf 114912791199944)) (node (lf 1827007) (lf 5903633724897170210836) (lf 1827007) (lf 1827007))) (node (node (lf 32437539397651) (lf 1053952273296474184) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341815) (lf 8412616112101741101100) (lf 4228341815) (lf 4228341815)) (node (lf 14363033800) (lf 891789699885613068) (lf 14363033800) (lf 14363033800)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 936849888703545382) (lf 79790579942186610048679940)) (node (lf 3422871587) (lf 819738703118647320) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 1035927977907241014) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 6493974564656153624584) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 116557292929035) (lf 8191246189211708604484) (lf 2214731785)) (node (lf 1417261) (lf 900805695434719260) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 8634058121173113978952) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958547) (lf 7231790286609372577804) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 1053936879865249836) (lf 47832447000599) (lf 47832447000599)) (node (lf 12349489300) (lf 1053954470104891432) (lf 12349489300) (lf 12349489300)) (node (lf 14295916739) (lf 1026940568519573594) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 1026937272333533268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926021586976) (lf 963864885774172204) (lf 175926021586976) (lf 175926021586976)) (node (lf 122060489244874) (lf 792724801734443046) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457325) (lf 7453376400973216923670) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 855785094605422618) (lf 1335429)) (node (lf 87971467526284) (lf 125353386082400) (lf 87971467526284) (lf 87971467526284)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 127556503167044) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217805837) (lf 3441003) (lf 1071984266072408106) (lf 42334217805837)) (node (lf 56627600613411) (lf 954846691940007960) (lf 56627600613411) (lf 56627600613411)) (node (lf 128106595147973) (lf 8634031091878768312378) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638249700) (lf 7674611221371986198536) (lf 15638249700) (lf 15638249700))) (node (node (lf 3422724115) (lf 83571944390680) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 1026906485001322524) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 8634040108973627719756) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 6125039685380314759180) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900678) (lf 900822189384204346) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841239) (lf 128649974775848) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470487) (lf 128650377511008) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 828759099197227040) (lf 4630618117)) (node (lf 10671579287) (lf 125353386180708) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 918834387595395126) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235))) (node (node (lf 253969) (lf 3424627) (lf 8781541988576371720240) (lf 253969)) (node (lf 1035923583015338118) (lf 83570937692184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 102262635233338) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 129207851638955) (lf 7231979435594699227144) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 15944596496389) (lf 1053928084040663068) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288703017) (lf 918834384642424872) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395977) (lf 112158240014412) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161204) (lf 7674638245168773726220) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101715094462601) (lf 954873077803057163) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 8412535047308448284716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14430036119) (lf 720650715021967368) (lf 14430036119) (lf 14430036119)) (node (lf 3293467) (lf 7231844335302459260950) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3490133) (lf 7674728328156437577760) (lf 581639)) (node (lf 6509830161) (lf 8486204919017992585240) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 981884781841825846) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477))) (node (node (lf 1302663) (lf 3416479) (lf 999907981276201030) (lf 1302663)) (node (lf 102816082665643) (lf 819740902141902876) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 8043735289215570313288) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 1044949471886704648) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525703317) (lf 9060614184) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532083) (lf 1053944574500093992) (lf 1532083) (lf 1532083)) (node (lf 114912791167120) (lf 1053958869091172436) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040845503) (lf 7674521155976508391444) (lf 16040845503) (lf 16040845503))) (node (node (lf 85231410240267290920763402) (lf 112159246516300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 8412634126500250615852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14228717720) (lf 936830094205911060) (lf 14228717720) (lf 14228717720)) (node (lf 3375401) (lf 882806692101259286) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 7305793449980110340134) (lf 110511187435657)) (node (lf 1466531) (lf 8043618169236979400728) (lf 1466531) (lf 1466531)) (node (lf 127008023044291) (lf 7527172404258653405242) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 7674566185375712411656) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 9060614155) (lf 1071984267817238596) (lf 5436088337)) (node (lf 1351106279510458380) (lf 918820093944234012) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 1053952271081799752) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 8191020978444014092300) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 94567329103916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 116554675683368) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 119854821277786) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 7674566191972782178324) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 116557561593940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 8486484153190006341676) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 127554489901094) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 6272613645666841002010) (lf 548869)) (node (lf 18143888187405) (lf 1035945571099918422) (lf 18143888187405) (lf 18143888187405)) (node (lf 97322144410151951708749891) (lf 1053936877919010860) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690001999) (lf 882802292242808880) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 900803498022609030) (lf 3391845) (lf 1044943976341749798) (lf 900803498022609030)) (node (lf 12013887651) (lf 837753101628162072) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 8633977048683239768122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 819738704125280280) (lf 1071984268219891786) (lf 14026940557)) (node (lf 11879686285) (lf 963856090218020892) (lf 11879686285) (lf 11879686285)) (node (lf 112713499443340) (lf 1026930673720262728) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 963870384875814966) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 117654187327528) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 1035947769116541018) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 7674593213570546450452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3457347) (lf 7674737332057157451802) (lf 1204363)) (node (lf 6375612447) (lf 128651921014880) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 8486340043499488362550) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556818512) (lf 5903588682303826657288) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 112710479126669) (lf 3285391) (lf 999900284157935664) (lf 112710479126669)) (node (lf 56628540137507) (lf 981868289704280088) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512009) (lf 963872582892437562) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 837755301926486044) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1053928082765594652) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 981896877006602316) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 7231844329804901122060) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 1035930175722176523) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 125351842578472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1035953266674679908) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 8191246162823429537812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 1044931881311010848) (lf 13221568645)) (node (lf 14966841503) (lf 126452897808486) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8634031089679745056822) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 7010429355525432049672) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3375481) (lf 1071984266475061296) (lf 647199)) (node (lf 162730942472230) (lf 1026906483658653724) (lf 162730942472230) (lf 162730942472230)) (node (lf 99740291179273090748661770) (lf 1035930176393625658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046451145187346) (lf 85771236081692) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7583703057) (lf 1053942375476805672) (lf 7583703057) (lf 7583703057)) (node (lf 53331750363153) (lf 981901274516242516) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007675) (lf 1044939576550342668) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 981894675969933323) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 8043618180232095678508) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068439) (lf 891787501265010696) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490077) (lf 6494001593950499291158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1044957170078826528) (lf 1122313)) (node (lf 725166411895472272) (lf 1026904284635398168) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687883331) (lf 100063611977782) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 5903651732698609958920) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695919) (lf 3383707) (lf 1071971072872398928) (lf 1695919)) (node (lf 129204361715875) (lf 8412553052910864777244) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 954873080219074632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 5682263784414951669772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474325) (lf 954857688062918700) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 117655798022230) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 963886877550231636) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 954857685445673004) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844703002650) (lf 792721503199559712) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195179) (lf 1071957876451164182) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 7231844337501482516506) (lf 286739)) (node (lf 88521223397525) (lf 117657073287254) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1026915280557473836) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 127555160940592) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 352267) (lf 3539301) (lf 8781442906086034505770) (lf 352267)) (node (lf 1876131) (lf 900803496411463704) (lf 1876131) (lf 1876131)) (node (lf 44535120453641) (lf 8043699252721969889338) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 7305658325498614562824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 963853892201398296) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1026906483659112476) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1035937873511891016) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1044917586317459468) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 1035927976698888203) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 119853210615848) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531287650685190164) (lf 1035953265466703968) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3326221) (lf 1044931880505704468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7305658338692754096160) (lf 1597587)) (node (lf 4228112407) (lf 7516979211) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 900819987475267638) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3441009) (lf 7305793455477668479024) (lf 112711552835717)) (node (lf 88859811120682653817520134) (lf 83570400690200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 8634058113476532584506) (lf 15638012101) (lf 15638012101)) (node (lf 13355992209000575549514) (lf 882806691161735176) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 12013723795) (lf 954848891969896476) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 963864884028997672) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8634103159368411021388) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 7674593209172499939340) (lf 2023655) (lf 2023655))) (node (node (lf 1261025489527668744) (lf 102263910432826) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 128650377510952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038163) (lf 1053968764695822438) (lf 14967038163) (lf 14967038163)) (node (lf 3326231) (lf 1044949472692011028) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3539277) (lf 891813892027105312) (lf 1220741)) (node (lf 53328528793629) (lf 128652189499498) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377182341) (lf 963870382258569270) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 7674512142180183867400) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 3473785) (lf 999903583229689918) (lf 1187975)) (node (lf 58827831877675) (lf 774704904257503260) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 102262635364410) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929839) (lf 7674737322161552801800) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657363) (lf 102263641554984) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 918836583665713192) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901350691461298487312) (lf 116556286394452) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023615) (lf 7674737324360576057356) (lf 2023615) (lf 2023615))) (node (node (lf 12416393353) (lf 1035937874518523976) (lf 12416393353) (lf 12416393353)) (node (lf 102816283967642) (lf 837764096207568940) (lf 102816283967642) (lf 102816283967642)) (node (lf 14430150809) (lf 720652914045222924) (lf 14430150809) (lf 14430150809)) (node (lf 3244321) (lf 1044926383081701398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 22541666230281) (lf 3473755) (lf 1044931881713664038) (lf 22541666230281)) (node (lf 88521156264080) (lf 774702706844860440) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768226848774) (lf 1026920778652483638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 7674539163777948139528) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 100064618266635) (lf 1044949475510583358) (lf 2214731789)) (node (lf 8633859947400709554314) (lf 8412616103305648078876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 963880279473832008) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723467824) (lf 6493920523659648335884) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 30238247673875) (lf 1035922481355735084) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416606357) (lf 981896874993221672) (lf 12416606357) (lf 12416606357)) (node (lf 5839151123) (lf 1035945570093285462) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 6125039689778361270292) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 981901273039798283) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926021586976) (lf 954857687056285740) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245066907) (lf 127554087198752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375405) (lf 7453367393773962166294) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1044928582373425178) (lf 1106053)) (node (lf 87971467575444) (lf 119855828107354) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161633475) (lf 1053936878321745964) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 114361558327376) (lf 14967070935) (lf 14967070935))) (node (node (lf 1400971) (lf 3539303) (lf 7453376411968333201450) (lf 1400971)) (node (lf 125355869618308) (lf 954846690329395224) (lf 125355869618308) (lf 125355869618308)) (node (lf 1477224663142137864) (lf 8043735281518988918842) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9076870067985174806694) (lf 1044926382142177288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 1026904286984699928) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 85769960816668) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 100064618807350) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 119854821228584) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112082825364) (lf 1053968763756265568) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260687) (lf 7305766418486741418004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 7010528447911373914144) (lf 1409359877)) (node (lf 10805829783) (lf 1035953265466703883) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 900819989085880374) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024035) (lf 8190984947447971807240) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 7674737344151785357360) (lf 7527046280383705464964)) (node (lf 127005875298467) (lf 1035911485232824344) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399305) (lf 1035930175722487866) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962059) (lf 999900281473581064) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 1026906486007955484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1053936877918584872) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1035940072535146572) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 828759097855049740) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 918844284475113544) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 7822239236948668891180) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716439) (lf 666607519896076296) (lf 16577716439) (lf 16577716439)) (node (lf 3195163) (lf 6125039690877872898070) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3391829) (lf 7305766425083811184672) (lf 73735)) (node (lf 53328528777233) (lf 9329115248) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 963870383869182006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 5903633718300100444168) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302667) (lf 3219847) (lf 999906881764573252) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 8412535038512355262492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 8633995070778330677320) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143398363182) (lf 7674755336560062316552) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670547) (lf 9060483112) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 102261024309288) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 8634112170965712289876) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577847519) (lf 6493929535256949604372) (lf 16577847519) (lf 16577847519))) (node (node (lf 50031738724379) (lf 109960223391816) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 8486403088396713525292) (lf 4228341791) (lf 4228341791)) (node (lf 14363033752) (lf 891789700288266252) (lf 14363033752) (lf 14363033752)) (node (lf 3260711) (lf 7674638250666331865110) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 6644097059) (lf 7379535382582227583000) (lf 6644097059) (lf 6644097059)) (node (lf 118211393167559) (lf 1053942375879884854) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 828750301493461000) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 117656804573195) (lf 1044943978355015748) (lf 3288473609)) (node (lf 26941055131661) (lf 7822338307344378200092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 981894677446475848) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735))) (node (node (lf 47832446984211) (lf 94567060602924) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 112157702848552) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1035947767908532314) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 7010483405318030360596) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926021586976) (lf 963864886311043116) (lf 175926021586976) (lf 175926021586976)) (node (lf 122060489244826) (lf 792724802137096230) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522861) (lf 7674737329858134196246) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 936849887898239002) (lf 1597573)) (node (lf 1302559) (lf 125351037239307) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 7822257256844736544822) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967038159) (lf 127556637335622) (lf 14967038159) (lf 14967038159))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 855785096081817648) (lf 80999653353768227677749252)) (node (lf 30239724216359) (lf 8412679151501408124952) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 954865383100809274) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 1044928581165465608) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812127763) (lf 83572212826136) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 8634112140179386712092) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 963882477960216652) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 6272613637970259607564) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 954865384644313146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 7516979240) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 128650914381920) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 7674728321559367811092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 7305703374689027883040) (lf 4630683653)) (node (lf 12819095707) (lf 125352379449351) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 8043735279319965663286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3473779) (lf 7674755358550294872112) (lf 385041)) (node (lf 1035927981061849222) (lf 774704900767809564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8634103149472806371386) (lf 1663051) (lf 1663051)) (node (lf 130857656139978) (lf 7305766411889671651336) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46731190542357) (lf 85770967580700) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 954863182198259752) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 8634040113371674230868) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 1044931879968833548) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10268893321) (lf 954873081494143048) (lf 10268893321) (lf 10268893321)) (node (lf 11585104749883086422042) (lf 8633895976193365557292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577650839) (lf 720650715424620552) (lf 16577650839) (lf 16577650839)) (node (lf 3326235) (lf 7305631311597431685142) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3539285) (lf 1044942876427452448) (lf 1122439)) (node (lf 87046200935750735069642768) (lf 8633778871607937433624) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 47833655337027) (lf 981884782378696758) (lf 47833655337027) (lf 47833655337027)) (node (lf 127558718603460) (lf 7305586267904576503816) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1433735) (lf 3441021) (lf 127556637884486) (lf 1433735)) (node (lf 129204361732267) (lf 7379535384781250838556) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 8781587002582412951560) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876933) (lf 9060679720) (lf 10268876933) (lf 10268876933)) (node (lf 1466531) (lf 102262098051112) (lf 1466531) (lf 1466531)) (node (lf 114912656949392) (lf 116556286525524) (lf 114912656949392) (lf 114912656949392)) (node (lf 135255903944894) (lf 8191029990041315360788) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 85232590831888008332066826) (lf 1035940071326973963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 8633995055385167888428) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794139) (lf 936830094608564244) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 891813891356016662) (lf 3424553) (lf 3424553)))) (node (node (node (lf 684626317392527492) (lf 3440993) (lf 7674728331454972461094) (lf 684626317392527492)) (node (lf 1859747) (lf 837753100017549336) (lf 1859747) (lf 1859747)) (node (lf 7896134315035445444742) (lf 7822320309438543102010) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 8191075019440519381000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 9060679691) (lf 1044946177512521798) (lf 5436219409)) (node (lf 164929764409356) (lf 8634031075386093895708) (lf 164929764409356) (lf 164929764409356)) (node (lf 114362968260804) (lf 109958679756872) (lf 114362968260804) (lf 114362968260804)) (node (lf 1007715) (lf 1044916486805815308) (lf 1007715) (lf 1007715))) (node (node (lf 84023517546408279848181766) (lf 837769595309211702) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 1026937269984591912) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 8191075026037589147668) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 116557293224020) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 8634058105779951190060) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1071950177655177258) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 8191291199919214952470) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p40664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ce8f980caa3970c548e55279822649d293bc82f107f235c41f5275812e0c8407444e38132138a3c8c05701961e4446a877900f2001492c51f5819647d40be483181961e443ca88d5118a1de44188077000e11a2273c09909cd49ce031832301d149be115808d24dd49c61bf8780a4df047c936c37f243149ae01a80a2a4cf143402b840124cd49a602b9267891e11aa931d26301954996428854ca4c71e543be80788f371e6c065526186e60ea292fc057034e05f292ec6ab09950e0e1bb82ba86f70e0c1bd912ea4b71e440655259a39a0ab292ad2550195495e0b385969177237445d870a8ff71df43fd5201834e03d4162830f0f01475e1d883a8a38b038c06e91c48fb3034407183528f03015c3c088770fb20aac007800523ad1e0602b87810f5a48028f9d1f3056149563cb8813914e204a929c2f5069549468fb87b8a3bb005406591dd0ec91fb643b87eca49f018412285b9033120ae462882a906f205c41b47d18fa2032a3c9c7930195493601b805701ea080403b924b8f3e050a924d23307f147a613c91e8a48f015c076809f00ee49163be8788a487047c0bd42d5876e0b52920c56b0c02179a916c063245948fe04782d4a47b0b1c3f088cea4770cf41fc480991ba202291cc8a70fd548de3f688770f1948d60828307069548460498105060e4842919c8cb10391dae3b58854a4630c8c15d473d8e7a48be3a488c911ba236a3f0c8b30fc1472606591c900ed47fe06880dd23fd1dce3b9885ca45b0c8c8e2486b91ba21aa915c6c90d1d48a61a283f0903347dc3f44807900e239c40c48cb919a232a3ccc7990195215e46e8856a44f056c1ba522587e21dde3bb88068f3f1e7c46b877a80ff04240db807ea447149c074522180c2090c1c98196a43f0424132521d85ae1f9e06591dd0fcd1f9646a87e4a2df01148b7521b84e6199415947d5918a1f523bec8c50ef9484e02d82c52425486602c80cb23ea060290bc8e7100d4856088826ca42700dc03a478791ae1e1a3fcc7f9069144be3858749225e22e2908c04b0165483e3e9920591ae1f9a8f9d1f30fa947be02d92048fa31e4446a87848edb20dc3b5c0cb0eda1e6a3b1c7d10fb21d8c3b58779106a47ba906c795019547be8f78078a417032c23587952413231441852078fb221dc41a520584e60ab2901c4010b4611c2900c075000605ea8a4c045229147fe021807ea3fb02648fdc52101d147e68fa80caa3e347c406551f7918a1ea28fac7a923e723143ca51f18f2e459c0bd47fd8ed61ff28f7c00708d51e9646a87a4a3db01d48f5c0cb239347243bc51e9865e018c1c882baa3cf229c3dd51d3a3a61f428f2c22902f5478e46a87d0a3c3017c03f47b791ae1eda416c8d51059477e06587b723bb235c3c951db8f96097a0fcc09503f14766068834a8f571eac45387d6a3af05ec03a91d58f4a474e46a8778a3a3235c3cf51578132455a8e7c76b0fb1226e46e889aa39b1f64065876b0f3107f604a81fca39709cc15541fd825a07f23fcc0cb0ff2472646a8790a38f018c19791c584f20aea042c05f0109470e031832f04f20af2458c6eb0ee31dc445851c18a6a13fa8dfc09503f920162a291808eeb1dd440251bd85060a1438c47738ee623428ddc2550c51206640c83f2a37306341d551b7814e14228dac7230e7546ce0eb8208a363098c10e476f91961dbc40e83f0a35f1ca423285a8a35b0d6c1ba51ab91021dcc41083f2a353456c01947778eee20628d3c27b00960a5a8d2c3f30712468e40c87ff91ce1ffa8d0c26302ba085a8cfc35d02c20dd28cec175071122f645e870aa3371f1442cc8cd10b121a643488e70f811ec63b987b0a33321c4441880ea32f239c43451958bce464e385886d119a22f2430c8e710c1464638c918f805a00bc326518d85120cb4177518b8e5a05d42d5518986560bb28c3c32905dd461622484fea307135427f51818e7645fe313855f9196233443f45558aaa03542af517d8e3e158c2c4517b803600bc229517984fa09ec1e7517787960f3c8bac09704f60cac17751738b8a170409b517180be042c03f516f80be12ec042513d882244f28b6c0990a521044273426781aa0394133516b80ca120439a847ea2d320cc8b3c8a70f55459624091638cde19e438c516181b60384019515f8e3a19548aec7491112233446f515b84fa09fc38c515980ca14a423f51578a56139a8aac1cd0bb9454e29980e8a2a308ec31141c98212017c0e4807ea29f042402f81cb096202028a6c1c30bb9452e092816a84df033c06e826a84d309bc0688268a293017c25c8082a28f14942ae514581c609aa8a1c05f0216020a259c05f0966020a8a0c10f06a544fe0a8828b006544f604c852909bd44ee04c840b22751266291806509321024240513b89f2148426f51398af615f489a51378e920fc446d88dd103544d614a828f006544ce2f291318e9221a4897c8e711b144b614082eca2571c6c39e865322532324443c8dd110d449e3a2912585f6448e3a487f511662382890c745098217aa39fc71b0e4a1cfa88fc13503ed4476389870f0d261a3419882ba8e831c6c3a0511b8e361c9c39f51198aea15dc019511786821bba88ac74706b20f541dd511385020ca416151118e8a18042b585e4a21f0d0417d510d85460b1a39dc71b0e75442e29f85451a59) (ReplayFast.packedGroup 6 0x67a983c29706be0dd2982c0f3007a13c4051530383ea07e409a85f4a603011425d8082a5ff12d4351529d8c964a7297ec67f0d0a1c6297dc64d0e314be6049821a896f12dc04352f7882a104c38c52f5906e11a23f3c08f062e0edc3f351d3a3a60ab2979c52309014bc60e0924ea5df474c15552ed8976021a975c11306a54ba62978486a5cf127424052e580c2090c07452e3806a12442788077248a0282910c1bd2442006c8f052e18c7a197a96fc243064a0e4c1f5529180c24a4296ec7e923ee490a96dc5df03c14b661db822b03b949760ee925d0f714b5e19282470fa1454e1239152a5ab190c36252d387fa11a2950c24300c24a823e6c25f01421e1c3e64827881a115a203c407104d454e1999152a5a318f436252cf8f421e22966c6590e314b2e0bd92b7a56e050a964c4b101094b1e8cb887b0c4d4b16291847ea587127423f52c186da1c6295fc03108a94aee441879b0ef220dc95d52bda2b60a5a95dc0792573001c23452b78f4a1e7295ac5a30301476e44191daa4cb220c932525182fa49440ef52b38b32188a958c5b903394abe2048486a55b0d741e752ab8b32198424352a98efa01e2953c04523c14a5e1fe846aa517090c944c125032d49ee4118748a4df102424e8456a4d7197422b486790ce22e2934c3b507d5497e04f878924bb1e840a1440f8e92208c1f9440d881e103438c525b80ea47548f2525991b62204313484d909a236a926c5bd248f1294242521b834e47921d6c5bd08fd0e961d287110759480e903846a8707018c1c1460b8466182a3d1c08b0f45480602d9258a3e7016c8f9516580ca45923b6c5150ed91d8e02e8762a27f057c89f42d5811e0b52473c09124b92396048927a91c70c6c93748e180ba486a46fc5172405237608d924c91b3022c92348d784464a5a46ac065251523360329288918b088c92f48bd84464802459c50f24d122ae045926a80f3015c03c407580ae01d203bc05700ed01ee02b807a8d671d0c35946b58e861ad2358c7430d611abe3a186ae8bd31d142f445e58e8a17920eec08d03b90aae02d82aa8147022c05142d7811e0b5a0efc08d03bd078604681e088db0174236446b80ba11aa04fc08b013d131e04884c688d30174234447180ba11c2237c05d08dd0abe02d82ae8567016c15942ad80b60ab2158c05b0561060602c818082fb01640be417f80b205fa0bdc05902f5131604884c48993024426440a181160282454c54109e5163e38f858e8b1b1c7c2c6458b8e3e162a16dc08f05b5132e04884ca87771d1c1dd45eb8e8a17aa2f3c7450bcd0efe3a383be877b1d1c1de45898e3e162216cc08f05b1195638e86548ca31c7432846538e3a194a453c8cd1179224e466889290cb23344324803919a200a3efc8cd0fbd222646688889143237446c484791ba211a3f8c8dd0fe11f0e46e87c28ecf23143b347a1918a1e82441c8d524b51d8646a8760907b2354450482591aa20f2411c8251045204641288108fef20943fb47e3904a1f8a3e4c8250f911ece41287b29103220c4404871910621c2433c88310cd2176441885c909b220c426483b910620ea3e3c8830f8d101e4598406913f22cc44f489591662252425c8b3109520e64598838911722cc445476991ce1da244cc8e71131205e40b88aa90f3205c43c4855902e215243bc877115121d645388748ecb235c3b2482991ae20a23a4c8e50e91236e471874891b3236c3a448c391b21d22460c8e10e9122fe46f87488e17230c38548b991821c2a413c8bf0e151da645c870a880f209c20340158ed200523b3c76700291d963b280148ec31d8400a51cb80b6472a8f2c11f00b24792952c1010082478293ec52324f948c60319230a4831d14920518d812e46328c3c097230d462604b9188a54704448a344df8132137a05cc093017102de04980b68577018c15d44e181321382272c09909c90b0e03182c2857f018c15f42bd80c60af2160c06305810bce04b82f285db025c17642ef812e0bba896c09722590bc604b82f089030194240419780c2065a0cec0610339067e030819e8103017c040408780be021a05ac093016902ce04980b2833701840cd419980c20662041c05f0105447e04a911e83ef02540fb41f5812a07d20fdc09503f5120e0328482890b0194242447f80ca11fa8acc41122b1450e0229142a29304348a4514f808e453a889c06322254a861999222a53f018411b81b9032d4a763248032866b1b7c19a5213806e03dc92592128feb22cc3fa525581ee484a0dbc061046e06dc0cb407f80c208dc0db807ea48708ac02d837f24851eee04687ba8c17182c0c087ad102a0f72305c60b247349541ee448780ca121a3ddc1e105b648e43dd481590ee205294dc22f0f01211640b8844a2e301148b847b591aa1ed294cd1cd05654a5e08c81a302f54a5604a82410fa14a4e253868ca52308dc074528f830a04da946c279052d1f9e3f382da8f2f017c02280828bc7178c89740cb8f2e032a0e4c04503914a2e2548082a513044c29180e8a50f158c89747d182261ea629280e88f471f44051407f832e006c03f4795914e1e8a1c1c0570196015c3ca88c50f520e0c0bd52858dce1532941c08f243116862d0859b8b3644ba940c82d0ef11db602b80910eda499a93fc7b7105d49f603184a30cfa121293dc40124b9)) (q (ReplayFast.packedGroup 6 0x2544c58f66924b24d401380d7032e07040dd81b527ca249c7928f1512493c96493816d1ed124d601380d7032e067c0da93e31269269639393f2931726947bb82051e4924d649393e5126a262c393835902da036406b809307d60f549f68389134a0ef4805c80910013da639383590e361d1c1ea8389114220027b3cf6920193c560eb8093012a402c78a82071ecd4fce1c4873b27e31dd4469476184e61d829f7c55d0a094f8e04c809527c54f9601380d727ca065a9f6c72706b20f548d249818ee6162a493c02701ae065c4c0892727cb024c04a81b5037608524c0d3e51301211e42388bea7d74cec2c453e98e361cec46493e7910e228437f8652a7cb009c06b904b8382065a7b4cf69040e3c5a4d2c20104063bca4c0c981004e035c0cb80d907d6412c4d253e38af2185c2fe504b83fe3d0606b80cd04d5269604993e31e820f544d24f419e82080c82549a5a7c6024c4d282591e4608140da8f74a7c70254805901d04b20f544d253e186520a0415e53dfa3aa05ea9eec32327a54f6e02680b6a7b31be438285a885130b3c461921707750a1e14382890e314f5e38c8289079d4f56047830d0f314f4e13c82bca4ef1454200847124ee132a9e8c1130ab54b9e20492e6a79f1464200866508e14f36332846ea797047c8fa53c9a6e6139a9e3c23f078a07d29e2c10f047203a29e1c10f047603a29e0c53109094efe2918558a77b0c8418193bb84f60bb29cec23927394ee60179389223205aa953c109254d4ede318912aa76b1954894873aa76715e449c53b18c6219429d7d39701d202541e753ad89da13ac77a53ab8e3648be917911aa7530d0489b53a78dd64e963b888cea6374c6c234479f82861e7c03b53a38222040c77d53a18bc2131291bc2f7013e48dc91f539f8d120b0a9cec32507d54e6e922809ea733220446d5397812e0cac07453958232047c7735393826646fa9c8c7650ef547d602c91f4a71f0bdc9c6c273247d4e2e0298032a71319149c3c7370e314e162de9383847a04b40cf489d8a5222729c0cf5f0b6a3d6a8fcc22323f205fa9bfc23f078a4df619583eaa6f70f148c4435587a60b341e4434d86aa034c1a65379816208729bbc62f0ca54dd62b1858aa6e715e42fb5371824e07d29b7c4410cbd4db63e1887c913b1044240445b91122272228c451003e116a9b4c8c126cb1dc43775361820e02da9acc04d09fa4d2e2058452a677217446d4de390ae221c32887050b1129362b98596949302c4522c1ed043528de224859694471ce42e54a139182227c35a4a098e7206341d449df86ba274617283ce934f17fc2fb498f8c7a1afa4b8c4d50be91f1e3e388da927307b42fb48fb8abe1cea427c85d11a21cea423c8590b15203e464873a900b21f443f88570f8b232c2c586b38df61cea044ca49144602440458089101a212c359934713bd1ace5118089101e1f1c9a18939242e293438d88c3011a02443a287470e86284c4d38a4509aa07b46f140898112201451b408994461f1446488d11102226c42388871196293404486b3142617fc38d8a492676291431388bf269614d437f89df23061074328416582ca165a424c6410c7e00ca402ca230f8a23243e193431272234444087f1149a02243598a130c2e282439285ff1492022c04788050c4e274429a854113be110428480b126be25c23e2ca4d01121acc50986170e7e2822359c0890bfe293438d808d01221d1489885e88113022450987c511921aca3e2c745149a1c6c45046b38112284c3e28745149a1c6c88d898f0e66212438c884f134e0f843af83c90d921ae452286b31132230a427c08d011e0efc37e873a90930234047835706c64d623e2c745149a1c6c04680910ac244c42f544f58b16162409c841d043a142412585350c5502265268a2311f602249b48a45109e1c4c2bc857314121c9427a89df09aa17e436286bf065a1b749b287c5268624e40f380e9014e14142a985d489eb29245268a230122022c2a0933d109213d2427ca4d0e3629245118091011617d42fb84d513be150427a884f10961f2446093430e8e4d829b5c5730be94da63a18a4d0e36024404788c31142226446486b526cf1be439d46b38122023c3595365a67a29329b1d23307e54d864d381ed12714d7e1a082fca6bb485c3e0535b85ca1b029acc3bf134d4d5e0e38216a6ab1d2437b873aa6a7212c437535186ba0f229a7c32d269b09ec177534b8122022c9a3533b8122023c99d53498e76232c44e53478a8213d29a2c75b07954d0e046808b26830964105533fa48221b499ec8cb0e754cee31886b4a67315942f553378e621d7a99ac05b106a48248e79333a41a002c156533181221464441532f8812126c23f532d809a02d21eec3b707b94cae3c3882ea65311ac9408078a64f14bc11a85c10bde188a992c23b02221ea28b4c0590b46237c8b48180a64700ec02c80ef2642235c3d28784a643081c04f531f8c861afa98ec039091a11ac98dd28100ed4c6619292eaa62f010405a46158c2a4c562bc85f4a62708f409681f4a62317bc88f530f82660d740fa44b38216011c259530d833e4c242d985f4914f08bc1bf817a8c6b0b1418a827300ae023c01b925502321de43bd876123c61f948e891cb23de0b6c395837d06fe18d41de81491016159c453530b8cba12bc22a53098b72) (q (ReplayFast.packedGroup 6 0x1940318061004a005c0118a47290e173c73184571c923fb483e81cd0232416c46287a722ce1e1c3bf9255215e39c414b4e639cc6124403290f521ee16dc2d78659258139c617a830711563d22731c65d1dc216dc2d7865b2581371e4768882946f15c451b4dc589aa1afa523c545038e246a50ac37f063647e2433c5450a7a159c02f80651da223f46e280631d1e371c0308e5f0a6e151c24480e101ba01540128a150342071c0e68e4b1cf604641118e630b32175431185df0ae6165c52391f1241a1e4c3cd837d06fe20fc40b8ebf0eba3b5436a86d70d4e18cc15388670ada1d9c262803b1d9a38c427e84e0948f018c032805f148e3a3a731c05f00ca018472f82230232018c74791f5148f0c7418d8ed50eba3afa50ac0650ace017c06e80cf142a09b473d4a15891201942b3805f0bba018472f85452912068c12a8e4b02ce24fa2b4c0b10a11159e29b8545091e122c52a87411192234442b8881148e39c44fd917d0b1e162431485690ace159450a8e6303463b2448d4e639416018402f86171cc53b260d08489044605f43d7883708e23a5e33086a29ce3525c29e854513c6291c245848f09123a5c2e781c71ce2038406e805f1d9252362cb85730c453a5e52385450a7a278c24494890bb615c452a874111a222048dd893f24ae39c622486a4948f151452a87411192215c245848f0a6e151c24480dd019e017c7708eb9291a3b2c9288e53023239c45239489034609b4a394a4780be018c2478e97291a23f403281a10b9e0734505947308ca088c523949f0e5e1a5418d94989ce3122c29b853d0a8a12242ee85d513f606842cc85891ce2159450a54998eba3b0a738c48f00be12242458ecb24a2394ca468ee101ba033c738949d28e549460e385950bb939c611185df023249440be8e710f4e17c441f94991db1527e02f80631d2e01548f8879b06fe205c76186d70eba3b8aa4ec1cd04d9526e2c885d4a933100426253cb84524f2a71ece251c7e388c1018e3c9c4b389471382051ccd389610382011c49525e245848f00be3abc2ca805f00c21514a4a8a5512361d040e888d104962204314549581ba033c0d0826d1ee93ace05092cf028923ce02f808b012223cc71684fd1d65524e8fa88f70b9e23a2a48c05f1d71523e02f8e52a653004c0029328a91b018402f8e649c930194724848f09223e6a724c06500be392c2458e489eeb018402f8f74a90b52144a9416f82e205bc8ee548b891e124486951038ef220b42344ee180ca017c881848f1dc1522648994878a8a246a98ec3fd26391fee3fd8348a90b27dc1518984a907263451082a312ad52065038987054625527bacf591eea3914030805f28ff068c72d4f7580c23d6402f8e769eb33dd40d381a91eb13dd67ba81a51f7551f615987ab030151ee0d39052a8f3018402f8e631cfe068c728547784b6255aa3ac1ed042d51ce02f8e809ec3069c0d48f60a89f513c740547180c601841f08363075d51be032806100be3f7c75881a7209d51b6031806106b60eaaa35c63b0d2546be032805f1d620b1485148678e52219c8d7546981c2033c2ae54678efe20cc2478469000e01daa32c6bb0d7a1a32a31c30f240151863b182aca34b08a411591a4a8bf468c1f9545d85e6516e1b183caa5530c741564853a552214a964c047259151664158840a8af458424054558a621202a29c6430d8d514633e93d2a89f411c1629032a89b102c26f544b8bde46fa91bd1bd05751e2e1db82f70f160774001800f246d1e2e3de91e70fda1e2c16a8005013d51262f081e0a46f0c3491b54478452047c0c0544580b208c43cc54438af6510620c8718a87f17c489e543d862a0acaa1dc22f030150e62668614a4a308a408f820103464942a1bc101010550d612d9433a6c61d02a18c859103950be29686b708321382a16c8c1113e1abaa15c89f10dd50a646488870ca146563a2835903ae4652434c8690415509e2b894258e721c62a11c0430109508621493b0a83f0ec48d6541d8af217d444e85caa837109c32854198852378a2c3c7050b0e1942a0bc4d50a0d503631d940ca697197c029934a89ef230442584f69153213445454158d9618cc357444781620c2221bc437088e00caa09c33d0601504602680b8a81f026404b92d4a3a72224457509fa3a601e2834cfd120d20dfc84f540d8d32197aa05c62f0e3a44baa04c099012a17e2783d4091e1a13ac783540989da13bc7f8540788024772a02c54124b1500e38b8374a8034e6431448b991724ffe42e8588a7fb22849fdc8c90e814fe63a38f64a7ef18c4393912a9ee3024c04a816704353c5e36b88770f313c0e7818f1106fe3c5a7b2c71b0e793c7e04b8f651e3e080c1028f709e3f3d9404980971dda080478f47c58e36236c45f885d0f894f9626085e4a33b026404a8926a03b1cb48ce49998aca162a49ac631059e130435a49278ae617ea492c999124a4f94493802701ae065c0cf80d907d6407449a8946a7eb19b438c501d928e02549f18a1903ae407249ac1b9036624d24ccc925124e0f544cc53f391821dc437453ed913e2032458c8b11181401e460888b0ca13d960498097012a3c4c80382071ec9403644f86b09eef025c7b4c093061203341a94f6791821dc43764f258c62194a144c74705113c561f8898b903a232c3a049358126) (ReplayFast.packedGroup 6 0x3aec3a98eac9b6b019486d805f00ca36d475848f78a36015411885a311ee417607b82c5061e220c8fa8779000601d282dc27324013fe618a91ee9f0b0d044fd4e8580c6017c187830d1d093b3606f80cf06a5394676b84ef1c69392e0f6945a9b6f1ccca384db5891201942478db68f1f416c247905c8b6f16dc7668a330f1e392c51084650e46280c39d88c910ae3944247848d1b6a3e142e7858f13e139463c785b709120384067805f1ca2392c7d1c4890d45392e3c78ecd11f216dc24480e1019e0194031806100be015401280171c963e8c7fc841d24a2165485c8eb71cb617548a685dd08ae166439a8e770342195c2ae8a2d0d2e3ad42a4850f142a1d747564ff99d9a16dc3c78e4b09120384067805f1ff23abc24592c09ff30dcc2db4fa39c96122407080cf00be39467288ecb0916157476e4e518912017c9288eb89c97122407080cf091e392c7fc855d21c9392e2448e4b0b2a219a725c48f0912038406780650aba3b546dac1c71b69125e20e806500c62324467888710724e0424b86970e321b6c1ab8a2d144e22ec29f863113ba112450e478f8b6e392c728848900ca017c2ee81c71d62522c3c74e519ca216dc76681611b69394672885b69cab12243524e5180ca017c1b98eb09c9716dc2ca848900ca49446dbc86721bd16de2448065004a005c2db8a471f4a39247d48db71c8f197422a4db78b6e019402f8e4b1d9a36d476685b700ca017c7258a471f4a28cc2488e491c8e173c2248a031b6e2872723c0651f52392424488669b6f1c9439d88c9118e221c43093d90ca116de24480e1019e16dc24786950b6e1224a348db69c830b144ab4db7891212342478fa29b6b244c03989568b6f3b3402f8e51253216dc51988f9034216646db80631c82018471d8db51c8a122402a94691c9e143c2e791551c7e088c07e8a152932391a2dbc5990b5e16dc02f84891466291c727948f0a1e527ca4b8e9711f23954510549781ba033c02f80fd292d527e030805f1c7603740678223292f09b471f4e5580be09dc6db80631c82018471d8db500aa5264a4b8e5506ae4fd294cc4892532176a13bc05f00c6390406f80cf061e0d4c721427584ee09d43b44e479c8e3952a4bd20d241211c40088405080648641c29496a933199418e920d241211c40088405080648641c2837d292f1ceca44c769118d4a6602f8e452532073471f4e478eba391a94cc06100be38ec1118db700c639047288db51d9a122407080dd00ca015447c8a030c4628cc2ea84650b3e169c23085731442165c39794691c9e523c07e873b1192221c9c087190d2e0d5c3ae88bb1c8e09dc18d837f25314e0620e862d0cae194450e4ecd89120384067805f04163b349c0855d1c9d521e419920922ce4834004817ca7030dcc1058ecd09120384067805f2583157475a526b90ee1b5a8bfc741123942e6031805f1d12494474650858e82125c0b7c83b11a1048e12c894482430c3c02a87930f32518c3b291cf0cce198c090812305561da40b788c70e7624727d3c0e1019e15747cb905c9d9b3e9c1b98ecca0c320fc3e950298c5e1942808c31b24e13fe624480e1019e4944808848d1ff14046032946922013fe62ae90fa9f5712249284fa78416122407080cf1f4e1a562ae8fae8d231a5438686909f4f082c24480e1019e01947d3855d1f493e9e1058489091a51a47d1c5471f3d3e5e06e80cf29393b36105848901c2033c766855d1f253b361058ecd03863e1624480650bba16547add4691da93b3624480611d9a0684a37848d0bba16547a8cfdd034e4132766c20b1ea23b3448e917f0e813d4624485d50b2a0384067848900ca082c78dc55d1dab436c24690d49d9b082c24485cf0f1e123452390d51d67219c8724a47891251a2433c025002e49aa3c7c0e1019e01942ae90da8417082c032856700be3ac4a45848900ca437c2a3c65d0d49082e2b3806500c23b542a38f5b04163fe22a3ca470a8e14f42b388671daa3b340e681a10a6e038406e80651d6639247d38fa91ef6188c2ef82591e360044001811f1eda17c47d184c5108221143be878f1ea2028477b4f1b80ca3dec11180631f0a0154012801700463c6c77b8f971ea201b432e829726164de44904f978bbe088c03180651f0a01543bc87a50f6a229c0ef8f971eda1d742f88fab1f460c749984f5180c601947c28017004601d41628f8b1e93197418382969e37022c01a80a10f121e143be91f7110601d414f817a9d67291c24485470a7a159c4338ecd0baa16140e681a10922037406780650042005c01b81190416418487a8591126e3d4475981ff040202d481484fd0bea07da759c06300ca421401b80df028a1e543bf9255246a42e249bc2071d65082e4338a470912151429e85671daa3b342ea81cd092214d407080dd0c4615cc2cb89e308923c6c49b809b09fa17ec52a893f03a61d0412c88c90f86082a78dc01700464de414b493780ca14142f884d5126e3b867709011040a3ca2770c20704023c6a49bc945126e24ec3a0863128513b560e38ecd948e3afe24485da948f219c2488567091201940308a4703423afc76492511fda069c82d4ec981ba033c1364ebf948e0684433856701ba033c0308ebf04da39c275fc1a9034e4e02738c06500c23efc731c1a51ef5291e2cc88670922159c29e85470912)))) (q (q (ReplayFast.packedGroup 6 0x130c766903e898704840328061049a3efc08c8063205e04e40b78e7101ba008492a830f0ef21f943d288a720ae130c0ff85391e523b849e381f520720ed49c74539824205bc1268065098607fc09c8e7100c640bc92a877923c60c3c1628489019e005c059906300c60194817830520723a5c8f744c380ca01847df8119027239c40319213205d0936090816f006e1224032806300c206a4523824d1d9a130c0628223044a3f2c7fb8fd50922393c92a82c51fda3fec3bc877b23c647444338585028a003c08e82ab134a28ca261c16f024206a4244806500c6018429c90831fee42dc26192548a7305bc09081a901ea00dc244806500c601842488e4f04be1f3c3be87a10ada49547e5907d0a72421a2b6c06500c242bc85d8fd50a73219c08c8585028914de0328063235e41ca261c119035200dc3bc877b0f4a474446281450b32101e2c285d4849b291c0b78121035203d4067806500c2005c0ff8207040209347fb8f4f204e088c05982f52422008406e81f5076a01840328ff700c6420c85b8e8f24aa0b14938877921da1f949e3938d21310936090820703fe05bc0d480f500ca033c031806100aa005c2488e6d080e3f2c7848fed016a13f47668ff51faa3a3c048850d24aa1de41268882880f05bc24880650912018c203907d0a8e421a203c223024204640ff802102de12447368201040e06a407a803700ca015429b8dd71baa3b3479c8e8f24aa0b1445e92710ef21dec1c2837d1e8a1e949e388c51e66023c31a8937110615b42618639080d14de0b781211d9a14dc74780cf002e02d406e802103ee07d41da849100ca13f42f890f50c4a144447c8e3a8a6f3a3c06e8021044607d41da81a901ea019474d8e3b0a6e14e45164e9b811e024484b90b5078a0b1493890ea9d1f0194010830f06360c5485593c7211938ee067801701660bd41118119035203d401b806500aa220c3c991f10ef2481403a9255053638ec91f908c9cdb08040ff81a901ea0194067806300c2015400b8ee120263ecc81180b5044613f48128ecd0122143480c9255061e47aa72ece4f1225393692292549c63037c067834a82df017c03280611cbe0484758816f1f2e39ec1118119034605f48fb87cf091251a476780fd1c9e097c0ff82071c9a38c2727c6250415393602f8065019e005c05982f51c9a38ec74d4e4d81fa017c03280611cbe088c08c81a302fa47dc3e787a7240a018c74780dd0042023c18a827323ea48fc29b83b504be07d41008e6c8d2b081c34a4e3b819e005c18280b2926f023c13987648f9b00ec34ac0ef014116de10387cc8b4b00ec077893682df122407080cf0aba05ba24ac65f0e26165a0b7c05f00ca3b3c0908eb10b6e018472f81cd1cf6125431285a50b3204e424485d5146605bc20e8e3b145a14fc4ee85970e1e1c4c2b986a501c201940318025230a139c35186db0d2d1256032805f0b32048409c848901c20374768820b0c46175451985730e4a165c20e816f8e7605bc24a45b78b323afa2a7c5db0a9315c42cb412181c2033c244855d0a9e0484032805f0a923ac4757848b1d691526090854f0d2a16dc2ff848900ca01840e385489c93019402f8e791cfa122c73d4e3b80ca017c7698ecb09163b726efc48b1d25377671a848b1c5d3706751848b1d4d36d6030805f1cba122c730469580be3924727454f948e1a54248854f00ca436c1b98fa48ed70dfc45e45498bba15242ed46958a9e04842db806521a63e6c523806521e6071c0308fed1d921e3c31281a71225184646787408a9f153c247848d0242122403086111f4e069ca348ff08c2312240328f5a8a9f123c090848901c2033c0328f1b09120484246848f0c22071c2a7461189120484246848f01c2033c2ae8f9f0242123424780e1019e12242db86950b46157487d85ff121e3e8c03280610e6a172c2c986111d66247234ac0e1019e01842ae8ff08c23071c2ec890d06de370c39a858d0ac21c622a7d4691f3d15262c98dc0854f038406785568243122407080cf004a005c7d4812108a616541538549091e155c7d7454980be1224012801708a6165472942a78912009400b8e47024312246da9251024109de031805f1d2603f4739412184ee3ea424485b700c204842d194691eb9048613b85b71f52146c244806300c215242a794691eba3e1c6ef8ddd0462184477d84fd1f5a10047668f8d01220c3c16280f700aa417490681a100d648240908471001e0a9c90c4611891251a427486111d9a3e32308c0ed006a018c7c38055002e008c18787a305ea197414b454f81c2033c34a454980be51a472742778b6e3ea428d8db50912018402f848f1c76168c7d5844904ee1894308427780be3934224827700c238ec11884e9091201542a4854f01fa18468aa8e3e8a9f1dac2a745498a921842726c08b0122388c27e8e4c8c23017c13b80611c7608c402a86110f353eae7d4848f00be39547294fa99f5601947d484890a8d3eae7d58db49f230b3c88a4eb38ee61d026e1c06500c21c4c38685ca9b831cc42e54db5948e019402f8db50b2a39147c8848f1f2536d62448eb30b6e36d4244805f091e39148a68e7701fa189402f914d1cee018472d85a30462009400b845309d223cc28d8dc08c2321e43084dc180be018472d8dc31b82018c74480550bba28cc0d09499142a) (ReplayFast.packedGroup 6 0x117c0a282a70a1e14d40e6806300be082c13b8e731d22393c04882a51d9a3a1a152c05f00c6073473982230342046401082a502fa47d48fb83111d0a1f3c745825f03fe08049e38e68854b017c03181cd1ce6168c74a806300be0fb43aa8e8a841705bc090838508be0a940a282a70a1e07340d0811900aa082c2cc85cf092e088c07e8e4f11f228cc50a91f5061e3c5224bc48910ce51ca105c16f02420e1422f8145054e16dc24b820b0a8a168c5054497854a12241c281cd08be05bca3985d50b22017c6de8dbf140628cc23285a70b3e1cec510872f092d16de090816f070a117c0a282a70912393c50185a70baa16dc0b78121070a117c1528145054e393c5198535083a27748c293b5143918e62ae8e7c88a74e6431542a7948e0a9a203c5df0c450a9e0e6805f1cfa0a9c7668ea6854f088c02f8ed70a2a02440318e930342046402a80fb061e11848f885a306fe3b6c3aa8ec0828b0a9422f8385039a0684090811902de04e424480e1019e018c02f8025002e0a9c203845309be16142e786391d2639f41118ecd1d4e051418780fb1c6a02d410b85f11db6146c2d194928c7305bc31c89dd13b6168c10546398a7a16de29f8a2c828b00ec2ef81191cfa088c10381450f3a1e943da824d03be3b6c2f88e6e880f3b3415284fd09120a9c22f8385039a017c203808b1c6a389c72788f8880f0a9427e8489054e117c1c281cd034205bc090813901ba017c01085b71cfa39d4713947301fe101c11882291cfe399c2f8821d03ed101e01d805f00c639cc18781190912015420391d10c7116de15284fd09d21224153845f070a07340d08121023205bc06e806300be015401082230b6e38d47148e2b0a1e03f4727830f08c21f2c2d1825f1c6e07fc71285f103ed16de111845f0342048408c816f00c6017c02a803b040e03bc3e685b70f0e393c2038e93061e3a9a153c4f9054d1e3e2e585d488c3088c07d91f4854b291c15244078f4e11843c942a580be117c766816f1b820e140e68e4907da0a9428e850f0a363b7c4558ec0854b017c22f8ecd02de37041c281cd1c920fb41528ddd0f1e0c3c07d82230342048406e80cf00aa008400b84070916393c75e88d704be07fc10080b31cd60bd40fa93c7076a3a64139923f0fda4f5246bc2230232017c02a87cf0f9647dc047808d11ae3a6473588fd86ee4dfa203c1cd1c920fb43c7830f01f6088c0d081190912017c02a8ec71d820ff401f88fd0f2624dc74e840700be00840ff8201278e39ba47ec8fd068a23b2203c11923ea220c2cc879d080d0a960b7845f0f1e017c7668dc1061e0e140e68e4901f6088c0d0812102320154045803b040e1f2c12f8e4f07da3b1c76083fd134a220c152879d084a05124d2c05f0a3a146c76f88ab8eba3b6a3e5c7cf0f9647dc441846188c205f23c7c06300be377c746445f948e117a203c4070289117e0b7848f091a04841c281cd03421224031878f1156117c845854720fd117e02a89a5091e117c86183071c61269611180f502324954162830f0ef21df43d291e3118a1194230933288bf088c07a848d091e046402a845f1d9a42c492a82c5061e1de43be88ed241a1e9423088c488bf03d4244848f006e046402a8025002e18e432e879d0f2a3b3422a87a50efe13f403a9255217e024422f48ab8912123424780370232018c4558f4b1e5e3d4c31c87950efe3b3492a8f3c9157123c24681190912018c4d2908b115641fa4d2c207011603d401b811900aa269403a92b708bf088c07a80370232235c462829f0536117c23091dc934b081c01b811924951e3e244848d091e0464032878f134a4192455c0ed006e009400b80230cba18e422a82970f4213a417a8789115526960319031006e18e43ca8ecd0efe495482148f38b061c623f2c3f90c56159e4408820870b0e140908139292914de0d08ec8870b05bc090848900c2017c00b80230fca396c08c8a471d6a122c28794911d5e0e1411885a30ace3a8429b803b1e9238b229bc05f0fca12240908a471d6a05bc2458eaf1b8e1e9c8e889a52922219c02f80611cb6046429b456780be018472d80631d12009400b830f01fe47d4a4988f309d2114a1c2c7e500be05bc5238eb509163abca4880631d1201940308eb70ace0e144c683a50eba1d6c75d83ab0cca1c5434b8a20870b28cc02f8eb700c2396c0318e8900ca0dfc1c28ead0e7623243ae875b110e3aec3328a2127021a5a6e3c7e500be05bc5238eb509163abca48812100c2396c08c80631d1201944538ead049a3adc2b38a330eba1d6c75d866514421a5c38a93810756222c4c688cf070a1cea4d2c7e500be291c75a812100c204e40e88e5d1ced0a9601d808b0232088c34a80ef0f121e148fb876711060a940bd498ba3ee05f23f2c16f091e12240328a471daa151c872463589f2155a29bc585028a07fc137424d8462168c0be416f82de18d40328489024201847ef81a528d2436c07c806320e6015412690dd0462144476690a30a6e0c3c92a8dc70ef1093631a8065091209340308fdf28d2436c03190730bfe082c51987e513160f4c1bf83a51319262e125898b07ed1f960b780650c6a1224a3490db0bfe082c0318e4120e518e64338585029118d67cb824c8a9f07342a791548adb0ddc1d9453986820fe2261d0f709224402126c065049a)) (q (ReplayFast.packedGroup 6 0x18049639110a86f150429e8cf6a863150429e8d10a85b083c8bb54218d261a3c298847ea7ff074c2f553eb8fe620741f883f907a6092c1e4821d059a026c17e53d986821fcc40e910f06020b3404d83c9043a0f4c12583f4a79b092c10b53c786c60f841e553c586c60f841e453bf8e8a484a9cfc8a12737206c1fc53998d921baa638c7230e4e31c29c7c72f0f994e3620584e490cb21944365381832e172a9b1d1e109794d260ae85daa6771cdc999c6470e314c8631c83c8a62f0f3c1e5832b05dd4c461b19426a61702749a053098e6a1c62976cab50b9e35b2971c57300a6013c2cb52c1867a44da5f1c56b17c51dbe3b7873aa5334a649d852a98852508494cd3ff11194a3e2b292718ac6358a928c5a323e9492e2159154a49310a42c4524591122072910c05308ad484e2b29154a3f310ac6f151ef820602ca8f5cef70b463bf285cd0b91119474e3178723225546be29a8452a31b09641fc51878e6e0eaa8bfc823247545a62f98718a2ab1c7c9f5514d81360c02896c72b21eb1c7439e50f3809602e2876c417288143ae89182fea1bb012c05a50bf84b2103a3e4c7c9104609641e783c903a60f4c9a083f501360cdc18450b990ba163a85ac4190c9942c61e983f0a15716040f985f68b0f1cec464888710ae161c2c45099a676163a84bc7350d194236208852909c1421e3a18631210b457432950838e8618c4a16507f882e04d48b084e6a0fb466c9ba50738e621c6282bc25904a62aa2821c7350d2d40e627385210a11054e0a9928e94bf096452f48fb91f618a20b2c44b02c940c61ea8f1aa04f04844ec5025a3320efa811c0e5032d4066392873ca02700b401782f301ce139a803c10d01053ffe27a87409fef00b48df4ff5888215a22a9c55301d13fc62bd80329fdb492439d4fe9883a14d42b44fdf84c203a27e6c41909cd3f2e1f08fca89eb23244688857110213d27e5c7330ebd39a6397863b0d2d284e42e888c8d6b284c37986f50d6a50ac2f54a139186284c8cb8e689f671cbc34b4fab8e464d24a0a4fa9888250327d3c3a91f4708f409681f69f3704442ae47c783a60f2a106c7c704193e3631790069f0f01743d14f5da14a40f431290a69eb709645934f4d80660dac7a5c57d0e313d262be819314453d166f188c89e7b03fc932487ba32e21ea79cd27b07e9157e2af8740909f213c9ba4f33885245f2797d43126e93ca612c8f1ba6c6446a78ac05923f1284e3a18a129e1b09642294f0986420d4a494c121125126ee09089ba9dbf1c7475e4edb84b2082276bc72526793b4625a8ed09dab0a0419482f29da312843484ecf89461a5c34e4ec181c607d275fc23504d53af63a1863114251e2e188878a9d77014c9854ead848a4c223f3c22b0fcd3a9e07c94669d4708c48b443dd862e0f723b6c0f90ed9130e29a84c2926f016c49b4ea1845a512274ec51d27993a6e08993be9d330c949e24e9780764c8274ac0f325c50b5618b82d491cf146447348e58a2a2392470c31911c1237e02e88de91bb06a446e48d9806a236271bc2831c6d244e0298912898b143426245578396155a749c32722813a46198939e9d1f042c91049dd84822772152c67105493a360ad941e9d170104a1b4e8584824c42738c6b9231939be194912c9cdb138c27085730816165a133c1bb04cd39ae3328dd49cd31c142f54e6783da17e2730c1ed0bee1c5c1e74e5d8a5e16d49974e558a82189a3b9c7730e7d393e0f688aa9c9b09e415d4e49a2460bf2723c363074d390637c86b49c770c8c160483190620004006931a9c6f0e3415f4e3584f20afa716c883001a11a2715c6ef274a1d02714c0f71ba9389e38b83aa9c4b475403b4ddf86ba0f2a6eec3fd08d9375e296832d0d761b926ead32928c1371e139943c9b83185c9b94dbd88564ec2261c48f098536ee39b863b0d1936e608583529b6b0f3c1819176948f35642158d368b6f3d3476580350b6d280e8e986ea93bb04d4a2549a582024c5a489c3030cba235e13d8296915715cc2fb486784824dc23e6c719081a1f2e32380328f0f102496244c587fe13ac26246958cea515231cc281230d16de076939b00e9155e08492ec892f192426986be88bf043c1364385806e03dc03a42a58e1a1c4c8de827786460af2105c10b25d905be391862f28521cea0a2c66525510486030805f028a0e140b7812104163e5c72b420b89120384067855d091e01847cb8fc0824301840a2816f024212240318277006e123c0d482a509d2082ca348fcd1e1a3b3434a8e4d1fad082e152848901c2033c2ae81a901ea123c030806300aa082c7e684fd1d9a3ff47eb80910a2a0c3c92a8779110608941138fe90eaa3ffa152c489091e018407080cf004a005c2ab820b1c8e400213bc05f028a01846dc8dbb148e398472793fd1465082e0308db5091a123c7f841458416051409084890bb6177409c854884170514090841d041609dc0d1891d210a051409082770346088c08c8489006e176c2ee85990b0a05f43d391d1029109de09081450416117c13b82a50abe45fa22fcf9707090a9e2b28588854b18ac489427789120384067805f034a18e2105c1450242082c0d18e5c841705bc1c28145041609dc2248f97091e3954a39427782de0e142478f97002e122401284550cba51ca105c4890bb905160b78121070a) (q (ReplayFast.packedGroup 6 0x2dec54a896b8e3a45fa37ac331246d084e22682128c831d0c46d444d83da0d748bb4213a7b6084c22694c921623572226c2130dea11346bc8bff1b12362c1a08bf50dee1c0439d933d09ea1fcc8a6444d84261d1422694d5180d113622687450426535460c444d8e8a084c38f844d1b6e48bc4c8444d8e8a084c37a835d294211343209177051e074ca56933f29fe53545f94213a7b625ac109896d1a92351c5f289ef13d60ed45bd874329f9084e4b586f527b627c4a778be71a9e35341ae91770cba084c5be496d92d61bd49ed896c94231dc440f496d86ba5284226936513fe1904a778d5f22ee0a3c32e81d3295a53fc6a094bf297649047d4853510de356427f889f097e50524b5c6f512da25ac37a8a1129de2fe46be8d7b06ba45dc32e8b8f042753e43a085351196142410993d892d74dbc4b58c01180653bc32e8b3129f214d42a284ff17a612fc7d48fab17f94dbe38f8743114222b45fa8d8d0682445c37585450d9633e47d48d8697eb1c7c9fe496d8e861bd45fa94d512da302460594ef06ba45dc32e81d329e62cca5fad4dd0dea0d74a50844d17ea53bc8bb8023004a25ec0e994b7267e04844b4896329964dba5fad4dd0aca1bd41ae8bf5004625ec6db931703a604847ff933f12c6084c4b485d12a0f0ecc1ba4bf5a9ba1bd41ae94a1089a19048bb835d03a607a45fa8c1b226a2ce4a7f834529462fdc43794bb0ee215143758bdb0d963ea460a4bf583d2074c1ae933f0cba44d4a7f8bf5165e53cea7c87410a6a232427f886b29e54cfe392933ea9bb1d0ca6ac71f0dea22844618749115a23248cb87f706ba4efc20e91770e82074c99c84bf09fe141c29a809b222e0c0419e8bb298e30cf488646f598e2533c37a871b27b653546bc8d4b1a523d9445088c30e921c9c45691970fee537463154fd8e362284456881b06823d9491d93690dd644dc39382250a2603f43679238a897074c8bb4e418aca3902638c6f50e364f6ca6a950918e253245f595071a2d31c66388d230a8253e45c94c718e8a1c6c1ae8295294248bc45f944b13224cf4320872518e253f462a55098e364f6c6c48d5b0e8a48bca258c76aa0f0d04a80c54126d153e61a28e2aa9ab1bd49b2c74321631c6c9fe46f58dea4f6ca678da11816353c38f83411142230c40d919729aa074c8588dde8deb1bd46c587430dea4f6c6938c031a9236342a0871f2a011bd637a9364a91f22d431353658e8a4f6c6ae8c190e3e523c89b9505224d1bd69ed936517de4d94a7c874506ba4f6c68d8341098245dc0e986b5059a4d441e983f1226e206c37a886b22414d96a7c835d2a0e2f842a08b3922ee0d149b255078e3e53e43a283410e921fdc89b910f2a0b0f4ca81c2cd26a14d960e994d126ca21baa80c34126d153e69ed94f91abd53fe2bd9072a9f31d1469e8c1b17660cf4a7c51c1897e47029d2d3a50ddd53f639a91390e3153ee2bd91349ecf0d047b354f98e3e230c89b919707a653c4a6852c7a58e17928bfc25b22fe1d22271c52b09c553de24882caa9eb15ec38c54f3897e4ce2a78c1d31bbd53be1ae917703d20a54a5086410cbe10ec89a54eda3a220baa75c341116153a68cb85e6916b220445a518b8ad618048c546ed8a821bb2a73c3410dd54d5e0e69356a9cb14ac27054e38a6a17fc31350978c76425a9e6c1d32799538619882baa9bf0634a384e4189824484436886f267a227c720544b8e8a4f1c0e988db10e2535c2ff944b28d1425e23d9096a9bb301c2b293c7278a074c16693390bce36742ff83411f960bf436484ed0dd9536e12d83f890b7109429e858909e6212c42d54d983a60852a6bc5650bcd535669694c11afa44846cf54d3842e086c08180b6a9a3159489054cf8e8a1d0c6bc54cd8df645529c3c63b270d1906320863f29594ece30b93b2a9971c5432083c9295a1d546e154c98e8a1d0c6a24c458e4e1c8c622444d803e02b42269038a98f0cfc9b454c5867e0beaa61c33d07e153066be85651a9d4fbe0498099019a036c9f7490b8242242aa5fcce71abe35246a08545297552f6a4c83c8a96f52dca5654a1812a00a498b545b822246da94dc31b06fe069407b929aa7b7516c227843d08920d740b3837525f20a3ca508f97295946860ae91a127b6086aa5dd2410c024b1aa2dc35d02ce0dd42cb92f90aea15dc2b9828f052a45dc019916128b60ecc83f80cf1f2e174c2ae821d230a02daa5cc6330d961ac29a4d3490b2d52de06f82eea96b524c1e594b38472085a1e6c3cb079a025ca4c54b1812a025c1e654af8ae241caa56d499006652ae0f49316a9534f1c0f493c728e207940cc54a781aa188aa52c6011ae5528e601924117ed528697c821d042e4f6c0f480cf0065527e6c586011ae152661b4836b00654be604a92f8a92f09b410c549581ce03541a75023a2da138c81185caa927085c10d810304d9524689092411a41523e6d983411831522e3a287431b1551ce3a2874318b54d564699354a07340e4283545b86c60f8439993c707920794a3982ef28b60a1aa39c3e106c60f24a3880e7065a3f2c2dc8622989f1c943938c4ea8e30d8c1f0873326420ebaa34c3631f960f843999467879239c438c544b8e2e3f2c1f083c9065a512aa30c8c3232e4482a2dc71707c209ec1e4544b8e2e51269a683c8a8830da43208718a87b) (ReplayFast.packedGroup 6 0x1d02607cb3f17cd301621c859697ff15c42cb85cd17f3014c22a8031052d2f9e5bd858702ce302c6cf950917411f3639a87cc977b18443294a998b9e2a625bdc58716f645dc0e98be70e8a4cfc5de8e8d0b9e1c744f8922f18a92fce54c83b297cf2dec0b3917703da2ef47468be717fe2e4c62d911b0d670cf43594be78b9e4edc5eec7250e4e31325deca991777059ca834bb7a762130444291970bd121962b5886496f745dc0f6948b03a61c744f88d8b1832230c5d8919722fe490455d85cf1ae12a66a3894a90ae216e4a344a1f83420eca50dc7f1103527ae2bd864526111aa621590b91b7919062bd93888b0f1404320858704262e641098c051b221d0c50f8a1b076a53f46c945878c82140410986a913d6084c606858707c21ccc9e393c51d1a4c840e981ed03ca0b345fd8e4117762f722c3c35d177a446c464886b089a2fec2c38bf10e6245dc0e994d70bfe303c54c8bbd2236234c41183d3166a0d14a7c862507ed27ae32082130a021aa438d821313d61134a56922f18d63a345bd49eb8e36084c3a18be707c21ccc9e393c51d1a074c0f682cd0e7a27ac37c86fb176d2f9e38d874311821fd49178c6d221e54149d44bbb86e609ec177829701a602b4136821c95334d449a7875e8d5335443a186a91a861c6c4478c431d1a2a62447c71b27b11aa638d81ed278e48bc62146418a02084c6aa8213182236ac3a18d950e3e19044508871103611346c185650b0e35b4398888f1bbe4d440e982cd2672535c5db86a91ece36b2447c3d310db44dc19e8ba88b0f0d74a2592408a032f9c43685010b0e4ecc398888f180e2fe42b28bf317760f849e393c503a60b3461f4bf390da14042c393b3299e1c9c87a488f97ce161c9d98501299e1cc438e8c391bbe074c4478d790aca236c4508871115a179c2ff875f0d92539c6ce488f8c624d44166871d111e35ec2b28bf2987f44c49fd4c39a766533c1e9871d29e52f9e2808be71a9621b461c9351059a3534447c341111e0bea61cc3d307c231043938d4d17eb0d043b7486d8b0e4ecc28094cf0e6235f4a60886d1b3e18c438e8bf39bbe4d440e982cd176f190446188711132179c89486b090db14042c393b307a6302ca67871d27523682280c5870a022edc4364611911618425dbcbf512db1bdc9f4496b93021d02436d3b312d6377c9a8896d03a6300c60c934f266e17fca6b94b710d925b64b59351059a377c0e993b3291625b46d993b30e3a19044618871113252fc36493370bfe535c6c6496da766522c9a882cd0e3a23043fa910e92d725ac60d93b312d6300c2b28c1925522f6c4b685d114dd25b64b583e10342096c59c835d068a0d341d98375285a40f24b5c3d32766522c38e9087226e0cf45d846b391964faa280cc4f0b0e4ecca6482130a020f84a6f93c7278a074c166896b12da1c7432088a1294221c446486c9266e17fc35985e6967f2fcc3a04501967e2edc9a882cd2766532438e8d89188e30fc75e84c118721404624513190d6226c2f394bf225317fc364875e967f2cfc5dbcbeb27ee2eda59fc3d32766532438e8d89226e0cf459f4d898e3a4ecca64922e989f161c9d994c917de1c7446087f52a1a0f4c9a882cd221e357a5f9d1291e49161e2268587299e2fcc2eb8e8d189e43d25f9c44d0b0e533c38e8c0b1b422284460881b0fea14e412585d702b62e8410e87058136504a2c3c44d06ba2fcc2eb8e8d22ee074c38285872916544c89885652922527ca6b470586ba175c0ad917703a6489c746844d04261c141e9935104f60a5c02587c5839a08722c3cd890e3a1c9c3e28587085651cc3a2922ea8e7348c9ecc743245d2fce226835d2a1e175c746815b22ee074ca518bf31b1351cca884bf386ba45dc0e9871d223623244438d892a2a4cfc5f94d89a236232c91793d91b1154567928bfea947522ca8991312946535c99c9241293e14046b951318e3a44c2a89c71d210e362aa88c71d27f92196396817510c9535612d94d48f8b1cec46488570b161c043e2550f842611341ae85d71d1a45dc0e9870507a64d4413d8297003e02b402990388e0b532438e950f2a221c9c407888710d644ac79287051a8a34fc30085e690cb1804432551198924ea45db550f97de54369d48d5e99b310ac2148cd890cb21942f35353a6a613caa85c07305954c861b193211c8d280e1a28a031e4952ae01694aaaa130cf4a5b93eaa9e744dc9d4833d173d53be056821ca9bb150422952c78c024b1a7b3c3411ece18941fc4501897e0d0438e87490fee0c0404d910f1182222c9d886ab083a14047b354db8682536aa6ac8a1103614e2a65c625219952fe31886b0911f223c79253d7a7ae4c5a8aec74322ba4ec2447c7f7111d28461a0911714220fc2a5bc8891e492fce7928bf296d745fc5b54d898e8a1d0c6c454ad8e8a1d0c6c045018a6a1402a50ca99201b2304318900c92d753244b55415868a305a9edc6330e561b2c9b7c2a30cd106ce0d981b9042d4cf61518df490cb21942d5514d8a56188a5f4c52d21da139a2a9c5510aa5249e0f6892695331d145f48b7f22fe2a626a3c40d08a92f962b58b7d8e5a44ba5bdcba522fe2aca4f5c71f13d52a5697b848693e31c7484349ef88560a9c509865493d72a8c5c8917f17f52646215929892d735445f58a9b12d62e024b6cd4317ca))))) (q (q (q (ReplayFast.packedGroup 6 0x114aaa2c061079a04b40194e29861e38a2a41c2e905ba084a8fdc235012a04448fd547b846a07d2942c0ff2509498e02b9262a8f346f415f53f78cfa4b9a3d4c10d00be091c3d453458a2a100423452b584624ad28e4c1a9034e3d5a822d045207e168c7dc50c78c7a1b027e1c0f700f13dfe321935a9ebf0184a3c8fc31efe069c7af4fc3834a06a47e150bd8e221c3c0f6934512713f8e4c389830ba2241a2b7c1190ade16aa75bcfe328f63ada857c1d72481428e07c862a94670d641c34a2d891a43ea513c73100ca01842bc86170b9528860d281a31d01255e07b80f507ed1b4636889569303260439d4a1d838e0eca4e5c5a31d4d26361ac83d5070d23e61a28fd88da31b443648a2d2a8628ca368c06300ca1b447348a1d145a28cc513954513191b465198a2d14421c8c39d88cf0ee21f8409089cb019e037c1a9834511f20b1c0908345218e0194030805f00aa0a849fb90a31d4a3f5485e84b51f2e12bc36890b7207e42bc07c8223034e00e48e453f78cca1baa863c06500c6431c85d866520dd289e5168345019e037c1a9864f00c60ddc9fb8a272a92520c34e906eaa93019403186431f655516032806300c21cdcaa286970e2a0ebc1e987412a8f234c4119228aa8b1b24aa1c741068a4e9aaa0c443281954fe3449078aa7b0ec41ba43dd84560f72a54c1a3295154ee05885069d37128c74d4e9781de3a5a9dcc0312771178e3a285e28c17016430555398e3a500250ac05b142947c602c91f0a34b08848d2548780b2521a903c665279e481c15854a9844652a2a9bc491007201da98dc7d70efe01d400282ac9d4f069c753848f22ce2314008800326354f2e04693caaa6b01148d455338e3a22829f3c71d27cd45ee028917b02d554c6129919aa74b4e9439d552f868a44daa96c111244554ae91d8b46a337159409f858b233646caa94c3272785549e12c8628aa4b011c04255238d8239bc34b5497812a024ca4b552181260264283551f812a02642fd551d913a4bcc27f551b86ca44a2a8cc3d507e151fea4c8033029e07a42be947eaa2f040405b55158c7e10f432f550981a2098ca84478b81e21e2aa89c1a903463962343c6870e31055ea4c8156aa1f15cc2bb91be82af44640ab8032aa1b08d48df54f5806607a41e6547f830e04da943c73929e9213614a92868433087410c815510994e261ad93889eb30b3c17d4e459eb239dca3f8e448f9b15c43e654ab887a15d42cb4f4b84f652aa42dc7351e95213604a803289e714f442d84f30e0221327fbcff705d9525e06680d7292d54268df8218a96b0264a5a51b182b646c2a82c247079553f60f48155043553ee06680d9069553ce0aa81eb043531560f58c54a84b15e4a1254e986420c9c36054df847a06628ecc0e323b1533e13d82f0a9970d741ba54c9847a04b40cb54b7847e46faa5ac40b006552ae07382eca95304640be54a386560bcaa50c6ab05ad527e20b84dea923018412181311fe2067aa39c3ab074e090c0cc5127867a1c7c893542ba85651c689494faa8d30cbc15e54618a5e1202a25c1e3042e08dc09b542d8b464f2aa15c35b28494fae26884fe9ebb3d741f694caa7b316040f5934f276f53942fd534f8bea17dc27081eb22c149c628092711a914cee0f385f682af055c0f48137042e06eca5a5287a26a43c494353218e6e0d9438c52a9a1e21c62943c15506e91ac644c86b0a45f102487851b984b648ea8bfc3ab226304c438c51298e723d2a890c155006543c61af836100650d961b290f0871f0e3c38c50f58b7e16cc38c50f186ce00ca867d06b0b463f1a761d0ad1d860b1483d50c59d4a168c72c50a79fb2168c85d50878242254283cc3310579417602d905c9a9b3534a4950778a7a18aa833cfe320ee429c75b90cf0ed6414a130c1e704c2085a811ceb921520b1483c4fdf8e7215f41b387189ecf431487883ed20cd3af682a8eb91fca4344854876b20f1393e10e821b04c246fa720c7392371382605885049b4732cc88a8c5e906301744184d93832a288a094c12902561c626c4c0d501ca09b26bdc2631fbd353611d82168fcf09cc3f34d439c124da262ac5810bed313e1938352989b1514a1b8cd0988715945f84c418e6a1a3a4b1c12112c530fe204848297e718c43574a39885628e25bec63116f92fc6a7488c297c70f940f283ca947310a466d473d8aca2f8a2c3c72d250d14062b2856b1a810d56a15912084270d742c3850104260d546c887431b2a1c6c0b3837517e648bc7468c6086ab140410983550b0e2fc46c094ad1b561c6c51d8a3906ba059ca55917703a64cfc6b485710b2e014c3e68da30e461cf25f8c57303da393c2fd852b02ce30fa54cc5cb10e711ec2ee46b3867a2e421aac35d06a9113638d901886ab161c1aa8a991d1a52a21aac44d0b0e0d5438d87430a02084c0b3837522ee074c43986b3267e2fc445088c11712206c3fa833d24762f76180824b01360872359c16706ea21cc5fd8bdd0e761acc5c848738b9e0eca437d467266d0d56280821306ba161c0b3917703da360c0e9837518222ea45f9833d0b9e35b4920886f10e61fd441182fb06aa0fc2280c35d0a01138e2719022987f165c10d84fd1cd930e63a19460981f1cd438c87cb8c8a1f2a5f3d33b00652dee0f683ca8a032f9c5bd8c0f180e14040b38b9d0d66) (ReplayFast.packedGroup 6 0x20f433093e127a63bb419793d51de608bc77282bf2c1b0e54778483d891e20f2b05c52b2b4d06260c483a8ac1355dcb03c3911de1127e20083ff1dee3bd424f95d4a0b7023c82d560586ee17be77684b9a6fe3b9a1cec053043e089c112822304423bf47798ee51dce14942dc8061012a04b431193830eb617bc1ce915b097156e615891f323c60004adc5149a2923bfab01c2c51dfe388cb0091491df5580677f937b1c4657fe9fa8ef0abfb199428e92090faa11ac0098144abf7073c778537b81fe0c74162848f1cd51ea628a850f1df23bec04c87a889f313e477a509f8be245b21e0c30f00b648043cc87f904e209cc43b82f51dda1b4c9bd91890d4e0f0498b4ebb8002002c84f48a38cea3bfa41ec50f2bf6228c41e920910a211ac94283fb07fa13a475d8ef4abf70c4c373850f0dad3aee75d8efeabf33a3c77855f7a7c23bb2afac24325634ac4901c1c11de13a3e10f8e8f1dd24a7c0dc812d033a3b9c1168f4f8b723bf2747c2211dce0704a644a4f8eba3c0225cc40d006512ce77f8e8f091212cc77a84a909723bdc7a7866507fa480c5274e8f821657cc0434a4f89663bd4085808f063a016c33288e10a3a0ff41bb807f1dd23bc474781bd1de6021c24484b908d6293c77d55f3837a3bc2af8c66507fa147423853f5839e45ba339c67327e957be24e8694abdb029410e4caf8e8632baaf5d1ad2bd3013c0b555e78b7616c438c555d8b921c62657c7450e8e32ba7d6d3ad1f3d13beaae8fad09de3beaaaec4f109d63be2429c0f910a65572af2c1a702fd578e298953f0d1200c424355e1948e369aa29c08f28a511660298458aabb13acaae4183830604daaefc1f11bbd57768fa9487002211a2798c3cf047e0f2271ccf3f1e6238e2532ca6504b6094c5624a6594ca096452c4f899f1e394c1628f88abb704cc0fa55d9891e122c76555d7839e021aaeac04701054c262b893089e77027479d55d382b64be2ae8c35907aa0a224d5c7470e8626aa229c74308a5573e2a0862a9e6b0b3c78fc341211125e62b2813f0b15250e0498095042a250c4bc8f1e9e270b3c04c8093012e025404e8f351e2613040eb89aaab9b1124a9049a38e8a1d1c4d155cb8126025c1845453862e47c2841c71d2105423e16786cb211d402604c809728a53d6638887150d191ac67ac82cf0d621fba790cf731e42081480454078a2a501aae4c74704b24e7a7b6d3ef0882548278ec2051e393b867708f6ca55b165422b527fa41211aa527c8372b2d26be04b80952559237e46f927f1d4125e64bc8a4f059e26ba915c72f0c8648aaae3c89d25e61412ad4c63b2b514cce3979332aa2700bc2bf94bd8bf6544c2fa43cd879a0b84a5e43cd806607cc1e655c58872134428355c3812e026496848b18e3622c2ae0d4cb009e56c2adfcab10a822a4aadec5f122a1225e3ba8896a46748cc8da55bb80260ab2adcc77900e956de07c9536ab6b09ecaa550438e6e0eba620cc41208611ec35255b38c861b02ad8c2e505d60a5a9b7c72b26dd56be32195ad8db61b02ad5c3d5122b1d1c89b484f8e4a213a308c915155229945588b3f155e0d1448a8aa90cc2184432a86530df21cec46787e10ee20b2c16386eb0dde03e4a9b831d0a261de441e86d8ab5355dc34b55a7882e17b427355a5825200ca433c5fb10ce17d2ad0c28705dd4afe6f1880e87371c6434b91bd073548ae36d868c803b007495f4a978d4a43ea1cdc32f07360aea024c049017129fe2da9158922b29945588aaf122a18ec3978741119e1f843b88345058e1bac14c922a922b29fc36889150d32568454b95a38aea15dc89a55a18b0a177253fcab114ca2abc31d874111a6208c3978719068a0d6c1ae8a712a3229faa8dd51b006554a629995289ccf1354733550584825412acfc72f0db61a3a519c2a31465397e02b8e5eab3b2cb41a28bec9cbf016402e8e5eab37015c07b830d0195054e2b9836303e6054aa8bc7250c024602a2cc3ff098e516421840418082545a9b0c04b26c14f962b593e4a2d345a41e74f11840e0804788559989a2106a80bc08f011a405a735c51d1cd5565e11280fd0f35565619682f2a44b1cac151898ca20f148c2425089a22a0f54912500f8e3e2282793d08921fe19948834f199e3208141008f269e333c64103900e9edb3db477b4f639ec63baa7b6cf7b04063db27b1cf6304063dba798c2c51e61564e162931aab230b0415e83972379563e34986f50d19563614382ecab1708fc1e29302ab131e840a65587850e4622ac2c6710e31560e01a8076ab0304c40cf557f83ea55e600d9578aafb0d641de5513848207d28e4c2450339390e8e495131c853d3e289851d1e9d55ee5498d2102ea30f2abcc02f08a912de08684b694bb2c4412d8a5caaef0a0419482baaaeb393402280d323c155ce1918352aae3524c11b8216a9bf04b4a6f556f821209b2ab6c5290822121aab5c00d00264802a72c40b29c955a628f86d8aacf13542fd5565824a066aab1c33105815586121819caabf1804314555d8a1a1532aadd0f1006605441ba55598e3a4fa437c86f72109555e0b391acaaab1c4c2fb85fb08325392aa9c52b09bd55462678506aa9f13742fa554d8c62222c32947c186b24d041ea87c1242e0ef2aa5c05329694c5630b9314a33346642f3500d8e3a4032aa4c74704aa)) (q (ReplayFast.packedGroup 6 0x394150965d090222741fd84091df23bd404893ad0072483441584311dfe193c35242a180e23bac18d82a905423bccb0491d50fb159ae77a9667a5ce3bfab2ec0871dee151e2528efe810f58cc77d80711dd6016c10f850f2cba3b94121823d048a08dc7798ee71dfa3ba418d808d0c4a03f490680cb110648244098851010e388c247854b0a8e599c780966b0cc23bfc2578ef5007213bc9318dd7054659a2b35c46b07fa3bfc2578ef4accf58cc77d80871c46123c0388eeb00b6597477282371dd203f4287823d1dce023410f82431de60c6c906877d2412066c3328077000e11aa2a3c0711dd6597477282431de60c6c10f823d1dce0234b198efb046e3ba407e805b010e388c247850f241a4824b33846b07fa3bfc2a38ef4accf19843518efeacc300e477a4087acba3b94add81bf010d4b4e24592d2acbb58cc77d850f00e23bac10f965d1dd203f4b3085a31dfa091c1208ef31dce4e5418d837f011a47c40d081a72cc7388cadd808781a2021ab30d6331df65974774850f01fa3a9caebce2301a23bfc25d95d71de15976b198efb0a1e01c47758557046a08ec11c8e231dce3bf477980f90b46238ab2dc51b1dee147c28b8f011df2104434a56339dfe03940689664ac2312842ae51d5a3aa01eab04c23904863ba40d38ee4aa7f0a1c17952db8c861aec347525b85e6139c1da92daa49b03ec07b8a639dd2155c71147d98472090c11f8ee92cb63b92038d53f2bfe01c21efd6071de50e0e33e82bc80e3496c7808ee51c46066c1ef8ee904723bcc11d8efd046a3b9c038924d1e02147c18f838301ee1f62038cee904723bcc11a8ee700e2039407180dd01ae372c6e6828305023bb41e883b714c635ec1068ac087bf0f7c780925b84f249321efce23034e03d410f96712cc6496c000800323e20c4c18c965d1dde0f7c776525b834e01c4b3180f5043e496c03a800927bd496e0cd805700e2087c07a966324b647b4773831f047e3bcaaf9d5f323c101c60388ee52a7f038c77883951c9901c607191c506ee57fc71180710336069c0398f011dd208d411d827927a64e5477e953f0cc23bdc95a85a30a361ebc41b846eab7712ec77f434f8a3a3c02038c0e327a63bfc7118057043e034407186610cee19f433d8f011dee14740388ee5048608f411b8ef31dce3ba418f808d01ea4c743c987991dea481443b86d72b760aecabb82711dda0b5417a833f069e3bbaaddc0dd01ae0adc1cf818f271501c677f86771e0219f477b851d1c4647140388efd048e08ecb2e8ee880e33bdc2d18f010cc2087c1bb817f0f5e20dcb36847100e2003400891f1063e0c64b048ef2a49b038c923d6330579066e0cd92471dd1066e77f81a101c6069c7728ef1249a3bac1ca82c103360aec33d85b32379493607281a12ce23bfc0d38ee52cc23bdc07a821f00ae090c779831f047a3b9c046920d0faa482492695bb0b32176c24484af2c2211aaaddce9d08e201ccadd5661894a16f42ed524d8cc219949268ef6a48f59c477f805701c608dc11a823b04723b947738efd1de659ac7759667248e03dc07c96611ddd491e18f808d043e03943cd88e3102e16642d186d71dee198492356718a3a147c28985191dee3bf477d8ef9094229fa3ecc7d91ddd59ae0d38ee900b20344071966b01ee59be1a98eeeacdb168c237566b84723bcc18f823b1dfa147c11a8ee7011a087c07180cb0f36204c40b8eff2cce1b5c33082c127c20ddcb34c3dd1dd9599e07280d101c6450477786e71df6599625a855cacc70ddc8e25661a5d63beab2fc00d1dda11c433093e0acbb3bfc71180f51de6038c13c8e4d28a24f4c77b87370cee3c0418f851d07063b9c120875eacb7486c7734383823e023410f80e3070559661bb82ba87bf48b41ef93bcacaf19f477f56558a62121ab29c243033d5826b048eecaca30c4418f8eef1e02044c2939272ac9f0ec4916564d834205ec11181cd1dd1066e15d802d0335592e778839524594a4608792909e2f198478b8efb06523bb41918eef06623c0402c830b01ce034c9ea962710ee482436c86ab1dfe3be433e8ef708de11c424483fd09f313e42ac4f1786523bb404783231dde0cc47808059061603fc28986e71e2d49ae1db81e0875b3c04373851301fe198418580e70b3211ec1d68ee500b208bcb248eeb06523bb493593d4ac9308bc02c837f28fa483490c87d5001e0acaa3ec009001651f2b23c32f2c023baa1d6c47d07595916047827328c60b143cb8e22ac870c2c19183251dd63bcc139837f288f0acc3d594469e7b1b9c79e56419e02147428f85191dee3bf477c95b30c2e45b2b1fd1651dfd0e8611182251dca0e84779563d8b4658ee3ae8efca26304bc89856398342069cb1bc1971dc958d62cc85a32c29444eb0391132c6719dc77f56318b8a3bf2b17d61f1df512a62548efeac5b1a9c179562b801e0ab2affd5ff1dfd58a602f810b01d1589e0478317241949e618783151dde49e47765625a746588e287850d0a263bdc77c8f01114655b2b10d2c52c3f128c77f561d8376493a9c5c40d2715586e77883951dc958663738a4e808f122c77a80470912585eafd8084ac2b067c77247a98a361ea477e56138472117ab08c3fd1de9583e07c80788aaf155c77f514f891e122c711914f1de920f6b008eeb04f203fc43b851d00ba) (q (ReplayFast.packedGroup 6 0x4b4773822b07a60f7c775812f017e045c0108027005a01c4780839901d60a840748efb0a4614942908ef71dfa3be433285e104ce2294421956911ca100e35391291dd9099e1508efb0a4a3bf42908ef90bc203048f3887503be183c0ff825704ce3ba21cccf01025a3b9c11583df1dd6016c04680bf1b96373493c92c50f3248348e79209073216640c385bd1dee1994af88e9d08e23bd42448013080a100c90082b307020de4a9287691c46231c039873b156d0e660968ee7011a02fc11583df1dd6016c962879b108a1e6443b91cf005e0e6477e87eb0cca3bdc77f956d0906579477c849d1df617842628ef48fd70f4c1ef8eeb025e04b405f802d00e255a435391291dda371c1bb87eb03390e66962802f25d23bdc7788399038247221ccc3df1dd6199402d812d1dce023405f822b0f32473c1e98131025e006c01683770732371c8f987191dda580ca2e8eef0c7a56c49de52c5825e04b428f851d0a323bf477b8ef922e655b293cc72f24f11fae0968ee704560f4c1ef8eeb00b6023409780bf022e00bc01691291dda09cc1db87eb05aa0b6c77882f50d5606f477c8e23248e032c82d91e7058a078477785df292a139a93ccf01025a3b9c11583d307be3bac02d808d026204bc05f8117005e00b438c864322523bb413983b70fd60b6c3558ef9248e032c8f381e10bbe455c3af5247825e04b40178021004e01c4285851f0a2614742708efd1df63bdc2a9917325891fae04680bf022e1fac90291e70f26078428e85190bbe3bdc8b68ef8a2530f2c17943dfac1a0f7a345c6830d161c6243cc4cb0fb30ed4b1647bf8ce23bfa343c02d05791836017802d1d221a2435b8367225259521efc02d057502fe05f830b005a0aec05f860d1e020c7c1ef4047891e011c711460d817e0c2c0169246818b1a0434340bf805e006c01080271dd60c6c18783151de63bbc77680bf29320f140628db4819319cc77f40c59dd60c6c779831d1e0258ec77583151dda0c7478086bb1df21a9c18d8ef3017e0f1477383b5061e3bbc01387d900423a6477492791df6032406281170c4a178475087bf108a21e426584c90c1a10049d689cb8b324cbc77b40bf9dd60c3c7778071004e0c2c3ec96291c460c6c77980211d323ba493c8efb062a3bb418e8f01019202fc017802d05e61ae41f5836722521d74b1986db1dfa04c4b2a8ee513963bda3ecceeb063a3c0418a8eed061e3bbc185802d0dba1f6293cc31d1e0201c42939278ac671d6435c8718ac1321d430953c98a5a1adc9e455fb84663a3c1c98ef2abef13a489e4283abee0a0c14295e6abef00c4af7c5470905579625192c4abc71a7477f5447863a168c3329446abaf144c28e85191df63bdc77c8099119955ce7748eef29433bc41c8927f87da3bca152c22f00b20a840d3927f054a1de43be882d0f4a57940bd8599001200449118f012bc63bdc28788b32c4e1984afb42a5854254dc77a840d00ee12242478ef71dfe0a9433e95e7090549fe117805905420004003800302f61ebc8fb93dd106e19844598ef70d123c04911c513063e483290dcef3044a3ba40878ef3045e3b941128ee900e206e41364fc3858a3f0a336cef51dee0ff4287805d0132122415080710a5619b4780921b1dd2488c02f810b2c5249cc93a83251dd63bb47798665044a49fcb135223813214ac3368f0124363ba477b8ef50912388c91186610cca4f74775522387fa143c02e82a1263a11ac0d081a7106e3bc477285b92c964724a6f8eeb07263b9c18e8ef3011a565a90dcef70a1e3bd415080710aae043c71192731dd6199498e91d5834209b2336c52b1dee3bd429a8071064e58a425e866d22823ba2336c0710a560c9cb148e230a1e0a848ea8661263a06840d38ee500c216e492791c9003600bc098866d2641475601c83fd0a1e01741508dd70eba3bb4779808f044a0c5c90687930efa54dc0d081a71dca4f749278eeb022e24da749c2a10a6a3be4277850d0a9538961998db899a30c9c9114a638376485218cc6ab0db1091e18c94a0847755cc775421fa90e11a20cdd6571dd5062e3ae8ef2810f473c6e34071abae062c24496331df60a840438ef700e23bac07284911dea3bfc973932f1cba198433a85990b7a3bf47808ee52cb6066c18e964927963bcc11f8ee6831758cc77d82a1010e3bdc0388eeb0316144c288850d1e023bf477c8245048e090411d84111dca3bcc7738ee906fe087c71181a72436459c77f877f2bde54dc77a421fac663bec0c5850d1df2144477e80871dee129c53f418b8316388cafd96630317062c77496331df60a840388eeb043e023400080091dce08f411f8ee51de6069c71288a6843f3bfc0438ef7043e3c0433a84a50d45087eb198efb0542021c77b80711dd6016c10f80e503360c74906877d2a6e01dc77a80030812127423f859923ea28562de8ee4831758cc77d82a1031601c4775821f0aae08dc11a82391c463b9477393951de6023418d837f0f2247c4162819b1dde3a4c78042a181f203f4531418b8cc2021c77b82a11c4612a40c5482b84f61f6618182ee8317155c77480871dee58cc77d80711dd603940688481090a227400f84090826166477c8503010202449d681a103163b9450a8ef3047e091c77385fd1dfa178466842a18cc2021c77b96331df601c4775805b043e) (ReplayFast.packedGroup 6 0x3a641978f011c463bbc77582c504ce3bdc735937b0912157477d4081825a3b9c098812f005e02041dc8ef7030a08b477e82678b8a127a0c2c027004201c404080e908063ba49d183811e024a4477786e70a26061407582671de60f7c775812d1dce02342cd83c088070ee477b84031df20e0478083df005e172428f8513258a491c77e8efb0c861714af2959e8b9304b477382210b36100c77c83811e020614013802100e2020407480eb07be3bac02d808d017e045c017802d01961e648f3887720b61b6477686a724b5166e1dc8ef708063be433085bd2ad90ee62018ef907023c040c28027004201c404080e901d6099c77983df1dd6016c0968ee7011a04c405f802f0cca14742cd8ee904421e641dc88772392168635386d888070e047808185004e0084038808101d203ac1338ef307be3bac02d812d1dce023405f8117005a14642018ef70cca166c774822101961e641dc905b23ce21dc77e8eed1d421f6436c459b81d6155c9d1914f1cd6388a201c081026204bc0178403093f121c39787190cde3bfa201c3811e021464013802100e2020407480eb07be3bac02d812d1dce023409780bf0b3245cc77e822d0bc2582406543b9811a47cc1bb95f487030614013802100e2020407480eb04ce3bcc1ef8eeb00b604b4773808d026204bc05f8117005e00b43ac875d0e323bf411683811df2145c2f080cb0f36479c43a88451d42184c1da859907720bcc776905b0cc21b921dcc6a70c86132cb2a84011ded06160408131025e00bc77f81851dee12948b24185804e0084038808101d203ac1338ef307be3bac02d812d1dce023405f8117005e061478086652c06147477796291d32044c7118ee91df6088477880cb0f321db496f91e710ee3be41da81e10bbe1b6435384e6830b020477f82671de60614776812f026219ccb1986e4830b00bc096812f02620204013802100e203a41ef8eeb1dfe19cc3eb80eb04ce3bcc02d8ee7011a02fc08b87590e321d7477e822d01961e6c8f38875108a061477c83818d6e47220c2c22d1b96373420085e11d42132c1dc86ad0b42184a040c2671de60f7c775805b025a3b9c046812f017e045c00d80271b96373406a850b080606147768381093e3bdc2e48f01254214cc2968efb1dfa3be411680470802032c90691e724123a8404093450772198c333859a8b93580c7778ef1079e4b7a24fc38107be3bac20181851dda09cc28580d504ce3bcc02d812d1dce023405f81170a5e14a42988efd1df23c0411685e10d561e6c3dd8845076a239c24f8e23058a3bc496f8eee87030f7c7758403030a3bb40968ee70262172477b852f0a5214c477e85fd1df23c0411685e10d560e045c945c98b923bec1ef8eeb0806061477682730a16016c0968ee7011a02fc08b8dcb1b9a178c78085330a5a3bf477c822d008e032c906920123ce482433186671d424d141dc859a8bc709cc285812d1dce02fc00d81450cca1f6c82d8837045a020477e84010a563be22e4c403030a3bb428580d504ce3bcc1ef8eeb025a3b9c05f80270a464a842928ef71e023bf4332822d20b5100e03882a11df6100c71180f5080b298c774440385420f768a48efa830b099c77981851de20e4c74741858a1603541ef8eeb00b604b4773808d017e006c0658799241a1e6c8f391cf241221141bc8f01030a14a42908ef71df619940408013028a580cb3740818a16035423588b30912388c0df8080830b04b4773808d017e142c1ef8eeb00b6032c8f3879b108a0de4780920d241203541338ef3022e006c0168ef907020bcc1da8ea11dfa14bc2928ef71df61994200926708d6388c24495f5030a02021c0cef91e02142c04680bf00b61e6c422920d24121e6443b86a7131e0e042f08efd0a5e149477b8efb0cca1004369846b0a7e131a1c0c50b005e006c26584c908020ffc2748ef71dea115424e8efe86f3142c08b802d0a6214cc2968ef71dfa3be42f08ea1080221e2133c3df1dd6016c0968ee7011a04bc05f8117005a0f4c1158267073210148f383790a1614c4299852d0f363bdc77e8ef9108a17847508401076e100c265437984ce04c409780c9080a479c1338399025a3b9c11583d307be3bac098812f022e00bc01687d70b920de477c88a52252455c77685df24d50de601782670b920e640968ee704560f7c775812f02621f5c202881323ce0f4c08b802d1b961f9c8948eed0eae0edc1ee871903c20e041bc862d0bc51f9e02d86a70eae1c6435c87e68b93099c1cc812d1dce023405f822b07be3bac02d802f025e04c43eb879b108a10148f383d3022e00b477e92791df2178475083b71dda44a435c86a70e32132c2008ef70b92595293ccee7114a47262fb84e6914b016c35386bb0fcf1f9c77647d78fae3bf428d85171dee3be43f5d655279255723ebc4c51dee1fac28a8ef8898b1714b2a440584ce0e640968ee704560f7c775805b011a04c409780bf005e032c2628efd080a143c2868ef71df2171497e956c880b00bc097813104ce04b4773822b011a02fc1ef8eeb00b60e640658027004201c428580e9098a3bf43eb83d3005a3bec3e8810d1dde388c16284051dee145477c87eb0cc23fe477686bb22511fae372860f8d6e1d5c38c44c58a22146c77b8405a5fa58bca2a43998042009c03880eb054203a42938efa84cf)))) (q (q (ReplayFast.packedGroup 6 0x3bfc33786750e323c0409a8ee7011a1e6443b86d90d4e36d21c0c431097219fc3428531017e493406086610336388c162905b1dda01bc772819d06fe3bcc2548377005e006c0108027005a01c41f5937f1e9a3b9c23f808d070112e605f924d018210c4330819b1c460b1482d8eed00de3b940ce837f1de612a41bb8f011dfe166c1e0808d0971166e21886790cde3c040ce8377005e006c0108027005a01c43738efb2bca3d341f544a9864a0cac7778eed249a0b1482d43b9acae10c20cdc4a90036585a060c0c12bfe388a060c50b086206741bb806f1dca00bc00d8021004e00b4038819b0182069cb388ee91e023a44342867f1dd60dfc779833301d20fac7a69624833710c40ce806f1dca3bfc33e86751dd63c041bf82c50a263bcc77793191df503061dc80c1018e142c218866100de3b9405f8117005e01ec244847f0b3205f48b3931b03350ee6285819d00de3b942cd8efb0a1a144c2888ef91e023bf41dc8eeb0b8f0dfc0c5459b805e142c08b80c700de3b943bc87a502fa1664b0f847e8a9b3bcc9cb8eec8a3f01bc7728021004e01c496b81131de649cc1bf8eea898b00e415088530a9a3be4274943e886300bc2188547090110c60ce837700de3b9405f81170a1614bc29485231dfa3be477d823101220a847788431093f287c8fa44318a463bec150806f1dca0164285852f1dfa08c405f85291df202444418779033a00bc2cc81750906126c2538ef52a6e388a0cec06f1dca02fc08b802f033a142c29785290a463bf477c8efb0462024415092190b3257bc0ce852f1dfa01bc772850b0462148c77d82a1022e02fc2948ef9012248642cc91f1034211e42ed419d8036151c2188efb033a401c711419d833a3bbc2188efb005e151c23f857d0b3212040378ee5022e01c42da8efd046206048b3849f096706840d392151dd1127e926866100de3b9405f95931dd61a2c34481331e023b9c28f93ca833b10c477d802f0a8e120423f8021004e01c40ce811319a249d4b204431805e151c23f843108c716d477e4431854200bc2a384810cc211fc2be859900de3b9405f81170462144490c808d28fa3b9c77581330d150ee6037802d0a2614447808efd1d2218341b3909f2b4e04da03cc3b900f110161628fc307730014155419d80de3b9402c80bf022e00bc1dc8323064a0c847758ef31dda08bc047819d241a0a8477d961f08fe12042cc866128760f463d58dc6877301bc77280bf022e00bc010802700e203a4b1480eb021e388c77481a7044605ec8f89167011a00043bf8ee700ee04cc09a840284cf0c8c0169658833b47dc3ea81812556371a0c2d21901930ddc15f40818f7a1fb43dc87d504e60dfc16a833d055501be05f8117005e04b409781311dce0234040818500de3c041938333065a0cc47778ef31dda3bac92683b700b603240ce8ef7098a3bf43f58ef91d42145c8ef419d9de20704040806f1e020cc47758267065a3bb400d80d3064e3bbc1dc91cb06ee01c40ce808100de3c041988eeb065a3bb413980bf00360c9c7778eff00b604b477383331de60edc926812f030a02340988117005a0f440f087bd23ce1fb406582d50a360bd477e82970b8e4b321e8c01b0102034c0378f0106623bac1938eef07720cb477682671de209cc05f82ad07a2388c02d924d030a04b4773808d0bbe10143bd87930a2a143c2318ef91df63f0c89d9660880b177c040806f1e020ccc096832d1dce3bcc77683b70036034c1988eeb1de209cc05f8eff07a2388c073802f005a481441482d505b60bd4353829709ce193c32e8ef91dea1004260848d007210c21e8c1bd23c10ee616295f31c45099e040806f1e020cc4775805b025a3b9c1998ef3065a3bb41db8273064e3bbc926818501ce023405f8117005e1f4c3ea92050f6e483416d81e10a2a1a9c1dc40c980de3c04098812f019101be0c28081025a3b9c0468131025e02fc1338eef06420c8c7768eeb093e01bc2598e231dfe0f448b18ef687a33bac02d80710a3a1e4c15080f5080a3bea037c49f0fa602041338eef06463bac02d812d1dce0c9477983211dda0edc139812f07a2061404680bf258a1e4c2cd8ef70cca05142598ef11c4603d40378ee903722a0a2cdc08104ce3bbc0968325025e1b24073802f090e45cc99b449f825a3b9c04082671dde0c9477983211dda0edc1918eeb04e6061407380bf022e00bc90287b705b6078435386ab0773177c2738ef884cf099c775802d025e04c477f8ef1072a0afc33d958484cf0204069801b04ce0b14b018e231dee235477f4267a49a02041338efd0a3e0ee471183dd1dee034c254879687bb58041ee43b9830a016c0968ee7011a02fc90692090f32473c03883b91dee19940a291f3002600141bb847123da16640d0819c877306140968ee7011a02fc04080e7026204bc01783b908071224b1f43b98f22498c33080392cd5099e01782670a26147477d8ef70b8a5882133c05b249a0614040812d1dce0234098812f017e00bc3cc91cf04ce3bcc1dc8e230aae0f7e1f68ee8877306140968ee7011a02fc04080e7005e01c41dc8ef70cca47cc1bb92b087731714243847f0cc20e06244879084cf039c1958eed04e605141338ef6830b020407380d3025a3b9c098812f017e00bc0108027017a08b4110822b1dfa3ba477991530aae) (q (ReplayFast.packedGroup 6 0x2ec77582310b46016405f82672432589cb2f426781023b9c09a924d1dde0c8cac886610339077605d8eeb04ce3bbc926837700de3b9411880c11dee168c01682bf1e2e0aea05dc06f1dca07741bf80bb1de507760ee8eef01823bdc13b8f010cca0e640378ee50462168c05f8117033a51f490c40bb81763ba40ee8eef01823bdc13b8f010cca0e640408ee700de3b9405f811706ee3bc49bf8eed011e0e0407a8db91c450e0611885a3093d02ee0ee8eef01823bdc13b8f010cca0e640378ee50462168c0408ee7017e01c41c0808f017651f4776964906ee3bcc1e283ea8703077477780c11dee09dc780866507020e660608ef700de3b9408b8321064a3bb4779837f07a24ad21c0c06f1dca0e04150819d1df60dfc98c8ef28703030477b81dd1dde01bc77282310b4602fc08b807123ea068422f427783ba3bbc0378ee50462030477b85a301023b9c05f811700e20c9c1cc820b23ea486413b81a106ee0dfc7748ef3021e0fac0f4826484170204773802f005a023c0488eed04163be213bc1dd1dde0c9c1cc806f1dca08c40608ef70b4602fc08b91f52432069c1bf8e231c4a3bca0eec06f1dca08c40608ef70b4602fc08b801b249a077471185571dd20e04780827723ea0f760d083b9ab76021213bc02d011e02447768ef904ee1aecaca4381a49a01bc772823101823bdc2d180bf06f31994b0180c884ef020477383c524fd0776926806f1dca08c40608ef70b46020477380bf005e00b416280c90cca3c040ee808f01223bb477c832d041714b435d82f303e6139a0eec06f1dca02fc1188ef101823bdc2d1811723ea48640d0856c81934cd4ab584708103032404041459c464fd477f40c9828a3c040648eeb00de3b94114808d01823bdc05f81170042009c0388327073207740749629021e044c7118ee91df6069c287942d23e2171c77e41dd828a3c040378ee5045202340608ef700b202fc285852d0a66149c3cd8ef91dfa3bec41b84010b46011c234408180de3b940648eeb01020dfc77981450ea63c02040ceef0102032477580c11dee01bc7728021004e01c40ee8ef30416142c28787a901d24e8c71188bd1dd1082e77781dd1de649340a28f0100de3b94114808d01823bdc05f81172c7a48620eec081249a051478080c91dd601bc7728229011a030477b8059017e00b4038820b0f26238c1dc81dd0f6e20fc2cc85a31dda0ed477e837905e61a9c35d8ef90802101c265420b81823bdc0378ee50042009c038850b0a1e03a477d810d2746388c3b58ee8810349340a28f0101923bac0378ee50452030477b80bf022e00bc0738333065a3bcc776837f076e02041dc81e10a2a177c77c86df09cd05160648eeb00de3b9411480c11dee02fc332851d028a082c777924d07ba09dc711837f09523bca105c14501ce030477b80c91dd619940378ee50452045c0388321064a3bb477982732c860edc1bf94470b32238477e87d30f6e101c0f0414581823bdc0648eeb0cca01bc77281170042009c038820b028a03ac150819d01d23bec1bf85250a423bcc77e8ef924d2237a0a2c0c11dee14740648eeb0cca01bc7728229011a016405f87990f36473c41b827707023bbcb0183dd028a388c009800508e205d48f6438180de3b940648eeb04ee0dfc77980c11dee147411480bf011a01643cd88370f3221dc3c987b70416199408b802f00e20fac1da86d903c21a9c2ef8db91c460d4c97580d51df6139c9338ef884ef030477b851d00de3b9411480bf011a01643cd88370f32473c0648eeb0cca045c8f891f30566580c0098eef08d6122403991431c45082e0608ef70a3a0324775866500de074c7728229011a016405f81171b9637341bb8367026e15840ce87990f3647c490c91f3239e20dc2d396030566004c13a846b0fba542a0cec0c11dee01bc77281170042009c03880eb054203a477d85250a423bf47518ef8819300b40ce80c9249a09dc77740c9833a082c016838106520cbc1918eed1de63bbc06483b887030674343420b81823bdc0108027005a01c428e851b0a1e3c0477e8efb066254b43e8957305850676016819d065e581c15d419d833a0a849268efb1dde0c8c975419d8cc23bcc77f86710cee06740608ef71e0214740378ee50452023402c80bf022e00bc00d8021004e00b403887990f3647c490c8815106e06842cc85a31dfa0e042018eef0fa248c41058efb2642388c88c92670bb23be4257866c880701bc77286611de63bfc33b8f010ce2067402c80c11dee147411480bf011a1e6443b83b91dda07741da85a11da907760378ee5011a08a408b80bf23e2068402c87930f6e0fb40ee8ee903fe09a21dcc06f1dca02341148117017e47c40d080590f261edc96c81ff07da09a47744381865259a20cec0c11dee3c0428e806f1dca08a40468059017e045c017802d06ee099c777924d057655dc3c9879901ce3bb43db8877076e07842ef86c109ce0c6477c419b826604d434540c18336388c2188661033a0ddc0378ee5017e00bc010802707723bac1bf8ef3018202f41188223045205c477e8ee91dce14bc099813526fe3a647768eef04e60b1415691e30ef2100c03d40c180de3b940ce83b91dd60dfc779819b1c460304218866106ee016405f802f00360084013807109520e0477788cd1df60fac150872f2932) (ReplayFast.packedGroup 6 0x3bec0148f1528a64e5404a9295119a47aa014c113064601c428595d724e600a478041dd834e586a0cecead1df9062e778818586ee0e541c88397071a3b941528ef2828b0ddc0cb40c1858a0c3c92680570cc23aec44185131dfe19d478040bf838206640cb85b30b7e0e3a040c0c1021a388c05f8eef1dfe3bc40a281851dd60b14187924d0316198433a8ef7096a1a940408dd5091a197477a4081804e020477e806925e23b920c5d2ff1dfd061606986772ae60b02060c0c11dfd051608880c18a4e599205fc32725d502f601380710b3202ee0dd8198811319f414182bc810f46fc77340818a363bdc251965a80df044c66840699dd2388c03780691d9a3bba037c02900e201bc19387d08053009c01480190056026477c8eff0a2a3bdc33a84a328ad01a603180691dd501be7748eef0eba49fa034c76b0315009e01780c11dee02047738133026a009c285851d0a3614547808efd1df217c430784e6804f0204773806f1dca02fc08b8021004e01c405d8efd00d2021c0448f01041614cc07480bd1df64e8c94a810d1dd23bbc71181a708c102f60a280bd1dd105160608ef7229e022478080bb1dfa05142ab8e2300de3b9405f805900d2021c0ce820b04ee4aea0a2c0891e02061477580bb1dfa008401380bd1dd2155ca948e23058a3bba05ec08701123c0410580bb1dfa067403480c11dee01bc77280bf022e006c1118ea723ea0f74711408981763bf4043819d00d2020477380c11dee01bc77280bf022e006c010802700e2022477792951df602f477482231d4e388cb14810b0a56478477c81a1012247d205ec08701124504777408981823bdc0c28eeb0cca02ec77e8087033a01a40378ee5017e008401396030192088c7748557264a388c9bd8efa810f01a40c28eeb01823bdc0378ee5017e022404381451e021994b248ef3064a0cac7778eed2c06591c7fc8efb0fb620dc9e795f11df244ec77a408781ce01a40c28eeb01763bf40608ef700de3b9408b80bd0542493477d8eef0a3e0c9c19081811e023bb43d68665010d051603481851dd601bc77280bf022e0ccc1968ef31dda08bc1bf9282811301a40c28eeb01763bf40408ee700de3b9405f81170be23be40488089028a3c041998ef3045e49b20a2c08901023b9c05d8efd0be23be42ef8069030a3bac0608ef700de3b9405f86652c9249dc77986ab06563bb2044c0e700d202ec77e806f1dca045c05e82a1249a3bec777851f064e0c840c08f011dda1e9c41f82c280d3061477580bb1dfa030477b80710b3201a4150924d033a3bec77780e70a3e0c9c19086231e023bb43328dc720c20b0a034c0c11dee01bc7728599030a3bac05d8efd01023b9c08b8021004e01a4111822f02f23ba477985570eba388c0ee8f011df219942008089264a3bec9bd88b31dde20cc9e191671b125934778408981a6039c8a881eb1d7d01a60c28eeb01823bdc0348ef301120c9419583331dde3bb4780808f04e61994b0194628113051410580891e0105160378ee5030a3bac1338ef106ee01a477980c11dee02ec77e80811dce016405f80710f26481414e838105360514777937f07d63bb41da923f05ea0d320a2c2c502890e060c28eeb01023b9c05f905b26fe3bb214ec665149d099e0348ef301763bf41c08a4e80d3030477b806f1dca06147758059017e045c1bf826707023c04105920d0f2647c43be87d503420e8c23284671dfe01a403c839880d306840c28eeb00de3b9402c811700360a743b280690772388a1d1c06f1dca02fc08b91f10342016490687d52412061477580c11dee47cc15980131dfe11ac0398399a2de388a1c0c267030a3bac05d8efd01023b9c0608ef700de3b9402c80bf022e00843328089241a47c48f992090faa0684b0182b31dde004c94a846b1df6123c8b88e228113030477b81851dd6199436480bb1dfa0204773802f011e02440448eed1df214ac2f884e70d7a3eca133c1851dd602ec77e80811dce030477b802f01ce099c04780911dda3be419685f109ce3c0435e86651f660222133c2671dde034c0c28eeb00de3b9402c80bf022e006c90691f10faa06841c08f01065a3bb48e582c523c2388a1c0c0c11dee02fc33296030561099e0c28eeb01823bdc0378ee500b202fc19383211e023bb4332808f239a371a0c2c267030a02ec77e83291dda0cc4780808f017e0c8c777924d00de3b9402c832f1de608bc3cd88450586039c03892b31e2d061605d8efd04ce0ca477683311e02023c05f83231dde49340378ee500b20cbc779822f0f36211416180e7022e00b403892b303090b0e0408ee701823bdc2ef85f111ca3be213bc22f0315099e0408ee7026a00bc00d8021004e00b415d82bd0f7e4c820eec52b2b790676010802700e203ac15080e90a4a3bea05dc02d01763bac0ee832f2cb202ec77581dd065e01bc772823101823bdc2d180811dce04d409980bf022e00b495a87af106e067490c808f012200347768ef908e20f143308ed505861af41d18718833b00b40ce41dd81763bac0168ef303ba099c9268eef064606760ce86610579099e779826701823bdc08b806f1dca077495a87af106e47dc05d8eeb0462168c0408ee70266016405f802d2432589c0068eed08e20ca433082c30e660ea2133c0c11dee045c0378ee503ba4ad43d7883723ee))) (q (ReplayFast.packedGroup 6 0x11c77b8e5d0b6a3bd40448efb0942228c9e04089abfe388c01c80c7008e3bdc11d80291dd60b1428684912c1e3be43bc80c12ad9011e0138071008e031c04483190b3206169018198808f009c0388379008e0ddc0c28ee5033e065c2dc81bb04163bf20c2c37900e2088c774949d1de105c61bb802700e206840b89636808f0de40238efb2bfe388c11d924d00523bac18782c5050602047808dd5091a3bd477f838f02e6481c77c8521070105ce0d0802700e216640b98184871f00a477580471df60a0caff8e2304760b1418782b123c61de43ed883706f249346ea848d1dea1224013807100ea001c1ce84711dd2166405d8ee504624a8c77e437980523bac0238efb050608ec18795ff1c460b14926802700e2022418c8599033e06641bb81a12b710a0e332828286330de428a851b1df20c6477e4379808e3bec11d80291dd60c3c926837905050c660238efb0a4a57fc71183190912123427c4319808e3bec11d80291dd60c3caff8e23058a493473582828113011c77d8089050702047804089abfe388c11d80291dd63b940238efb061e0b149268e6b0a3a0de424485a3228e3bf2023c45d047600a4775830f2bfe388c162924d00e24dec023848f0a1e3c040448eed012e0cb407480611dca0a0c47682b580ae220c906926325761de43ea800500f605d41554283845e0ad4779408980523bacaff8e2304760b149bd8f0108ba011c0448ef306660a0c15a8ee525ca0254773822d2c750ad6118963a850700a47758273011e143caff8e23091e08ec18782c5249a015c01380711106483495d87790faa166403d82ab034205d40c2408980523bac139808f0a1e57fc711848f04760c3c162924d00ae009c03880891106483495d87790faa166403d82ab03420dfc0c2c1991dc9022628795ff1c46123c11d80291dd60c3c162924d004e01c41178ee501120aac3ed91e30ef23f0c03d8007034206642cc92f4811308bc1c74029847657fc711808906160cc478082b51df6144c37381851dee20f401486610dad00a677f80290d45061601482b51df602241948eed06623c0407395ff1c463bfc9fb867d1dea22741418ef88053022413c80d900c6009c77f8ef1094a3bdc01483190cf60a82014cef52bfe388c7788eff01120ca4776832f1de60ad477d807107fa061471a8029293a3ba20c2d5ff1c46015c01380710cc219c445980bf2412061477242b5856a12d477f4317ac3e3bda15aceff056a3bdc33e927d25e6105471a92871c6e3bc215ac317056a1974350431980c6009c77882791c6a0e5c1504317856a38d4aff8e2301120ca4776832f1de600a4774854f1de10ad604483311e020ca4776808f065e3bcc18580e701b2018c11d867b0ce20ad418c8ef907023bd41fe831686333c04776808f08020c5e330851d249a57fc7118057004e01c477882a11dea12342359209017e48341178ee485430db49c5408980c608ec92695ff1c46015c03880891df647f477c809105423bdc28a84011dfe02047788f0127a647a47268395071a0e5c18986610ce23bcc7728719045e4834904846b08e21224246859929363bd2150c0891df6018c038852301d200ac77f867d09464bca13bc1bb032d091e1d18ef081133bfc11d95ff1c46022477b850f27a6198433b8f0106261b9c41e86d684773bbc77f823b048e3bac1918088848f0c5c77d8eef04760194038824704ee144c2868f011df20c9c04c80e884ef3bbc13b8c4f1e0109de777827707423bb418a83171df60a84aff8e2300ae0ee4047920d0faa371c1bb82471de208ec032802700e20c6477c809901d20c94779837f20963b9218cceef04ee0e847768315062e3bec15095ff1c46015c1dc808f0f36205c18c43b99de23bbc90d832506a5091e1d08eed04e60c54aff8e231de20c5c77d82a11dde08ec02b80e70a1614bc29485311dfa3be47808247074757ec1188ee4848f023c3cc87ed24a6091a1d0cf091ddd0c5e18b8eee87330a4c3524381895a18d211dc23b062f3bfc18b966484770c5c11d83811dd90e3e1bb95f91dc908ee1c78ef91dee3bec11d82772bfe388c933882f240a09cc18a876d189e3bc4780921b048e0c94929438f9dee3bec28795ff1c46123c150831704ee015c0138071013249cc77583811dda0d4c6278ef1064a3c04779921b2c4e48243ea846f11c216641bb837f2c290e060388ecd24e90c5e07383528587123cb07429d8a6a1244277885307fe583c3658779104a131a13bc2771dd6198477f8c4f1e02199477b8547113a0a7477d8e9b0932141a14ecf0905390a96b1c8ee8853b0a8477f8c4f1e0209dc77586651dee19842a3889d1df21464048831d2bfe388c776827305063bd420492e709065184a4a8efd05ea091c3f6944514290a0e35585350a3200e424884ef28b2193c34f42778cc24f72133c1a1032d05168de82bc817b16f477b40798a1e122c94b40479dee3bac187805d0542142c06a802700e25804780852d0a663be477e80910802011c05e8799110648348e7877924123bfc234963506ee01e49808e22817b009c038822704623ba47728557017a388c9a28835106e473c3c1807b00f206840a2420b844e3ba20c2c2a1065e0ca41988ef31dda3c04117808f244500a677894a11dde0c8c18b808f03ba0e8407a837700c601c41ca81851dca) (q (ReplayFast.packedGroup 6 0xa406a88511dfe4f8477886770ce21cdc1c68f010e324a142f984e9293d03060098ee5045e00a407580d32bfe388c02b920d2412031c0608ef51dfe51449e980c99dee198403c40c780523bec9d181131dd20fb477740c18052033c06680271de20e341cb80bd84f24e2a023c37700263b94779822f005203ac06a95ff1c46015c0239011058a3bfc77781131df602260408883241a47c43bc87d50006003ca9b807705663bd4247866125ce3bda040c02902263bec0098ee501d657fc711808f00123bb40bd891322ce3bd43bf9536808f0ddc0098ee51de608bc01480eb01aa57fc71181a71dd24e8c0878eef058a011c0408ef5265e3bdc24782b50002002c9778fc2810300e4043849124c61de400591e30555011e00982990e720d6c1d74013805203acaff8e2300ae009c03880470b32004c089810f1df63ba4044882d018e0204b1c81dd1de23bac1c985bd1de63bdc112831b091e38b2040c0c11dd602f406380890052004c0878ee901d657fc71180571de20e4c77982250636220c04780811dd9031e014801302263bec023850f0a2258c477b4081abfe388c7788eff0052004c0898efb01d6244c77a95370f06215404040c1ac1a02f605e80c11dd502f602380bd011220b40148013021e3ba40898efb008e166407595ff1c46009c247850f1d3a4d142378f011df219846eb8eed062a20c4113819c818348b4009408990a23bfc77880818052004c0878ee902263bec02380eb01aa033c06695ff1c46009c03885bd0b6616fc2dc80bf1dee456c77e8659091e143c15086250a963bd42748e932bc6106432184e08027011c05e8eef01823bac18795ff1c460b14023859901121de441691e30102031c14182ad002611b2063c0470b3202243bc882d01023bbc0608eeb061e57fc7118029058a478c0138efb022a143c234801305560ddc94f8ef0810302243bc8eef01823bac18780470b3257fc711848f1df60a0c2dc80811df9022601380710112480c0cb40899dde030477580470b320ddc7a7830f2bfe388c16280290a3602241138ee92746453c1618405000e4bd43ed4089805203acaff8e2300ae03241418efb091e0222060c02700e2480cb06819681134aec00082c28103146c416802901d657fc711805708de11c4247800d2746082c4414047804e01c40c24029808e3bdc06080290a5e091c77e4029818201c40448ee504463ba48ea80471dee57fc711823b00523bac16280c101123b941178ef300e201940408efb272e3bb411180c702e21de48f191cb1ff205e4330956d255e3c6c77c8503275a3482044c0c701023bec04480471dee019411d80291dd60c3caff8e23058a009c038819f03320ddc0d081710ef2478c8e582ab05623bb40028661012e55b495780e91df23bd4196829d1e0105c606380811df6011c77b95ff1c4608ec0148eeb058a4934043807b1dea1224204847e818f03040238ef7018e3b941188462818f011c05e40c181023bec04480471dee019411d80291dd60c3caff8e23058a49340138071018e3bb40608ef50072124404392631d761de4048800b0cc2478c77c889d2ada0aac2948377272e3bcc1bf8ee50ba2065a060c0c71dda025c0408efb0112011c77b8065047600a4775830f2bfe388c162924d00ae01c420480c1241a024477c8529272e03a4779832d02e219841d68ebb091245620b8c0471dee024477c85292ccd03060638eed012e020477d80471dee019411d8071018205c4240939701d211fc779832d075905c606080811df602240238ef72bfe388c11d80291dd60b1492685310a523c0477c86e7012205c4241866104ce0f047794171847600a4775830f249a57fc71180570112011c77b85291df202443cd8817058a020477d85311e021b9c3fc82f501ce031c77686d50d4e16c42dd95a0818f020477d8089008e3bdc11d80291dd60c3caff8e23058a493402b808f20b64f54906866110ee1df40438ef50812030444e94551df23c0435586e70da90306aff8e23047600a477582c501023bec3be80871dea011c24d8ef6810f00e4248960e810302040238ef70a460194aff8e23047600a477582c5249a01c40638319062e4e5c77680870cc2126477a8039018221043be87d500ea05c48e540c1818e011c77b8523010e198424083fb01823be4780807100ca0c6418b93971dda1aac04484c709d21562043c0c11df23c040238ef70a4601c403280c706320c5c9cb8eed0d5600a47758273011208ec18795ff1c460b140138ff90fa6481441f82db076a156427484c90bbe0764043431981823be404880471dee148c0448065047600a4775830f2bfe388c162924d00e20c6482d82670a990c6611d80291dd60c3c92680c11df20244aff8e2300ae02240238ef7058a031c03886610932441c77a80390b7a47b42598ee484cf022411d80291dd60c3caff8e23058a493402b802700e248048f9800506ee0dfc8f682671dc90c5e7798233044a3bf49518ee8818f011c18b40c1808e3bdc06080290cc23b4401480471dee08ec0638ef30822148c0448eeb061e49348ac916b0b32592477285c50ebd031e0238ef70822148c0448065047600a4775924d00e24e5c7768eff0946579444e86612c8a16f453f8ee504623bf2060d61f1139022628580471dee022477e85112c223bea044d6711e02) (ReplayFast.packedGroup 6 0x228220cc51b0b4611c220ac25b1905101e28b93a085870b0c2879102880b013c025821a88070244a0342d584e64b7416a4401847209ac06983ea87ff0b3ca5c43f5917e1bfc328412b82563fc21efca33112e4dba1eec65f25c218fc81c43d186b64e245f343c1824e07da1dcc5810afe44d21d6cc4d286e34921d1c3d5222a1ddc1fa43a180620bb4178832d092d0e76325806a872f00b400d8296871f011404243838a821ba21c0c41909c90de61ea82531e350d3e39d834524790d2e21586508633112c2cb43178dfe44aa16dc6430d2e55dc36042b386b60ec450442b18e8206ac3d888d0855b191423e868c85570d6c1d88e40854b434484983b720410a8623d946a853b01cc75c4283827e211a140c6211b2509c660d8c0b0a822f82133cfe11f26069475a424184824532123c70f0e2e0ea211dd0790d81089e07182bc841b190c31e869a8417096c31441dd9b9e3744106419d89824d4c9f240bd80c602f20c5c09d21d505ee0f483cf060a08520b9c2eb086e4b820b8c70f02ce03262cb80c7883a1952061c4ab0b2d03062b1842b0b11022600d815529a5020617286c480e300cc32582eb00d71354362406984a60d0482090490d5640d2023c03322323012014c0cf28b60444aa58504804f13fc28381070165004e3a2871f1885002e36586330d61001e288823311050016191834a8007024c05694f4800300040018eeb061e0c547778eed06060d32001c0031dd2000401480cd2bfe388c03880071de60c44b288eef1df6062c9164003800200a40878eef06223bcc1868eed06263c0418791131dd500060148001004e3bdc00280032746588c2888462800b01a477795ff1c460b140028eea80070004aff8069005204540058ef91dd2009c77b80131dca388c0028eeb00061de43d291e32c3e456444e85990cc258ac462400b80263b94aff85190a2e002a001cee9000a3bac0098ee52bfe388c0d380690052045477780470002009c77b80eb00ea0304b0f80031dea12643c386610b32564c8b388c4800b001400040698002009c77b802901a601c408995d71df63c042868ef908223bfc2528694808f00041bb80051dd6011c2888efd004e3bdc2da9622808f004c77280292bfe388c77d93a302263ba445e8eee804f004c77280292bfe143c28e851b1df64e8c005cf0100d23bf2002c2790052034c15e8eff28a219dc1a78ef6800300147758001000f47a47784005800e004c7728029019e57fc7118027008e069c77493a300161de40438ef5000a1f6c3ea91cf106e01ac04780911dda56d477c406babfe388c01480131dca069c77493a3010e3bd40758057241a51140b98efd1cba3bdc24792b905850016003802900263b94aff8e23008e069c77493a300161de40438ef500a6001477881a10ada0aaa002d5ff1c46021c77a8029019e03340138271000a00cc16184091ded002e00095ff1c46004c7728007005203ac02b91e30016220c11887551df9002e047808d00163bb477388fd0555011e0238eef000e00040098ee5005257fc711806b010208c41118efd1dd24e8c04487790f06478c42a80c31dee4dec52740c38052004c77282231dd24e8c1188efd04523b9c003800101aa033c06695ff1c46009c99380c3018e3bd4b0c84c4818f014c204803304e2456c15685c30cc24aba061c02900263b941118ee9274608c477e95ff1c46124472e8ef4811300a40098ee504463ba49d182311dfa03acaff8e232a6e01ec77a914f1cba3bda040c0471dde001c0098ee5005203ac06a95ff1c46015c441920d23da41743bc87d5000a166403d82ad0912119433084851ded01ae0098ee5005203acaff8e23011e02340618eed1dce23f43c04047800e00040098ee5005203acaff8e23021e3ba4111878106ee011c047808d0bdd011e0098ee50052043c774822302263bec07580d52bfe388c02b888323da1de4001803900f647d477a848f1395001e00080131dca00a407580d52bfe388c02b82c51dde3bfc7788113021e3bec77481a7044601ac441920d0ef24824a9b80471dea001c00191f123ea0a8c2cc88b31dee1024961406b80263b94014810f1dd2088caff8e23034e023c04696050101011e01480eb01aa033c06695ff1c46009ca9b80771dea123c32e80531dee49bc973932f0812173c1d983650f9900060098ee5005203ac06a95ff1c46015c779822f00023bbc089810f1df63ba40d3817b1dd60dfc0448efe8003011caff8e2300020b1406482791dd5000601480eb2bfe388c02b80131dca3bcc1178001241a1f548fb88830ef2011c06a80c11dea05ec775837f202247cc2028171018e1984035800f058650ec77b8599255d061606982ba82f7011c01480d31c990306aff8e2300720302000c0471de6004c772802901a6033c013808f012200040058eed1df209ecaa58ef5019203043bc91e302e23934775417186fe0aaa064c02901a657fc71182c505763baa060c02901d657fc711802700e2021c03a93a30549011e7798029019e009c0238eeb0182023c0488eed1df20a04064954b1de90326060800900020ddc0098ee5045e00a407595ff1c4603247778113021e3bec7748491034e4f7c03b40c98182023477380911df2023c776802901924e8c1ef40c982e220b477f82810052034c9f08383019105c6aff8e230922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c08c811b1fc2407c03081fd270643c498a84d104ee02da084c14d021109de8d691c7060a02c4149837506c209f438a87110e2e532c02594b70ea61d54360934f21ca1a9434e84750d2d09161929234820b040c8288105214a034406994cb235a0fb41f590cc80eb3ad40ff810900ea03d48284237abb61ddc06e876b21e10406080930121c908be02f81392996012c04981ff0402269480f83752ab63a2c3bb81bb88664faa0a6c1cb254d042675a8109235a01b40dd94c882133e4c75a8037235a07fca658fe104ce04640848143203e1e743ca87a50f6a1dfc0a6907524864954866939d214905368e39577219a4b6484841099f2600dc0ff811902861e543bf87a10f121e7402b83750e221c5c8d694cb04223d0c04580ed0daa027c05082f500e6042485290d5277a48b420f90910ec241d205dd1c720e901b61ba8361235a3e4c05d81a100d902ee8d694cb124a01847c9901f0236023401b805706ea0d8413e81ff02861e7405d80eb01da03dc7a190a500960c1c00293bd006641d484883fb0ec102ee7c9803703fe407c08d81430f2a1dfc1ba836100ee003c08490d5091a436c2de80bb042d042613e8053052e197487240759d6a3e4c7f0826702321e7a039c11901e200ec0a1879d0f421e943c4809f05ee4244737958720ea229c866400f89120a440078eb5037e0212007c12106ea0a448d694cb124a43c41fd8361091201cc145800f0b0a0a4c7c9803700ea436c24690d5296a114487084e91c124c4c80f81090293414411b827682133e4c08d82011d5a050c871879d104a101a03ac037024243c41fd83610b7a11ac9c28411033e02ec86a901f21c2091482884250236438c100840702861e5442140739f2606841c780751d6901b60d48072801f122417a8f9300da3ad400781a100eb06a41338073832e08dc828400f85ea12240368eb5006e003c0a6814903fe046408d8fe12626407a007c2f5091201b475a80370f421e543c4877f00e641440078f4301da027c0ff820528f6407a007c2f5091201b475a8305060e4244852800f070901ce3ca877f0f421e2417a848900da3ad401b80f51d2e01d47a18305060e424400790a480db3a2c04281091e8606848288e97040e00ecac48788801f04840368073058a439483a91c708da0afc86690e70cfa436c246851d21aa52d487086ab001e08ac119822f203e438c7f085b92705003e07b8057061a1d9427c8795001e052241ac42b21720d2a417c0b1207120a6317941a897312e41f9425584aa466a40ac1d70fcd204e0eb84f6900f1c7421847fba8be48923fcc4f7201648923f6c71d22b91fae2b28747108d1f9e1ea880709ed1f96a6b887b2a4d042608487968fbb3acc92447db8a8a3c323ecc30f01fe56dc16287fa8faf2b341a28b288fab10ac66147d38e2a1c4c0c981368fa3331c0b78cc08f9b075c2b291992af9091e123832f0c691efe09b87ca8f7b1d1c85844f787aa55f2234d00f10fa1c7c212853d08d218ac10384f68f773e045108fc48f5b576c8c881f4896f12dc28447ab8a8a170a3d4c25b04a62b923cdd5790b2d1e66abc94bc8c1b1834589825315591e466d0825916511e2ea0e87878b721e0e98993728f03074c4d34777826607ea3b6c601033b15040ce476b89a2544a3b2c08f2b3519e601686788eaf08ac3c547398a1e4b4a156c73505591c2e18291a6817708dc05d46d78c86567a36ac0ed2b0507f611e81fc8da700ac9dc46b584963d72358c35b28e11ab676786a48d4f1c8c7b2469f80be54d2279c71f09e51a5638f90188d131c7c45c46878e8a1ad21b3c36722fd1a1638d93548cf3006c9ec466f82ba1f122f9c5f320fd19b620484130b2d17c68ac87870a0909062f882408833013c8d442a98b46016c336841905460aa48f6466d906e521c3c1829f00e9199e026840b09fa1152332c3c501a2034ca5b8ff7024e57b2323c32d0d764d3231ac70f1c4d183e22084fe8c1b096c52f45ef8e3a57222f1c7471e71178621592be8abf157c8dd45d9a99a3d922e4c8870e36506c37f88a08b8f189c8e085e48b8b3d143a045c384b21f922dfc62f0182284c1a545bb8e3a4da22d3c3d50a99168638e859b868a4e7a2acc72b1465155e3fa83008a9f4ddc922923a8a9b0d6480e454b8e3e211a2a3c733278e0d8c1f08fa68a674e9c39d42838e3e0a0a238c13f13010936317936e82ff15cc97192bc802303b401a80750ef21e94416808b00ae08c428d824d0b4647b4008817f055211c2298c3b12ab6057c8d6452f89aa14a636286c30e261d442fa45278c3a17e42fa823f0e1e1d7a292c5f90bea4c0c38787131f961d7c9bf86c68a47186499d4521813a448c180451f8db64c7a28bc73328e514560f694d28a1b1c7438f8cde8a17190c32382f289f3023c90e405180a24ab20a2c3a907560cbc0a244eda05a3f240d38e888997075c12983d523664d74abe44c9868a42a2263c1d72af913161ad942a8973468c1c344b387a61d7a256c2710ddd12ae320803289531d1c1ac88ba8947185c2bc8970893f22bc449936e893301ac389956689171494282448599b233942138d18890312d42aa447f8c5e1ca4385446f8ae61354433859688db19dcab1446b80ca48ba234c71f2131119e76384ed1d89118e7838fee88c34bdc23f445d82c605543e544318e8e) (ReplayFast.packedGroup 6 0x1f4980422b813208bc29842298e32079e2c0857f0065053663d83d5199d00f601e9575073e052402291e101a64f4c066827900be0dd409284ab029900f601e804523c20334258827900be0dcc0f38221a232165a0f3c4b1254a01148f0810d00be45c4aba80cd01a603549e9803d23d20e348b781e704f206dc021850304522de41158135044108ae39b8719270e18b45de8b72836f09e40cd8737045e06dc1158fa9046f0c24946422f882e4e22115c03309c204d432187188453079caba803d22de0e3402291e101a64f4c08680cd254a45c4258827900be140c02185d70c8200cc09a8fdf270e18b447c8d3d177a34c2102cd2d1a362bf43f28d26833711d40cd803283cf55d401e838d008a478406993d3019a09e402f81e7018a44641028221806619042eb4205808a478406993d303ce033413c805f2aea00f41c680c522320dcc0ef8fdf0bad079e02f804523c2033406993d32aea00f41c6837303be45bc39b929283bf1c4c3df41bd8c461d7a05dc02f026a4aa2021cf0708c6077c785403d807a55d41ad9575008a478406993d30e6e033402f83a900861f2c0938374808701148f0957501a64f4c39b80d1019a4a9c13c805f0e320dd409a9119008605ac2bf8665278a46fa01ed575008a478406993d3019a09e402f803d06b6031488c83750256175a01ec1bd2aea01148f080d327a61cdc25880bb251a0bd48d6803d0c8a45bc34641df89e23ff201ed575008a478406993d30e6e043407580d5019a4a948b892a704f2010c33886431fe640047ec8f0f1f8a3ed48018ffb03be00f4110851306263e1a0efc4e91e0e13847f784f11e1506f6aba804523c2034c9e98737019a09e402f868308ea0d940218374836f519431c91290be654fc1e684e683532bdc57e869515f1068e5d983411671061615e80d3283e47820a6c1b1024a47fc0cc4149837a0e54aba4133a23e1c62084c273062a0b5a082c7470d4d040e86085a3216d040632582e30d8103ee5bb809d159502ee34c8dba816b07cc050c581026d023e39c932b2609023611f83c32bb5020e06880e50ab901fe27586ae80eb460ca71897080e743f484a86ab21f101b644e86c280b30614041404380be010cad240158c921374363400f8a263cf2002cf9300da532c0029313203e046c0468061235a0dd4492827d06c2003c8529211277a48b47a1909120ea00ec102827300b6016400a83fb0066014c86a83fd21b647642de819e802b046c0468767002a1ee43ca92d9028643340d08243032d016601d836100c20bd414890f107f61d9c3c4809f1d2e03b482881b71d69003e1ba836104fa0014a6591ad124a01b4989901f00c23e4c00790cd0486065c02c8291238e43c483a83fb00fe01cc07b80fb00ea3ad203fc06d1f2600ec01b803f1e863ad486a810521ba10cc041407380b60bd40d0811b011a01cc7a18305212209cc49b80150ef61e5492a81431d6a08bc03ac07f20a101ce08d820524bd01668d6837506c2001400790cd0486065c0d087110e2e3e4c03694cb2626407c08d80752b0e3d0c848803b040a03c417b925e801f0dd41b091ad1f2601b4a6580052626407c08d808d062208ac00780751e8600ec10280f10eae424473793bb20ea038c196805b032e439c0d081430f3a1e843da888326621e240ef851d21c202842ef95f721b5003e1ba91ad00da532c0028f93001e4c4c80f80591d6a01fc1f6905080b30d8446e8148800b01b4a658f931fc2016408c8073049600140498103016a42948d68375009601d486e871504fa0d8417a8305046e424480f808f061a08a40808eb504ce00dc07b80bb05aa0edc83a80631c6a0aec330833121ce1b04084877b0f4e1e4c03b817d0a3a1464244859921b645648704109a40a1edc16c81e10d56177c870916d2a96436c86a851d263902ee70a8e17081d02d6002806d242100167c98f43007601cc7f0811900da532c00282f506ea0d84a3d901f040a02ec85280f1016902ee039806d299600141ba836128f6407c8d682f51fc20c0c9168109212241d40a682d5219900167c98f43007601cc7f0811900da532c05d90a5021e001483a8109029a433445387a723a2050c102901f046a04ca0a6c239064a0fac1ad8733075504260d0917104cd02ee7c98f43007601cc7f0806d299602ec13d8e6f2776462483a80e3219a0dfc0a6901f040a042408c92b723c905360368133a61e0dd205dcf431f2601cc03694cb212202ec102901f28f604cc1ba41098342487c13340bb85ee03c47c9803b1fc2046405ac09f0f121e840a181a1254e099a03ac06d0096041405940739f263f8482881a300da532c8d683750e2e1c440398f430126012c0829211016a429411b901f0402040475a81d1006e296412282c501764332039c1a30232385470b803b040e03bc0a182450f421e2404f82f500e644da036c109043a04041ba836104fa042482891ad03fe532c7c98eb5006e06a40a690cd044a01d41228fe100da249410e804b020a43c404981fd1d5a438c9c185bd21b6146c2cc90511d6a03d47c981a903ce4c34aa584d721aa03a4246830b1061091608c81430f3a0fb43d290a5114e48b483a40759f263ad401b8061024201d20a6c109043a532c8d691c720ea04248288f931d6a06a401b837503fe024c0258105048a429492a877b23a2)) (q (ReplayFast.packedGroup 6 0xc3c183805101ba033c032806300c2017c474826d120e3eec827902d1cee1c9c88d837f11f6234c28d8231104641741fb430f860e0144012824b04b20ea42e889070e4e0c3a1d4c06100be243c499839f82b60742183c58500c2017c2cc873f0ac6232442b858b02720c1c12581d10bad0c1e2b1873f1192215c2c5917d007e04e446888810b32161402880dd019e018402f838d0c560c1cadb877b0bae47440e8826b03fe3a540a1811902363c141088fb0871b08e447d430f944e2444186c7451ec903de07a80f71fd90c1e032806100be396c2d18eb080a300940288537060e0c3c18682f713090c3647a806100be51bc03184ed0912446c46888d31102208c1cf851b071a289c36889ed04b618147dd8e770c560dfc07c830d07ed0e7e88d88d11102082c368430f860e14dc7ba8139061e1b44402820a871b06842eb438586ba2dea187c1a100a2175c2ff83070a6e3dd409c806100ca1cc42e5856112d50c1e29b8f750272018402f946f00c613b402881a1004a12244ff83710da2175c12d8fbb1cee0c1c2ff851b0462370c83988ff00c601842b086350b16265c42f837f10460fdc4ab830d861e0b1415a43079eea04e4105887d10ae26645138a16855327dc4b391d3052627d2028c1a101ba033c136802500c6018402f8f7528de17340b386d104b63eec0288a0d02ea168c4cb8eb7074a1d6ca36405180c21b4412d8fbb00be51bc03184ed070a0bdc11c873b11a222044c389230b4646ea012c06300c2017c0909027004a1074183805105520df40b089291216094c2768fbb061a260c1c2c37f1e350aa60288139204e0484478806500c6018402f89bb0da220141c2890b02b624a412c95271f76413c8168e77061a18ac28d823107fa00e44c180f905510e160d085dc860f0374067830704d90df60b394030b2d0c360318061074a0f4ca19430781ba033c18681211306409c393830704960374067806500c21b4413588fb0bfe489c38b87110f1d0c1e1258025083a409c090837d1306173c88d86d113820c1c46885731102557c4e2437d804a107403180610c6a173c183c0dd019e0c1a1b2c5670c51009617b8024861b3a341354025824200944e6902713061c9c39d88d111020d94125837d03860c342e786d11382557c4e285730b2e11244da95cf13ad0c36813812113061c9c39d88c910ae0c344dd437d9d920d96030805f00a20d944dd859502c23abc7a8890a86cb014409c90270242260c393873b1192215c153858d138a158c51389c080a3018402f8384804b04844c1902700c2017c012864f06ca01441be824b070b0744722890a86fb0484a65903113350d961b289bb02420374067806100be3abc1be89c10b9e242c1368f5086fb409c09089830e4e018c83880611fba0dfc864873b118e0df403290d31c261c6c2d1859f21ae1da40b7875d0eb618b434b89ce86cb409c09089830e4e161481381210e76232442b830d854e271451385d4860f4d2413542f78e6651b216bd5b126a109f6031806107660d6c82142678ea64d6a121c71d1f1908e63928727130d08de30d88aa843f066c76e8a2d2201081638a87110e2e1a4c37a8f588393014c98341b78d7e1b14196958c8337130caec8ed2830b061463e85411911061629e8545192505262248494825f45644c7407f8d9601fc374410d87aa28cc9f891b480cf4ec422d8bf280b34b84ad8403d808a00f41c7827900b20714a0f400dabba003410f403d808a12c403381c52aea478406993d309760dc41b984a722e21cdc01e816d0752503494692a5061248ac1f08ed480cf09e40338e35008a0612033c12f04f212c40a4827d021a0db48f4803d02da011414c806700be0724a58935107960ca4abb81d303361cdc13391e1254a034406a81b7047236ec346862d0c8a53d4102875f0bfe1d045de88cf11a21f8444082c914ca18a45cc4205aaee36ec94687370d1a19141e6827929ea56c429a850329161d7c2ff86230b9a081411b95bf0a822c5c6a794c1050508e634080c5036244642eb4237957a357c6d68db304862ca20e4c12f039204bc13c827d06da47a401e816d008a017c15c826723c24a940668239036218ec2858236847300f40b6812f23d2099c11c42d583460aee19e834518350ab638e871f1aa909f6b27917084ef0d141a08abe848704fc35441c9839e55d20c0c3fd05a9043608681cf025d043611c804523c20434066957506ee04bc13c84b102920db40e48661007a122402f859908f606c431d87cb251a419408b822303021ebc41b82431f3e37747d2424385ea01148f0810d2aea0ddc95293231ea508e602291e1019a09e4258805f0442175a0a4c12f23d2011413c805f0cf619c433b836d0292507c8f080cd01a2035411481bd03634a1ca8d4149825e09e4022836d0cee19c433d91e900be0aecaba91c501b2039c2e8827c817702ec8df412f86ea04bc1ad9574825f08e413c804500be0dd41ad82bb01b20cc416b403d84f2011402f803d048609dc0d8814905ee0dd4a65812f06b60aec492955b01c60cc4156819e85ef06c417b4277807a09e413b8e3528d21ccc12242f7a83e38d216ccfc51fd60fb47ec42d79eb211d487842d580ba1474905427d845206f213bc279048600f425381c5039e0dd41ad94e11eb1099e39b824586b6475a121c03d0473) (q (ReplayFast.packedGroup 6 0x33c004826500aa048400b80210e463fb439d88c911a2234c3e1888110464d0ca93862b07e6144407f8311046601dc7b24021923204fc4fb4017a10e040c368892104b2002401080170b9a05ac2cc80dd019e0994090806500c6018402f8f551c7e3dbc7bd8123100a549c315851b01f2050c714876326523fb439382ae82870964391873b2866232447187c31db5048e84381030b9a254a081c009004a018c030890312aa51dc4af83b30e7e0d6c469882307e601ee1e98733075d01de032806300c2017c6f28deb1bc20ad46df405592be0094004827d07a6240ca1a86d0801b1c8c02a4009804a0ec40908009001a276202ac6cb0a650036004812113ae260c39381a101be033c032806300be00344e689510d4a0d4c1a290bb20de3aac9d2850f054603e498e93b4801b0024090800d13ad01463a288be801b048400489830342254488d88c9119e234c3f887e10ee2208c1a2812111e2015414982cb12c60c04a739117298603cc36a83db0efa488a004c051001201ec03b87270526174c032806312a627ec006834f0a66521436486990d2101ee00483070ba60144393801700460a5c17a800900ca018c4fa895313f60d14154853322561b243168fb280ef0024183400d9f0a259a004c05100ee00240068025223623240ad807b12ba0cf44bb8293147a47e44f180f5839a4de203dc341068a2524149955912b101de17b8009801a01440d0802501be033c03d856300ee056c4af83530e7e23240e6885726ea162401f86d10e7e234c4118179118e2184396859903fe048407080dd00ca018402f80551fda0fc412e83d507b2253c0049475218a188c754407780f6003402880df019e0d4c0ff81a1004a0484031806100be056c07a82a31f8e3a1c7c18177006e050c3ca81cd0efe1b44815825d00ed03d606f80cf06a6158c39681ff0342009409080550206446c0e688c9118e234446986d110ae2184440882326ea162401f80f5053e048c0bc800904ba428a004c00900ed05e61ed825107ed048e01f872d00ca018402f8ea51cb243140bb9181028653b403c40098ef21dec8e88143001215bc303888281eb0194031806100be41ac74390cf205603d498e850f2301040e0ad802501be033c1a981ff03420484031806100be07340818fc71d0e40ac7c18177006e03d43cf410381be033c1a9812100ca018402f81031cb23d5c7dc8fd5006e03d403b8fd90ef212d4257882d1fae01e47e94103853e0a6c36880df019e0d4c0ff812100ca017c0bc817706fe040c81f8f8b1d4a097401b879e82071b4452a88ff00aa168c081825d07e2158c40d882110ae22042c493750c4e00fc1fe853b23b9040e314856707ed01ee03d85d1141901ee0068051004a1c9c2e881c7039a446c3688a0b1192233c443877100f6281c9d285350a82276c08193771409040e02880631fea38c49d594811bed01ee032806300f6281434c8fa90d22276c36486ec80f71fc48fc89db26f208744aa870512d100360288123001a01ec08185d11265040e39383651fd901ee006812300a2446c46988230da24634137911b1192215c368937522fa00fc20e88d11102231c43088cf0ee2158c2cc87270e3e068409080e101ba23ac49f8ecd00f612d408188fb230215bc2d4825d04a20ff413a86230302395449d91831259060637586cb0d9e060213ac06300be01547068ea920da09d49c895b68207019403085ff208a18940818fd680f71b44032806100be12f429a90a70c4d00360918051071a1c9c0d080250242018402f8055039a446c36888c911a21f0c44082592686549c78d862b0a220f6c1ec80ff110600343bc837f1cae0b1403d438d92420d1449f436584b21b4217bca55068a257a091c71f004a3b3452a895f068a0734368812307f208e66f4927a801b446c46888810242019403180611e3623ec7f6862b1f6e40bc1ed83d90a3603fc2d1800c83871dcc8be4051834200943688051038616642e981c7132e261439f87250ac608e446488c711a2215c430888122fa00fc17b838d0b56549c2b7825125950bde368873f1192215c8be88d31046234444088cb0e4a1c6c30386010c12262417b892328ea25fc187c747117d0bde47781a100c6018402f825902763fb431583f301fe0c444a691f124760d1472b87d91f6d08e60e1937510ba234439f8996838706840908fe280a33e5c012c0510472070c48680250b9a03740e180cf04da014411c890d123a243c39f88c905ee2024483830f02ce085ca6581d309ee2422187c05103862474368890f0e7e23444408725073e24020e1c239061e1b441b283a513ce1c9439f88d11102070c497839f84b20edca9341c380c2017c1cf89e70e7e234c411824b03863a34a6589850786267a1d2c5d100490d962e98024861f08e401283078ba627fa11cc23900a22474183802501be0374032806100be1b441878e8d02b60744a65824b0ba20fac5068fdb21960fcc2d18364861f1b4411c8051123a0c1c012806100be09bc09185d103a20fcc50681391e5d0c1e06e806300c20f4c1d2899707aa26c4a658ddf0272056c0e983c1128a289c50686d120fa3b6a11cc6d105ee0094183830f0752174411c8987071a1cec4698823076e056ca6589a107870f541f943b780a20194031806100be09bc7dd904f205a39dc47b8fec8753) (ReplayFast.packedGroup 6 0x50c2cb81f104de00540a9820d0872097214ccbd504a22f5a00ac0090e5e190c36d871906d20daca4c94b5002a0f1c2fd4275824201ec2b981430b2e07c4106826f04fa09d45ed427d85ca14a4297840b08a909d6137820d03e201ec0a185730b2e0bd414b88d7073a0072137d2e300f5097666985550d36341c2a08e2084a31bfca1491b482a701ec97181f100f615cc8ce812104a230bc399836302a605e438c4251828601ec2b9820d19f634042cb841d0de2446c46488cb110e0fd2106c12100f6050c004919d0ae6165c22794ab2932467c0e080b5226907c60a1807b0ae6173c2cb81210e86344c6758cfd0e7e234410688810292112485e8cd715e60964a18862a829346742b9812103e20522106c7431a0a01ec2b981430b2e107437f9428829300242b98597233a0524a55844f28825264019871903e655520f8c0091192221c4658597083a04843a186f107ea3414a55844f0cae526438c4143828606060b085da82f3002494e414382c201ec09092e3001237040f8861721564dac398919d0ae60d746079443283a00cc9448287278904be0a1812106ba01ec3a7812f0c861c642bc85730ba904be004874f025e050c09089af06ba0f8c1f0807b058205e431e828f052a08a20bcc6a30dee0c5c6fe8b6518620a8c681412f828604841f183e1025e1c3439787590582343c61b8d1516da4d6c1518345069a37da097c14302420d741f083d300f61c0c37b8c371a2a2db41a283f1103a200c1c382990546343c36d86430dae1c647d986a50af204ba0bbc6db1efd050e3a18d111a261d0c1e98b690dee0d143b741258522030a03dc74519ee04943a2874319ea048437b8cf90e7623243f8807b041a4d6c5e986c1059a443a03dc6f70e76234c4118745138e270c3a3814319e62d8c1a283f107f2384403d8377054638ec6fe4143824a1d143a18cf502423dfc5e98341069a3842092c74519f21d14092411d84b20472092c6c9024a33da08ec11d0a71049637b87450a660d145b14123916a0e0a090c1210e8e2d3412587470246105453b41238246056c3a287471902048c10e809b19161d0c64386850fee320c64494f9068a06149bc852f178a0b3417e41238e8e320c3a38adf04b204863a38c8919161bdc7f683451699047640f81038ee2539a070c87d2a4d037e31588b5222d033e8d5862a81870024730893905c2079a047d50d043901ee1128533274a0c7c28980fd247101de3a2913280cb0f140fc40638b46023a030c00902c6448202fc1250331015689881988073119c71740258dee1c044c040238ac6152a00bc565050500363648f268013005c0618025004600348138a55068a1a64520800907661cdc03280630072206c40f88870ee21bac36486970c5a194a01cc017004a008c0068a55068a002413e83d300aa01dc1fb4023804a0024006827d07a60384a19400d81861a740068023052625ba011c00d004a292c3a088d31046005c00483b306b6018c0308038801b030c00b80250d3a037c067835300aa018402f8103068a0a4c1b986591c86008c1fb881b103a207c3f888cb0ee246d44bd910f29ce0b3436486c10019008e012806100120ecc1ad806300f5003606f802305de005c1a2802500120ecc6db800d12f6294484789b0801b005c1a28741001a234c4ba88232985040e012837314aa1d04469882301be005c067835300aa018402f81030526390c91d89768207005c19e8345052625da070c07700a9030e06f80cf06a6030a06ed44f040e38e2061c055002e002406e80cf00c6017c368826d04b6513a02ac02500120ecc6db89090e8e015448b951112390156004802500aa0ecc398806300c20d6c1d783d30526002402a891d0e36289c4888745120a4ea448d405580122474004890f004a005c03180610e7e0ecc469835b0e66208c1d783d307e20d1448d403980f6530a00bc009002e240a010c6cb29cd005e010895f210e015400480dd019e1b44136825b007214d425a80170b9a030c09c862b10fe201446591b513ed030e02f8102802f00e4368825b01ba0024067826d0042005c84380e10bae03e40618955024215cc08e412180ca017c7318e7a820728847c0403980721b4412d80dd0012033c136908700be040c73c84af1d01040e36880dd0012033c136825b0072421c01081a5004a0dcc7bc84af1f0100e6368825b01ba0024067826d00420094032805f007239ec0d283731ef500e64af802500be10743a088d111021ec4368825b01ba0024067826d004200e473e81af0272046408187391066459c105856d2569040e07080dd00be16642d185d7291a39fa01cc3fd083a1b4412d80dd0012033c1368021002e048407081a50072040c2eb80f90b2e3df42b982c3023b188c2d18f5e820700e41fe895f0e82234444086d104b604842cc82c30c5503e60b385d6804301dc03180610042002406e80cf04da3eda010c05512b6008403bc25b0da1008600480dd019e0194030802104da3efa010c95f0e461cec46887b1035606b401b800901ba033c331802104da421c004812100c23f1425a84af1f823ef41fe82c30b32175a010c0370272257c39d88c70e36005c0ff90870012048406e80cf00c216141368de11f8a12d42578fc10b2e583c2b0877b0ed2474408e814a802f257c84381030da2248412c85cd01ba)))) (q (q (ReplayFast.packedGroup 6 0x13121e3c00921e10f0e0048552877700249c743b7801210da1d4c0090da50e9600493ae873f002489f439d801244d21c6c009227103a600480e8806700240194365801244621a3c009223909d612c955e824314340908274856b096429c42b3868a09be12983f884cf1924a7f41218566099c2ea81210a1a09bc68a8d01002a2bd4807881b0e9209643988f0d280217fc15a82c384b200541ae853917b61f2417282cd201a344a15ac6c90dce0ad43af42b39a121754090850d002a22fc465911b18620f8415985dc84cf0d1c16193ef0baa09bc68a8121276633e42b287310a1a099c109835d0522209ca9d9443105d0d1e09082c30baa4ecc6848cf10aca33ec090850d002a236c45f93bf108e21c444088cb083a04e42e391b522360a7c2ff8d031862084c36d8fca858711442aa826f05850c5e0bc935a860333ec1808cd28623557c76b887e860f0964a6e4267802a099c5ed953306821d24423881b0fee04e45ee853884cf02c414882e529fa4d440bc826686031504a7c8b6485ef096cae742d3a2b21a5a168c7310f150b0633f85ca8507074c6e04143802a2daa097c3932ac1048609781210a1a085416081d91a2a339c00a8d01114222fc3a4887d10b21fdc0a185ff0c2e33bca0086272a4e4dd48be824b0a6a2bd409c841d043a460c9bc809b1a262f6c167935e828734041688c3705062f6c399801502860f4c3af86c929d50a0e67382d1186e1ccc00a88c31132485c45f8859050633bc2bc84a31b8217d468981d3097e18c435786c90ebe0f4c1de87090b12162c20e82d28507005467388bf10b2158c9ba917d0272107417b8af50506507c54742f7a6f215a412591ae85a704e400a83d307ce0b4c85f8af485a7002405893790ad254ec8fd821a85a30054461921706b213dc88a81d3059a37042fb849919de15845be8d128587336c68a81491a02150454b42c18a1a005416093fd19cd0b0610a80150582345424285d8858304842868015117e21641378cdb0292340445480c1097e4c5467742b587a60fba157c6010fc90aa60539508853f02c4a9d821b097e4ffa14dc6432a450a661ea93a884fb0f5485f41218242143413ac27519cd0486090821504de27c4689426f8a1a09d210ac01521623422097c50d02790486286812104ea33e2090c5650a1a04bc090813d002a085439988c10e92222c408826f03b2343c321851f0db61b0425f82cd00ee17fc3af83d307761c1c3294275802a4ff2137c01504bb2304445937684a30d145b642158aca005410a87491022094400a9115059a4eacad78d0e84a300543a48811186630dc39786430a3e1b6c36084bf059a01dc2ff875f07a63d9437e83ba842b159400a862f042a0d64395912e842b00543538c36827b00549fe8c8a824333c464282151862048468180090a3e133c25f86db0c861b043998565002a04f403b8847277e074c0eb85ff02721074577875f07d24e5ca2d82168243048468442159a0e342400a83590e4e0f549d48bd50e762324469880910460ef41dd83f103ae0b3419b844715dd019e260806683b7158c94c412f825e336c0ecc015216104be097850d002a085466e8c7f137a338c67289b919be339c260825119c21cbc26088c322ba3b7c8419197242e108c21782d305a21b24366825d03b230e42f487090bfe12cc1de41d983b2076c8ee425d8a860d1c9b442519f56339210ac50d025e094410a850d002a230445f888b119610ac9d8834b26ce344a10acd051a0e33c42608565002a30e446088bf11b6074c0eb884b10b222045778cfb1332573c9a381390496026c10a4251990e321464081f18aca26420d5d3930e3104be0f8812e827b1b6c32188c3232e4ce425f86be825f04f40d5812f08560054128921319e5094600a824283e31a940f8420da3f24fea0f8d22b035b44f428f41ab99ce04846704143802a4ea209eccdb02423352097cd091a06048639180151ec903de2158f8c81bf0da417583c880f70dac0c380b480d7096406f402592e2399c38984d500d6562c2fc4015828601ec07b813d002a18ec090857906ba41ca00ac0f70e86344c00a8ce300f6048468591b511a200944408139025e17fc67e95270c522bcc1259474825f03dc03d813d0242050c2bc873106ba0a4c097886e827b1d0c68986f727d2341207bc0f70c7a01ec09081ab0e5e1b6c4c790c7027a185c2f691590e320d8cad441ab81ee18f400a807b0baa15e430b84a30bea054e351934a8293339c51c8d0881ef01ec07b8617028700542ea40f7802a01ec07b813d8e5e1b6c097875e81ef1a6c2ea85dd0e6250740e08e1a80e300240f3954f0065005603d92e30e8601c468981530e86005454589d300f6050c09087030e021bdc342873b0f661dd4463814910c21ccc398872f217a30d46758d0b15e605d480e83db04a606ac2d5838b0b5a06b41ec813d0a360a8c07b926282a71d0c682874300f615cc0a18597083a1bdc37f86511116233c39d8d1280e3002400a807b0ae6050c8ce812100e218f4a55949920e6176a038c12100f615cc8ce81430b2e0054038840b26d6185c2ed401580f615cc0a18597083a467409081f1041a054c137827d04ea005414c80710872102c12e851526d617ec1288af10bfe074c66a952726da4c2a038c00908aa559c0f9807084bb048403d8573233a) (q (ReplayFast.packedGroup 6 0xd9438c458d8af218646c945818ae61c622b7c4750b061a2a1d4c01f075115b6a6f8dde8a8705a42a1456780c208722a9c7130d06172a2a6c12703f5150e0ac803283eb0fa40fa436386c60f2ca6f83ae8a770f8472540a183d6028229bc6e30dc203a21e8c1e707a114c63a190be8a5b3d2423345298e8632fa1b3c36728e5147612c83108a370e7ca0f45198af6118a28ac12702d5143e2698026862f0d7414889d103d20c5a286c4dd0d7d0b4e169931e87d70b3c1f542f1850e0bc227cc25903bb02740ee44ed8c0215ac8ca421583ae15ac10a43eb898215ac0eb90250bd50d560eb933e86670ec412842c390d217aa10ac355126907660eb8864827b221444c94be824315c4231404d8242005409e85cf0666048409e85cf009a085438e801527fa236c4608d0119de220412c94dd2802557c66d85ff07d633e209ec04d042a04f416181d91a290b0e38e801527fa22843a48a8f1a02206c1298f0d07f21b9c16144c584a614e2026c04d03b22bd2261c72f08ce1c621f5c57312e25534689425182c246b209ec215027a013410a871d07d6076468a8d0104a2572209ec71d02790fae38e801527fa2bd2180c137063200ca168c5970aee15d4148828b00650a9630b82d085331c645f4859109fd08861ba829105161c5c602841682e3034c8a241438e5e1b6c3af408f8c3e03a201cc0391ca213ac2788e3280ef023c10d404d82e2013409081430532084c26285cf002a088438e82a51a0233bc67c856b0c0222fc03b8889097e147c9bb8d0e854b1a941804221802a342415281d32756088214cc1210286173c00a8299066734542268cec8533013409081430b9e05c414c871d002a1a941808cdb1a020b54a804301824205748cf82130e82474c4698823039a0874025870b251a4d4436b83d317ae530c5b34299802a34242268ce882e3050c02682991a2a04840b88d0685330484026814302ba0a64023c0b1043607a497c82910516011a14cc121009a050c0ae82370242173c14c8cdb1a0233e46778541287a52ec26081d313be344a14cc121053205c63a088c9110e05c211bc1ed124e08dc4ef8e6c82e3057497c835d052205c4199828b06c90a661808d0882870a641f58d07151a2f6467f871d02850fae02682990426048400a84c30e3a0fac5478d0129aa2f6a262c4d5124d130e6848a8917aa33ec1a0825b1fda1c8c39387251a0630c4674864326210fae3a088c9110e0d740b88bbd0c5a0fac38c44ab82ce532a14cc04d02423dc41ae816705222eec145873307c21054206800884171c7414c416587aa096ca2f854c809b04847b8812102ce01340b2871713ba0dd49ab8d4c82cb04840b281670b2e107400a915e82cb013409081670bfe32146848d0719f61d0446488d11012220472a8cd302ca30141e3837504163a349ab8c3103a613da105ccfb0bfe082c544446b8162393a192c2cf211108c6372875e809b04840b38231009a1ccc746835b0ebe0c941f5c5710bb50cc6a6f9570864b165c8ad85db081a10dc7a492fd28a901360908231064a173c0b3804d0e1e1c442cb837526ae19bc0e986670e164dac152812102ce1c3c2cb86670e1a1b142768171110a222c90b88cf0e8213dc61b404d824208c419285cf02ce1d7c36486a5009a1c4c38b85730aee15d41ba8e4f009600cc145827928424d5c0e982a50662322c61b8d0f0ff22db2198d1d3177a34345eb86f9064f0d0429942a589563422026c12104620c940b385970666013405dc36d039101360908231064a0ccc0b385970d4a013491b82a4809b1c543af816701a6038c0738327065a1b7caea8447061239b4026836d26d602ec19842a5824208c419286a50666059c2cb875f0b9e0fac07286dd0a5a54fc9b5939306da0a9427643eb880e085caf6938306a657541b68ebc8667059c2cb8375081a456c029866f052e02c422a432582ce0c942cb85db0e624cdc19785cb0cda515497e805308d50cbea649570864b059c2614231824208c40b384c50e660f9c746835b235a524c1c9950f22b6165c38c85db086e103402985cb072e11549bc80b12b8e584c2858446846304843528167098a0fac06980e706160ccc197832b064a157427c874f04621c5ca87935706e908c62e781a102ce13142cb932f0d2208c4286835f06c2014c0b3804707fa46849b591be8a1b059c2cb8719081a0e5c8ad805302f21932118c167088e0c2405584550cce00bc206936b2ca60db4a5b80051fca43a48548f9521be405c28880ff0462046492844f98242059c26283d3002a524ca878597083a457c6848cfb286a2a22276cc8519162cfc6434331864e0cc41969023054a2d32270c055075d131611f94b289871c5ca8344b3872e07da255ccfb19d24cfc6784221a78e30c2004c009044102ee00480ba8453002411441e78012079a0efc00903bd06c600481b08457002411544198012106224ac0092b451216004853082e700240b943b980120ee2095c0090255119e00487ca88c70024607445d8012117222dc00925510f4600483d080070024001443780124e2a217c0092a9501be004806e808f002402343cd80120f32211c0091091107e0048f4c882f0024aad4415801253d2208c00928fd101e0048d7a82af00240ab43fd801252d21fdc0090d610866004821887df002442643ed8012) (ReplayFast.packedGroup 6 0x234444088c910ae223c2f285e1147635a49ba8139046e11322f2cd650182364211bc529015652b20aec2930e4e1cec4688881119221ac443888f00f205744fc8d4b1a2e34fc6a8815b046e02ac275d3f9193908de6a291112a2e13ac32a415d8e4e223c03c815d1ee20b4420e8237276a34ba2e4c6551b2108de393807902ba1cec4648f650b9214a411b94ac8b93172427ac5d3009909be2b184f4845b1594137411b8d321c1201fc56513320a9ca6884c10bca00fc08d822d24b919f628880f107b619f23b9d33f2222545c0e984bf0a6a0f3c18285028e0f237416546d98c761c1a358c1df0e5e11e437086968cfb0f643d140f59ee2058435a836b01ea489a299c70b09571d3c1e441e183c24d021fbd5270f023b6a1c2c44914990de622486b50cfa165a1b4d4ab07390c861b482e105670f3c79883c0856319941ce426f81623ffa0d7c36b06e902162b993b71155019e215806680f34d9403c8b4714e61d044698823010a2efc91d825b18c502169b28079010a04963de8c28810b4d9403c8a73168e1d044698823010a2b64137834518ed02169b280790e82232442b83b3299612ac09c8c471332049462d4079a6ca0ecc393873b11a6208c03c8a69010a29b419e94c307a60f54542877f0d624d446ef8321299241a2042d36500f20a4caac8ab280f306bc042807926ca1c9c39d88d31046183491d941507f106be042807926ca1c9c39d88d310462cdc56482530a722eba03cc0850e4e1cec469882326ca01e40d782b107aa0de41f8834516490ac657482b3199506be5ae8379159101e61d99365010a532c09c82930efe1c9c39d88d3104623443d8860d04d201e415881af205a0b141bf83f6810b02149b28772853b530ca0a83f0818f2cdc5d78b5d06825462042c29326ca0214063838501621c9c14e8b9d1b221c9c058829d0e4e1cec46988231192221c5148d9d144a0d14a7c8fed07e214cc29a851307b215a4acb841d102e40a436c43858e4e2e046ad83451fda096c6a540c78e4e1cec469882311961c6c0638ba51b5201441a28d8127560e141f840c78e4e1cec4648793018e47e469c83451fda096c69440c78e4e1cec4658794810b4d94393873b1192221c1d98085018e2e921c2c3d3070a14a23cac71b1a96014412d94351a8a40c41e9838519391e4e5c091f916e9072604381c8853b3d943808ffe810b0a84148804d0d4a021414e478f8c764c223c5ca2f268625023b2c2530ec9198619f90a8810f0df47b8843d07dd01e61348a6520aa1a9434e84bb096a12bc25286611cee4144826904f010e4a0403c4789887a0f1a3bfd1c72aee4d423becbcb16b246e465a477b8ad20ff470441c982ce07241be47798e7241523bbc02f0a311dce393873b11a6208c10987731572332c6ce825b20611dce39393f9179a2a14a6d8cb88edf463c83947699b020834691408f8c42023a092c35d024a1d545bd476584b62c5239cd0570ec90dae38b873883070dac0c14317935e0c5a023c167008d154e3868552824b5024092410d8e460432209cf71082510d634c909685433dc421a423f8d320a82032c23f00c919e601786788ccb18fc33242ad8e360ab235ac57518090fd638e83f487bf1cac1ef440380ae47b2014c0a700510c4e2ff86b480bb0174201400f8626003a279c42509e50fee38983fa82e7025c0b9417b86d605ea23fc71d08fd1d9ea589544892b570c24a43cda9620f323b2ca5b04b62c3a349c41b0e1e1a4a3b1ccaf216118a631490b08b5703942d5459f8e5e167a3b0c2911a8d031e063837c8eaf10fc2ed459f88ce167a231d3e30af2118a064c37301911cfe38b8c050e730d7c2a18319078d1cde1f283e3074918a63a386f70e021d0c5748c9d08e22a1214fc7411192221c465871b21620fd429440c3883a0a7a055d475148a092c05586290bfe030a384c64508ea10cc2bf95988e0f1cbc11447058542538484b468f8e5e1a3a209c167092a165a1a3c03108260d1a17ec3d32a060bf2381c72716811bf61028475078d1bee74287188df314e4596468f8dc61a3a37ac2592b9d018e82990511e46413482780631f7507966ef935103ca520c07446f18e4631a2376c30326a11ba61cf94ca83230dac2be819103de04da36acac9013a2dd2369cf631e223c74802467f8cfe3d92368c4451ec919fe37d87270e46311461d924b18d11116391867e816b0dac05a408d811a08fc9b88374886b059c1be8375088a10d41e346cf8a4615e462a93808d9b01841e383748d8f0b3c81b46b186ba5122357c375072e57a234ac2590bc50a8639a82a08d1b096491d46818e8e1d0c662467f8e4a1c9c629467d8aee0e7233dc10721b9060e0f781828cef08141dd45d98afa0e722c4c5d90e0216221f5c35907d517ce32d85f28ccf1d1c3a18bcc8ccb10ec32f418987d20622331d0c725a2195e36e84de86c71ccc1f093c527c20d8a094c12902d5193e025804f0439192e203821c8c83112432f414f829e028231ac12722ed18962de84bc8c130f0c30484bc8c3712f406a84868c33034c073855a84774f8411d4609aada140a302ca5d04a6096455545f38b221c622f6d0dd061117a61ce863f07d909ae06a80e504d5177e30094008b8f00c400f82968a531d1c29445ad8ae2172a291c5790a4516ae526957f115516a62b988668b3f))) (q (ReplayFast.packedGroup 6 0x263a097c12f0ad9162619682ec89d71b04361809902f1127e15186d288c31b6c863444d809e456c38c84190c7e0a5a1efc9d5136e26744b2892b1e262722059c0b30a110e2654d8ab3154a27bc54843838aaa0e0c158407387be01cc24683888893087c02643f58e3e537201bd2f722c2118201ac037006a00021efced91d3e1aac77143d9971a11945d64389a20a43fc355909a835f165421c81ae8707033406d855c86933ae4872848f21bd0c4638a841a85fb150c1ba42c982ea2e3214ecb7909822e5a146c2cf17dd09be58e8cc318de1f346c14237a91e1bba116c6330d960f7a0f0c375009e452a0eac683075505f67f38fe10dce3f420b6c49f0705057609f81258c5e20d208fd5cd089252ac81c804b00120a3405980d5020e139c8c240858ae6021420585fa81974c546e084d103d600ca061c7571499001e0039365018e2b64631825901861d044698823052654ac5df40c7800e4d9406382130249031e14980c3800e4d94aac8c6a8157307c612820d183901e61ea829c80af0a8c6fb4007800e223c055805700f2031c06587270e76234c41188c90fe2030c6038b9d29860f4c9a882cd221e3672061c35d01fe1c9c39d88d3104613a408f917703a60574147829506ba26bc393873b11a6208c46787e127561d1406182590a7248ec5d7415d8e4e1cec469882311a2220446487c312e62b4412c8edb2a4e4d041fc8f1b0c56050433e411f95fe2fac3468b8081ff57340b08378818f001c44780ab018e032e9d587270e76234c41187470cce2ba465c825924762d72063c0570e4e223c39d88d3104623243f8800701564eac06580c716262e7469494c3067a027417e40c78e8a0d744d787270e76234c41188cf0fc223243e18295051e45dc06181d3018d032e393873b11a222046038ad117be0964ae78c16818f09649a0923b0da9030e5648b0b18e21b6458f40ab800e223c10980570e4e1cec46788d30fc2208c05580c71eda0d3414e83d5052a0a3c5e68c71067a3d943408e03195e0db436c40ab8e4e1cec46787712756084c3a3866719723244665805b8a82445a02bc7270e76234c4118007111e016c02b8b1b181a364412c923b1749028e12c903080b71c9c39d88d3104623244048007111e01e40ad821300ae32fc1ea84f7279a0fca02bc72727d1014646488cb110e0fd2003c29300a202ac17a888f00f2068402b805b01461c9c39d88d31046231c3ff88c910ae20240038d4b19720d641ea84f7222a26341c483f3234a075408482010fd24dd44c540078e4e1cec469882311a2220446488570f8609649a183f91e360f6c1ec83d5197e32744d4862b11f603fc00385110f0a032c8f388750186184c079c7452a21030e12c862b03864dd4aaf930502760782051c7270e76231c3ff88c910122ba43a3835907aa13dc88a898d089a0e248d2811f021220640be405b8e4e1cec46387ff119220240b085d3009a016c05186b5145632e4168836b06b20f5427b844b0712074c145816d06ca0c02051c7270e7623444408259206218ac2a28cca80b71c9c49e8b1b05a210749da4057911e014405580c301e61c9c39d88c900ae4f9c6c840578e4e1cec469882311921f0c12c934307f23c6c1e983d91bbe074c10493410076015c1a293e71749015e27482f501e2028c3c687fd0f0a1cec4688881119e1f841a4862b11f6001c02d8057059103ce58d8aff16260d7414889af0e4e1cec464886b1bc6107414591d322562c7c316872f04522c2c3b98b0529fe107a061c35d00f20a444d78727111e014405582f502c2173c8cf86b50ba60b44145841d06ca00cc0e081cf060202d40e980c301e64ed46c840f38e4e1cec468888111921f0c27482592682549c76d8f1b0c56026c01d80f307b60f6428885f11cbe1e8a061cb13160a4cfc58540518526223c393873b1192030c44780ab0e4e1cec464807900a24eac37f871b0862221c0ae8c9d069632fa0aec88f00f202ac02887270e7623240ae93ab11a2220442b87c312da36446a882590c563c6c2c484f107a653c49a0415d910e2bec58d8aff08561952028c15d05261c9c39d88c900a2030e9f38d2e80a30584393873b11a22204464888711961c6c02893ab045a29342e9841d01861722116d3e71b010576393873b1192221c57d82931636195421385d315e5030e12c9077002902ae447872700f21cec464880902b602ac058821b03a613dc14980f526f2092c46888811192221c061815d045a32fc65c862b1fd2378a116c29326f2092c058821b25f20a440f4835d05161dec01985350a3218ac6c893771b2d030e9bc824b0162086c4688881046e030c5248ca504de32e2061c293016223244358887062208b42b280c30b910c466bc826f1ac108de69f8d4b2abe08da0aec5cf1aa2057464e4237993a07b46a240ab8526223c11b80790156173c68b8d2f0e4e1cec46494190ba2335a11bc0790156173c44787270e76232444382371b22352c21585c8846f02ac03c888f0e4e1cec0ad88d111020c442f08a3b046e42c2188c5cf0e4e1cec46488871aa213ac0aec5cf13f20d74148828b26ee10443bb8d5681570a4c0ae888f0bca3474393873b1192215c69493751a5e3ccc4f0858511a2220446787e11a721e4c1a280ab27f23242055c13901561da499f8707062117960ae87270e76) (q (ReplayFast.packedGroup 6 0x1b9e3a18df31bda37a43738db2907f090c41f48298e3a1d24460881111162104a0d88290c6236ba47fc8ff12031d1c3a18ccc91ff0ab43a488c10a722044445825b108236546cf8dbd1a9d114e60c827108a6302a11cc861047123f66d987ed1b5920566c18b1d1986205463748f99562298447090be91ef0b3c1d140db950e2af45378a751e6a2aea034c0d901b6251c48f897d14a6295c372806891eb1c343a586be91cf32f41ea8c66887b10f48bd486391ce13be9d484ef081d01ae43187451afa2c34601806b1a4d238e2a085c290c71d24450882310c622b44718a6f1786300c5fb918b1815238e471911691e74fcca75827091e352dc4ee875e91df333c55e8c7b1ae605946d042ed85da462407180e70dbe06f2422d2f9108923b69d488e791ce14e2475c2ed231239c407188e981ce06f2473c86111c123963a487f710224d7c5e89115178514e63a4840f104614e45e883d51785238eadf88610a7121964328d948f7705343dd48e1950e0f5453a44ef89de29ba46fc09d11bd136630e933a84931d2c3a6874f0d7e092426c44718cce42c43a3870114f611c454040518e82199c858874700a22a020d2ce431ee639d40d28fb891bf075c781443d887a150a46ac44f295d233620688f2909711cc42544d382f2134c019450d89d6025c0bc850d006516a62d48542918b1dac3269424917b05e401990ed085121a612d88688ef309a4aac87788f9755643e590b09177509485a931481974f8c06548b98a8e4f1c0f995ea90f71bdc3a3887b198122d673795ae914f001c45384a3116742c43a28747114a48cc65648a7800e11144538f64893313dc24c9114914f1cec70d88d30d36208c45284b5095e460a452c7470e8a1f245e38ae3056a32a22f0c7450e8e1bdc3e58c970bc2323a451c7450e8e1f245e38c8f15c632a4035c54100d522761ea8c6090ef3d949d58723184d1df665a952715cd1bc62e682a4898b131439c868510461df43a390310de23d92262c8770e76234c41184c4912f111439d88d3104642c43a287470f9229f45e394db195113167b287450e8e1f245718a7d098a2f1a447c7470cfd22161ac862f291111c62f08ae108e229e23bec77d150121ee64985e1193d21e6391872718d221de37b951083cb00a40f2487595522a7c99f8aa2904f26bc0b488270a8521be129820890d3094c56740258eaa0092433cbd114de05945fb4865956a31bc66181651ad9126616681d309312186129825b162d163e4cc858f0856349a42fd3170782216e07182ef1e6121560eb8d84847314e41a0823890a735745f78ca11f22312a428c791081d13be1298ad480870274724403989de00e40d280428da72ad46aa8d83198654c458e417582ea2af2333c6d30cce394a3cccad514222ca22d5c5ab0f3120e646488cf110e20e432884931606119458c45a59f323d1c2d290588f1343b4019444f889e1e22426ccc3059e3042425c64d2bcd16ae9c694e50b5639b2420c8411929212697b91611529211ea0481e70bed210e4218076908b0d8403b883129a6210e05b80d1237d205e0d38816908330f45f08f911a7520fe3f68dae851b35741468ca086231c5c188483daba6525a41bc64909a70e8426941cb8082072c10e46938c8a1a4a3e0cd4f1abe150468d458983ae1f02212c837084a3552214c6c50b121afa212c425085234ca41bc4270852346a33ad10b0ce920d66f8882c906718bc416417598f605d46b944cb95fa325461e84cb1a4d20c61ae83c707421f32416c71d2109209e21c850e904b00bc26e94bc9043532494583ca90333c949bb8dae842b2aec5308aa1154e2a1c55a8a93042a29ba40bcaa7153a2ad44f78a92900b4a3c2a547fd8caa4ddc2158d348b5313742d447e98f923d92137c26f1aa91f963a2874719651f669bb8d948f9b1c5426983c68f971d143a38caa8f931d143a38cb08f7f36cc4f88dac8f77357c63d8b291b1a1f3466744d389a61b123d8c7b11a751ee69bb8ab489b7136c30a401796462adc6ac80171b0d049669e8dad1b6204946af47b78856357a3dac5530a311ece21983c30979069e75c9055034e3f9212acb291abe36346678abd04aa36823d8cd5d1b5e04946d547af8ac626423d3c4a50b951e8e2d983aa8f3f155422446cd85160a443664795a81e12323c9c57102b2456c22695cd052d06be0d7821e8f1b1a9410241d586b604a40f081d488d311a46d04785836a172a3bbc777043d112622884488023422c76e8f53200244040089108863b54541ce4315863a0c5484e47818ae2495a271c4e3005e13923bbc59522f51dce5eb82a317690a7614e8bb08ed305a40904705a0ca123c83146d589fa0c2435e90128da73d843dd45d9a0e653fc2ec46ab96da1a9c5b3448d8c86146206ec0dd1f11080e147863b0a3100067708e3d091a3c6400086ab04063daa28cc85b0a3200ca277c4ef1f5a3e72355cf79091a3dea340c555089119f627f889d043d14fe29e8edd21de430c7d790012536422a29ec53f0a7a15145bb453f973e14fc5b8437d9ee206bc1be40df81be084a33acd1519b61504680466794423992164ca6b05922d2a309d1592782263a236d57708da431a2f2ca6f18062f0c5e88c0b17ee076456a43498692013217ec3c705f9136626c80e88b93235c27545218e3e14822b6d1590cea) (ReplayFast.packedGroup 6 0x36ba2a7c999167106a6a8381a913061f944b2854f009a174c15687888a9f16245d98db118361e442a78dac8b1315142c4871d081e4da412c87d68b1322645088c108aaf1f942c4871d0e92103c3ba881104b224cc5668aed244a2b720d4d507035203fc103c983040e36343dd94a51b41081e4cb83451332081c29ccb0115da2b7438f95aa840f1f944bd871f0fd6230429c82070aad26665e18c1517a22b544bb8c02932f2e845c28acd16c2068c38f95c8927b302449e94c2929331746008c711b0914065c58b9522222e7a0d4c34d13061f9428089031292261c4c6828d03521c7c3a4840f102225bc2608840931b25fc4c5c5d31313155433a8984930f2ec45d68b3916c2068c0054985868a430a402c1cd039e0372280c9830c7a260449384bf0352201459441a98fca201458681a9162e2c1c2808541258d20163f2897b0e3e4a3c40288c3081e08048cb82590bd635f24c1c4450e76234c41188a51ec9260631e892712fe4b84a8a944d1e96198a4bfc5d30d4525f6151809d1e5925ee6a48c4b1ab22e14650897783ae1fe24bac71f224925ce56d8b2115a631c4565496f9eb6367a2e4c3970b9125ae5498abd14d62adc53a8ab112d31b2c319816c92cf2ee41518bfc91bf2a4c5308a8714ea2a9c46f8a6e83b32e5c5c68b4b159a07645b0465782f2195a4b2c7e51ace35f42b58c671b3632f46ca872b12c70d64a05495f98be361c0b68d26893f2e846338d9b093e2c5a091c1232b9d25769fc8bc892b71b443a2874716a925666958d252222347a4abc28f052a002422185da92ab52ac2e34953868a3fb237cc6f9170525466a7842b1a59253e6d68c11156a0d040d2491b87ca577a439c7e512351cd639a88730d9d21366d68c11109a330c78f8c6e87472c746d68c11109a36546618c6f04b20d041d1486d98222264436490992122a4a344c72d0ac618c434440c38ae6030c8ce93330a8525366668abb1ae231e40b28d9e913b22d436b460d8c1a1b2c30244cd913a32d21d2c35d0522176c42883e507c61d541d284cd26d521464d79351079a577c16e83c327d513be2778850925f22fc3df88891032330c6d38c11125e36aa4a4cd871966300c6c5892f8682002a146cca118962fbc6af828d1e3d0a266678c1b029a0a246d9492992524fb4497447f8eea11fa4a3c7e51009245e48b8a9c928b1c5c388871506c220c40db80ad09aa01da0c4c73303111fae3f288bf0fd6236a137cd831ada09bc3008d948f131f944608749111620443c44941941e008c50048ed964635bc6c390af1b351a5658e8d831ada42bc6ca4499855a230444588710e92204424c869526ee36c234ad377164631d460a8d9b07aa0d0434a449998de1264495487199924ddc6614465a2be2c746d38dad1ada36542328e1f0fb51fae42c887111da1fac5809375160d1fae48887eb26ea358a488cd411a9242bc6a748ed99424dd465348e18fca36c46b98ccf1abe36b463d84c70ac62442263cb29199e053463d84c71b191e26499878926ee2c72137c89904dd1e264999377198631bc4098d8284bb009ca908788802f0ab43f286d304ba005a3d4c7a9150d1d965938ccd1b163574a988aba8b4f103c27788c311c21ffc2d345e591f2103c431876488df10fc43288ef0e3a1794237890110c517963f288ed0bc924fe97c861700e11ee6460888b0f72103a49eccbb07aa3192483cb291a7a241c60d44258e3e0a346ff4149884a052249dc45100991a6e58093bf161911a62158c3c88a311442aa869b084a387487d910b0f822ca42348d3c89e734f46af8d1509e6368249cccc9164635bc6c38c751a6e0fac60a4937996a096457349359992329c64a8cc30b7e3282060cd6f1ab2030469b493399922c8c6c3881318e91ede3db8d3c9133330c1ea8c6e90cf0ab448088c311822264445892f10ce4ddcaf0492f9b5636b46d3884d297124b66998dab19862c746c1884d03ae1304343492b9b56330c63795d1182121364268daa925324a463745ab8ba615cc2d58a4c925336ac6618f91182116266998cc3163a31bc6ca8d83182202742c449278d8a1afc36f93ba89f309a427c490584d2240409c8049120a13e2492ca53128e26cc4be89e51e262862482c865120a23ba32bc4eb0cae1b12491d08d0d9d07c664a8ccd196607c465040cf9a662ad46378d95198636b42a083d504b6033a490ca93156e2a742158242923b34f46af89ef1b19246e6c18d550aca152a40ac7d90e3a20520aeca87199232546508cc302ba2bb23ecc8f9114221849cd479b8ae217343cd476f8afa1dba3dcc7b904b61f646cd440f881e14e40a647b98f722ada48cc71f217d0d4606680d906a201a248bcc4b1a8232840b28d4e922730b46378bc318be24d463c491186b2204423f490b98f6306c6678f911b65219e32893b10c5e36ba265cbc310ce302a0eec4cb04d2242c43081dc921f1d1c85f490d813a0b0a485cadd160e2bb40b28b16921334b464a8c3d02ca34822d3c2530b4d13e65378a9314c213e455849078f220772482c71d0a7254cc12988010b4f2b7458385a715d9240e6d98d3d18f635cc60d8b291b1a0fac66748158e722052035c2690b1e01ac69e8c1b16521e4404e8f2a8b1f09a438e87391bdd01fea4582ad0f6218c445088bf118620fc4568859113257842c7807f1a35))))) (q (q (q (ReplayFast.packedGroup 6 0x9de6c7810d1969081e22284cd040e097e56b8c590a3a3142103c73b118e1ffc103825f07aa328a12fc8d1110218041ea877c840f35fc9128caa83032e445638b5917120d545cc411f823e315c3948c74823f1cac3968d6e81e3299c5bf8b9112f22b1a00ac015023e03c40c080070e2e081c3b5951f06d6051a103c00707461c743c4418181e2047c00a835f0e2a1c4441b8429013213541b582ed0d820ab436488b30fca2384a75854e81e303c40038901023e0e8c0c0871d107e20a4461841d009a485c420842b10a629342e9890481e3047c00a820704be03c4388817e84bf0dbc18783b2840f047c3ce855712c907765d08b7916c22b342a09548823f00540ee836d06e20a54103800704be0e1408f4207ab8620c20eec01506da081c00381dd04bf1dd42f74207802a0d8438a95c3124e0e7426e8207002a1c541b0835f124e10bcae1829506e200220eec7170302547c2278a4d06de07720c0c00707d61f3c0c0408b8ac63482035cb7917522e143548bb080930cf4ae44015802a09dc3d28498802b09dc03587a5002a04e420180490116051a0a0c28d03521c7c12f408b8c7a022a024c13900920504201c445069a13147b287471c061aac20144c58e763d9446487470e02215c2c58b5084ef01ac3d28277002911be1348a6505923eea13bc161069a077434e846f11de132c330827688df05843bc41dd869a05840ee80070743240447784cb0bca0d0470041dda33a0a3c2d44181800e31e42c48b2680d701ac00a813913061fac38f889280d700540b081810bb601ac44b846e80d71a7402484c500d5060600a87a502c209a4ab2816902b20d342c981812b9a38d4147844d073a134c1d0874f000e253430e84cb0bde0ffc19f906918e9060600a85930f4a060422181612aca153409c80490b4e18f4970846d0e321c843a786c70996077446f46c7869a256c36387e8912725ec5804521970a2de40d18b390a422b32441cbcf182648945e045a7869a001c480890307d60d1470085a683b329ac0ec8ba084fb2f443a3827c8ffb365412c8b1c8faf2f0c60a8c0b12d22f823e7c903127218cc36583ff1786302c0b68be087ff0cfc36586eb115a22bc44d889307fe4f6c61647a5943a005600a837489330ab434e80f1114e1e2470d849881e31a741568e3521e61e9449a87471182222c3dd80f11abe1ff46d647bb970a2de45d68ba90b7e2e323d2c4450f43386c7b2479d888a228c7b247758eea333c63d8d5f06b21c7c1444775869a0d1429c86f99c02097a078c34d068a03c429c46c79eca1aae1a28e0283872e0c0e18b8a8c3b001c6d98791029a333c3638c1a87d70fac59c45ef930e2eca29fcbb10fda2ea213ecbc317a22b5413e8c0a87ef2ea45c68b6116f22e142b1874724950c9698985fb0bf21874ac041a995aa0cf4192408598ce366c3fc8cbc802b541c0d4834d002a1a74042830f000e213448082770a7e293420e883e861f021434e834d09aa0c3c13b83f70a7f144424c430f8d3a0d34222830f1eca14463a38e11068a100e19e8bce87ef15cc1cb94bc861f111434e834d1eca1d1c7088b5f06822caa16cc65117310216042830b055a24d43a388bf10da222442c9377018109de5d08ba9159a2d840d185ee810b1a741a6871b088a1cec464808505b20c2c450887b04ee3842185c5d317f2293216cc71b069a0b64450887b068a384216cc5d3149a07340e7801d28220afc06e4085888a1cec464871b0d3a02142188b4f16b22d445ad85bf16a502162e9804d0aaa14f47108f64802b541c0d48015000e021407f8146810b001c04285d3028f0a344cb871f028e097e0038901081e1e4412c88e72a5d0216003834d0d4608cc16c8a4d010a097c0e98aed16461fe456e42d98d46001c480834d051a1c7c4c48791081d097e2b98a4d010a07340e7941101ba0afcac8802d1d8108ce5d08acd03462db429e85c2802b06a431e8015011713544934015aa0e43cc00a85d3011605064cb8141028f1f5c29c4141869a38d4078c0ef1abe05346678da10e3e243a077c34501de09642e183f90f82150440d871f08623252077cc0b18ce366c4be8d2c8117541c879834d03421114045873b119e1f843b8805b12e603bc1a2865d1c223d92077c4450e76233c3b8805b0fc20d344b9834529f23d946e982cb1d2a381a02dcac315962b1402d8abe811711140d49507002a570c31e808b051e0a54114874b218e0b3439d88d3104603bc12c895324760fcc5e083d5179d03be39d88d3104623243f8893d221e2572045c4450e36174c24495c30c7a068439d88c911a2234c46587c31102208c04585ff1c6a0a3c14a8927077208a4ab685f70e96074c9c190c7059a4eec185817101de4d0c12c83f726823fb437c81410c560fcc07881cf0a2208cc72f8403241a39ec73995fd1d0503be5cf8b3316863c7c5ab408baa4e0c3c5ab4015a1e6570c31e950703521a8c309865f1c6a0a3c14a8927085e08a49a581170b0a073c0e0874b0e9a1d3c72f90c727760c2c0e081cf039a1a8c1a681a1002a38e4402944f1d863e24045814701de08943ce87a10f4a220c3e782d91ece52a4303825e802b1554351853f002a1aaa2efcb9717422ea45668b8d0e3a09642ef432595da2b741928b2687d72e5c5d88acd171a2d2c5b083eb16f116266668d8b12ee) (ReplayFast.packedGroup 6 0x365458e8c6f10ca05841b785ab0e7e088418c81d30b0207040ef442196c22bb465e8ccf198609642d043eb96960efc56643858746004c0a383a107d60a4c1c2871d0fca1d2440884c7080727c41facbb106aa31e21c2cd95163a31bc1c28d8287d70e8c009814707420a4c66689f119850efe4098b96864b1b6c192846d1cd10e8e009800707431cbc32186db0d8255dc1a5c34b0dad0e2e156890117622d2c5b08b8d170a2ea431883590b0d0e1e14a86990df90dee392870286d71b5c13ec4a50d2d0766863898f0d3255dc96d414783b2004c1bd814703b2004c1bd872f0c861b6c45a889d0d2e0c9434c8475093a0ab41738dc507ee09f46678b29029a243c6d0427d855a0d3413e833f06d61d1c7038ca10faa32521b5c2ad04fa0cfc460886d26d2222c3e08655085632541b58c3c85cf190c39795ad05da0b9cac6802d0b050dee39780070c861b6c45a889d06971a5c25283258ada1a9215ad0b10d0a1d1c4118b2b16ae0ad456042cfa1621a1441188a4849f306c6678b291b66363416781d7067a4052116c63110590766116824f00261cbc0ec832506770584526817f233a18ec2278580864b0d341d983a084df218481e41d9845a093c48081d904de0c941d1871d1186485c26384f512021c7446087e1111609f419f865529ee4da2192c1d904de0d3448080ff12060d142e982e38aaa19d46a1426f92020fac07f85de83b30d3448083b311de132c0ec833f1c02218a12bc34d16722ec45b08acd03462e5c16781d72029093e003822d8026077636d872f0c8622d434b889d03ba129435241dd931e0a6caa0915880cf2de45cb8ba91762019c5c240c18c6218cc5d14015992a2bf469b89771a4d004e00980070182005408f8293027d04ee6ae8d3b1b3e36cc4b783f4823f047c4808bb1175a2d2c5b08b8d170a18cc1ac85630e3e44ba060c013018204ec00a41819b5636b46ca8da718de25a4699416597522ecc535871d03b904ee149813b027f03cc480871d117e222440c40f381e6330a09dc2931742258429f8b4b16c22e3420e816505a20584535410186fe54ba079cdab1b5a369c6378899045903060098006815f312c63a807581ee30f2011c2592865004e057874700ea047c00a801303020a4c0118c6f106631d2011c747055a0d64011852f01560b340e983bf10221d22045cba90ff2369a011c3590e8e0ab43dd80f30046230445f888b10b20304317940b0696022a011c7471b2a28fc58e8da71ada290c6d68d330ac615048aa94dd280a008c8979369084210b412782570c0e04ec31b833b23b903ce1ac8747055a35646a78d410f82355431782a30862496489788010b3a0e2a057c0150026060403a82930d3a0ab46648b61185a329c6618ca1126a18bc151856309aa14bc05583252aee4dfc7e78dfd06f641ea03ac075088a4fe2055c4d52ace17e438987511b8901d622280150302004c14980af0156307c03a8c22815f060400a8013088a0a4c39d80f3015e23245738ae523f201d457040af802a0604009829301e6111439d88c9110e040403a813f109e328c8fc8c8c80eb1cec46888810a5e0e1c04b82e30b8a1074a0b8075015e079a09fc13f088a1cec464869d04de1e8434e867f039a09646f8426f950247e453c4101996e4ddc65a40f3888a1cec46788950d3a32645a88c9b054618bc33486c902020afc6fe95108027060400a829301e609bc156801324e2047c3f284031646258c56e44038fca100c40088910926315c62f842918cd124e08f87e506b2124c24c84b9281635ba25cc7e5023e0d64214849289330d645d08d9b1ace0a8c317866b0716168c8ca4493a816361a201c11f10d623b431784a918ae317c8578c6680271f945768cb3194e330c65e8ca10c02251ca9c820100250dae5bc835587aa54ba13bc0f71929060613b871706be00540c0919d104a16a41688053078d060613b8357002a0a4c07987e5023e0c3c24981810e3a0d5462b8c5f18ea2b742b590af0c5e464a1aac36b023e0d541c2840286d7047c5a5836b172d06066c181811751124e08f87e5199232cc6538cc30ad6502a187c30f197909de00a82930b0a0a4413b8573233a209434e847f076606842e98161009a2934145841d08aa073401984e90a5e25c426a81170e1617fc3a687550a0a1c642d285350c5a12640a688990ca22234443883b115a124c377834507b11266222873b11922344443888110721944a9384cc88ff0a4414582fc870f33045ac893712a509de00a829301e6081c38e87e504ee0c3c1c38c5718be2b74214c56b0c02075c5f84387861e047c3f2835906aa0dac1c38403960e2c8c2b5847f24490e1e08f830f06aa0e160eb836f84b21f9a1b5c71d175a2e34566862f09d90d561ac8d87161a2e5c15183d504b212e2187cd7d17422c5c0eb808484ef20cc66442079b062ea46618181963a369c4bb8c6e81e7060407984450e76232410387450da1081e4038c2081e711141038277088a0c3c0798ae304b2254c658430f888a1cec46488c710121ffc187835509ee48940eb8b1086ab48946bb430f81e632a2103c20704ee2d545a9851d158109de3a39510840f1c6c5c78b57170e2e6c8da87450ad622120c0c015052611140c0820704be09dc1ac89371e35097e12f8c6084ef09dc39d88c70ffe0e1c1518f291631)) (q (ReplayFast.packedGroup 6 0x2d640b78b5a82371cec464871b069a22843a287470a222d52077c29300af0d3471a83a321621d143a387c9178e0d0465680571841036e1498980818f31e49128dae80eb03bc657800f018e0ecc03a80f3032e046c15694970bae036c05886cd005e06a44f540db81b624ac0f8825b081d07c61168d9e8237003c07983b31f524fbc08d4197801e01d4079872f01de031c65783b3032e0ab4a4b85dd040e07c4366886d044224720f8c47b0c8a07c42bd84e3095e106a110c8ff01b5081e48b894d12122194938899083e319141a38719040a11d4204814921b1075e65095ab1895065e007807501e60ecca4b811b87de175c018811b0bb903ce1d981c902ce0a847b8808717761b34336878c80eb003c07780c7195e0ecc0798075292e033c2eb8731032e02c4366802f00ee0dc4a21840d2a75065e1d9869d1c321ee2067c3b306f901d61d980f3001e03bc063869d1c3232bca4b810b019e083448e834503e2245441f936907aa291c03a87c0821707240b382a10d9a19b42aa838f069103ce00780ef018e32bc1d9808705260a3406d871f114222442f7840f04b636846cd8d9f27b6319a077c0490e620ecc00780ef0c861b6c00a81050d2e402423e83ee81df003c02480ef0766081c3f2949701e60ab408581d70f71042e156869d292e1f941d980cf123a2484106834521520d34366802f0c9253a41a980d1021e042c0cb81a6841b2eb45bc80f71709081e07987ca83af02c4366802f04ce06a61b88076828f223c0a0cb4f16a208345ac40f3801e012439883b30c7a570c1c6829307de1c6400f8371108903be39883b30392059c3c08f7117761b34197866d08161c542d687510d7d012600785d707660a842ed40138e3e1504a63400f8026003c077814101de004c0798013001e18ec3988049000d05060828007120205345948dad0e3a42fc6d040f398f6333c5948da106de074c0eb8dc11b1903be07780f30026003c08289010842050415683f50e9220440a3835513e231ba0a3cb4b07d60a0c27b41418b9e17341d982690d4a386482a886111f1041632186db002a3102079c0ef01e6003c0098105028e06a41498140835318ec51b83712611051e08280ef01e6003c0098293068a05041a689010c764c241af811b05c5043648091370e3e0a32082c0ef05260ad2079c00f0c76004c39880498db6005486380490d2d03be00780130e62001c32186db002a1a5c62090c70093012414985b12b0d012623e86db2012190c39881430b820a5422d40158db655dcad9400f801e100400780490526005448084210146100c07940a3976208b45d440158026012400a800f09460a4c18787e5040e1c743a4842110220fac1a280ef2b9214e200ac00f0092004c0518293068a00546168c3d18de1d1c38e93690a82319a00ac69d068a005437882ad127617441d98e1b0fb1005618787e5040e00542a085ba8147003c024801316962de41498acd16c21d1c5d68ba90e3a230c07b9217170a1bc41df400f8092004c00380a3020a051c27484a3052603bc0078c731856264c56d899518ca31b462e8c490e4646d412c85650fba3fb4a1988d111f60d0c19c83d71102180c932862a801f1c9c39d88c9118e20243ff810d001e489427b88551641003e393873b11921f0c3c588d31046234444088cf112a215c65d8cc715d626b464f8cb104b209342b292491e360fe431583db001d04366d2810d1981051e0518013028e06a49d586a718e506a63e486f110f504160518b5f0e8e2d245d58147225a2e9a077c2930d3a1cc42e785710b9a0ecca3c838f27de408c148828b06060bf43e682668147028c003804900260d1408284a305261a7485887450e8e38446108e3b01dd04160098105028e1a7485885e11c360ecc2e882a4828f0a4c02441058146012400987310ae21bc4a3c82930d3a04143de8147184104169d580ef8e8a1d1c6fe82a31959028e003871b0026028c25180ee8147028c0d48b45020a2cea0d4c72722363d94468874711022d5c37a8ac081df08843a3838481472d3c5b88ac301462cf2024c049000e03bc60d8c7b199e2ecc3c88db3067a23da077c0130092001c15a834d068a05040d485cf07661be2024c04901de10060a68db118f6333c5d987910ff503be02482b5002603bc2518999067e100421485388803012415a801301de128c4cc833f0fca173c1b5881481df012415a83450026100429c834d0e6210a42bc947921e603ba214c30f11261f9412c871f081d100602480130de20dac2ab830e856b0d345d08b4b16c22b340d183d504b2178c6f384011c09012615a84290e36012440e88bf0e8e32ec5e7868d15d5012638d88cb100646d44418d99198e0124590442996be2e7c5a480a315950ad60098731056a22cc2bc861721620d3428886ab0d460ecc0e087a6874708843a3871b070b22fc46593ab236a2d121b5c63d2b86235497085cd0d4508865aa81478e8a21da009c3a30442004c0a382ad06d624041c584210e92208c1c2814d0f220fca1c2c901055a0d1429c95c907090dae39786430db61b04abb836b0ba9051e1498146870b2e846338d4f0e3e0d52110c3a3028e0a4c00983a112020e14397842104421c742148b291b42053485f442980261cbc0a383a3070a0e84149890108420884201c71d080508868ce85730526) (q (ReplayFast.packedGroup 6 0xc2c007802d03924d5c0f5815b25f206b44bf831c806300b400781470062053407941d796962de45d48b8d170a2ec41ac842b0d11042e145829106da08a2079c10b001e03cc2eb410b801e075c34e883d0766042c2eb4031801e00b4a4b83b30d9a00c4017801f00e301c43a8850c83af0a4c0a3c02d001e051c0eb86170a4605340a1937d2b5d075e016814703ae076c2eb41dd86f64fe20edc72f02fd075e00781470e5e06de04385d6835b1cbc36d851f03b2456414d41ab9a9e36546cf8d6712a2076a0d4c96b157500fe533803f0496199a0a6c731262a185c4914147801e0ecc0e48147029a1a7470d8276829b003c1d981c9005a20f41f785d70e62185c36784730bb9051e00783b31c6a0724016883d000e0d34082869d0bae1cc42bc93150c2e137462a869f2046051a082c63d07de03f626e857f11ea06da057c0af17a1036e60d87d7183102be6678cc907fe333202bc7c11abe356402b833f054637d46fc949527a1004e6c68d271a92004c6be4075906634da02bc7c1298e357a01fcba700ae573c5b9402d801e01d40ad802d015e1cbc06d803f01fa02c49bc80f508d6086c125802f06c204d40e987190c8620bc91085d1035a0a9415687e50b3503f601f800f00ea02bc39780db005a1f9407e82ad029a24ac45088c31036485c03c81048237333c63d8359051101e608d822d00f231e208dc22d199904165a58b6116723e445d840fd82b64be42e785d30d6a1a941cb8077015a4a342339420807f003c03a80af01b600b407e8105023600fc6d687b711f900fe1a282ad0fca06840ff81a9055a1f9446d885d1186465c0eb81ab007e32520d5c2ad03ae245444c83d508d1041615687e517662de45c28ba1175210ac1fb88a9020a0a7207ec0fd005a003c03a80af01b6056c2e78f7107420b4420e810d035606b63f28ccf18f636346d68db31ae60d6438e863117c906ae3f281a90e3a36546c18d331ada1db46d541a9868a06a444c913683531fb49b48d3b0a82367a086cbb316f22e845cb8b8d0eda2ec207ec02d01b61f940078075015e03f415688c1113e053446192171082244c42988db10ba465c450881b034207fc086803f06b20f549148288829b036c057872f0c861b6c00a86d7020a1a5c352847505cd04365a58b6107ee2ce47c88105176103f600780750b9e00b405780db0fca056c07e81dd109a1c7446088c3081e1fd444f92170496210410e82171226026c0e9941309ee2f4207ec20b1765036e0078075005a02bc397808701b63ea40ad829301fa053431d87e5051a1c7c45088c3081e22b490b824b042e17540d4890b001e1cbc0438345021a0f4c9cc875e835318844ee81aa829b003c03a815b01b64be40578fa90c7606b400a81f10dad03f63f2825b1765036e149802d001e02bc39780870fca036c5d9814d1abe306c38f92c081b700b40078075015e1cbc04387e502b6068412d834501b500fe659803f1999036e3f281ff05060a8438f810d11e6230c9b4840f044a0c7c90b80fd0a2621042a08a351462476a043c08708260db42f940af805a003c03a80af01b606a410682ad199e31ec5d98d8d1b62357c6d692250e56159431784a9100108360d482ad02b61f9410680b126f2086c12581d3054a0d140458833199256ac63a408b9986022c63742a596961f9c5b0420d855a21b4419824c83531a743f280f5035224a438e892e81b7003c03a80af005a1f9407f829302b60d34152825b049a0d1406d871f1c1e312c146846d2679036e1a2840f1186230412587ff0ee20874375809b0d921b2c47282cd218e031a057c0db005a1f9403a800f0552083405780f79a7a357c6d6842b048502be1a282ad03ae44dc44c80af07aa325407b8cc8841b0ab41068ba885530aa434e87e502b6173c7b882d1083a0ad4121cdb1048636b215ac7e5056a0d1417687e505c62592176c71d1c1e31bc6d38e3b054637ea171d13726d222642a08f8d1a6d0ad65d6824317510aa63f282a904ef0ab446187ff054a21b412d824d050602bc912827685530d3434e87e5054a262c105cb4b16c22ea41058b3882db23cc38f86f318962e146a78d5902da346a06dc00f00ea056c149802d01b61f94152825b049a0a84141871f118623cc3ff86cb018f031c666424d999231d46ac824d18290a966678c7b176605346d88c1b2986468c2ac42a18c7a1f94141871f081e230c479824b232e485c364898f0d8212fc16688e51b46026c2b294d90bd50a0e6508c4b17de1f041ea8a1084b72d2c5b08b85167209361ea82218e3e4ea206dc02d00ea003c043829301b64d5c1a685ef03a62634103cccf18f61fe46d840ef8e3e0d148aa936909223aaa016c00f00ea056c00380ef25f206b4016872f0c861b6c00a86d70d2e1b0413d8207020a1a9435682ed093a15a2103c6431f5207c62ec8324835b056c97c836108d6251202bcb9923a62e6a016c00f00ea03bc0ad92f900ae4de4235802d003600bc0e684168353056c97c85d301ea01341cb82a900ee1e5c056870b02f21b1427d84fd0cf9065e45087450e8e32a20c2cb2f22222cc2077c00701de046e39786430db600540d6869681df01d400780ef023605be2f090b082371a742e784451ee2056c08d82d127f2107439d88c9110e1f440b78345274a065c2e98184832f32dc8148cb482df) (ReplayFast.packedGroup 6 0x124057c85b223e45da024c005135e0d7434e8295051e1964009871906ca1584879834d015e0f4c1f28753223e431c4c782cd097e527c1358021002a012460d8b290f220cf47904049868a0fc440d881f0fe21dc488784ac8043111439d80490042031e222873b11a6208c46787e11192215ca6183f107e656741a2858b040225ca057c005135e0d7434e8295051e1964009871906ca377c9a881d31d0a0b343af86c9015e005405dc0bb1abe306c8938d8c817705b43a286ff12be35f2057c71b088a1cec46488cf0ee2016c3f0954301170c344a4405b8f86016c450874516de2cc49858b8e80c74e0ca4883ca80270014007897f0e9e377c9a881d3059a018c003948b002a04ec06d80130d0e130419e89751a35018e16681d30e4223d425f804924e200540318c1b165234f46c687911219018e938834500b2531456a8c0b04e2170a02cc7ef0fee465c45b85eb0dde35f42a08d2680931cec46488cf0fe221ac3f08021005a256438d897312921d142f5818b0e7900b61a7910f12ce1cf42f54021919221ac3f88501221e0614599400f800a0ecca65956506ba0acc007829305ca0c0c34e800721523f94164834502e9003e00283b306ba532c159827b009e235c42f863d001e04a424a8718801f00141d994cb06ba0acc02788d704f6217c007802102e6049c0164021800a0ecc1ae94cb009e008428a802d8e9e0f2a010c00507660d74a6582b304f626bc2a18269009e235c32e872110be003c174863d069a02e41669565027238d425a84a5097604543a5874d0e9e09240e9804908de00840168906809309a41a6873b1192233c3e187f10fc20124833805912e63b6c4378aae80b309a4a6280630c0a0c4c1a78869054629c2024c8cf0ee223243e18a650412016a016c17d067e55ec8508f3709e24292010cad514de094c0314015972e1d14290400f84f6013c4d786a3087a0162002c00f0042056c01680150c2e31540029315287215e4398915b019610bca7780ad04c614242e8855c80430014016800f002a4c5426884a327c6185c1d980cf000e1b341f78735004217ba00ac00f000a00b400a804902b64be4057808b01ea0a2c14880330e121752057c00f005a01240ad92f904c200543978005015e05fc2ea80fd018e056c0e69227260e02ec10280ad09421422063c39729de08740638467251a029c23c868f01d103f607e85d480430ab400389010042213207ec4a5095e12d406381cd260e02b428440c7872e1cbca77821d08ce4a3405385370d2d02be007804902b64be400a80051f520de42ea4015801e00140168015016253cc41e804923620a2c148877b03ce00cc268953b0bea10cc8a3401580920054057800712521c74480892e815f003c016815b25f2001414780af056219941b081eb014206cc1f740af852a003c002802d0d46056c97c84b503760fbc1e380330382053a018d15b25f50056002800f005a135441b852f015623d441e81eb002a0ecc0ad894504f60e74385801d886e505a00ac83d0a5e041446b870b00a6505a002c00f005a00c400a87310af24c5430b8dc1000a007403c908d0b9617440e092270732081203cd5af26fe050a00ec005002a00b40188617262a15e42e7873105261a7400e908d0b9617440df879e800b00b400780150c2e4c5425f80310af2173c398815b00f202bc003908d0b9617440e0855509e619d400240afab5e561c0a14079802a00b400780310c2e4c542bc85cf0e62056c00e908d0b9617440e581c10aaa1a8c22492270e2a054a00ec02d001e005430b8c55006215e4398815b25f2098426d915b127e193c1318407028e1d7c19586c10e2a07349134015801e00c4016815b25f2005400e80790116031c2ea80af0e5e03f4145829103ce00cc23384752b1d03f60078031005a005400e8079018e02bc39780070baa24040ad82610116067c15692f9095e129425d81ab05160a440f3803308ce106c08584d703a2092c20386e307361d7c2ff9400815f001c09f80ae818f003c0168031002a022c0ad92f90109022e0ad92f9005e07ac9ab86cc810b0a2c148807080f30a4c00a401d801e00b4018801502b64be42e9857305260b443529579003a014c01983fd0cda17d42fd85ff03a601c400389010cee1a940268555057e022c38e801f040e021433a9405211630f41518d36803f14f41ec9100802b005407e801f00f102be48081d716c101e600382ad125624041c580218e92208c03c401f801e0a3c07e802d0062056c97c85d5003e0e1c14a86d8803f003c018815b03960d341478015000e03f415f811f003e046c811401f802a001c007802d01fa047c057803102b64be414780890baa0edc48084a501b6046c1f79227003e0c441ab871129a609040e981410d921d7c1e983bd101620344018771018e081c010824c8283001c480816d040d046e00380db12024d5c14681d30e3e046c461833f242e4da44208541010903f6016800f0062056c04492f906d20c2a079c40529a5005607e80f3001e00c42ea81410e5e190c36d889d002a09f20a0c5d5069a056c34e81411c6a171c22c814d260e0114811414d839a073c10e864f26c2186c05b41418f7607740a040fd801e00b407e8030811307ac04441478dbe1b7407440fd8c7a056c97c810526ae07ac07e839c81e7003c016803102b6)))) (q (q (ReplayFast.packedGroup 6 0x3c1ae828f0046001c98b948b10b6074c01680630cbe01f415d80f50e1a4d341e28e7111d101f65c28acd172e2e341578ba080c70a3c1ae948b005a02bc14a834d0cb24bfc031871900fa0bbc1e483d30eb60aec89b871f1c1635246a086011a9d01f606980b280c72ec45d98bad0d96031a016d271083a11048aa869b17de357c6a78ce706821eaa011c015001e00141a694cb07660d744d7863d0106197c351802324e2018c0e98fa325fe047416682e9005a125c4c7839d097e133cab681cd048207bc08f80e900fa045404d813318162b546018259058504ce93882bb05f21fbc3fa9197103e17ac91d8b0d04b235f2016c29500590476798813b0265031e0638b3880c7001400794cb07660054041863d0cbe1a8c011834d06ba26bc1e783cb059a0ba41e983e50786018c4c784cf2ada188c39b807d0382073408a809b023e047460d8c0b15aa05045fb411f869a2b345c68ba1034604fa031c00f0c7a020c32f86a3000a0d741e782e9135e0f2c1f283c307a60b34a6583b3002a008c1478295069a1b2436e86472c661d643ae8a950a06018c04d91ef023e306c6058ad517ee2ce40a0c345027f0964822411f818e047615d94c314360be2063cbb3159a04745d040238c7a0a54a65835d027e1c64011911f1d0a0f94798875f005b191c0134023935e0d7431e87190ac2111439d88d111020f3c1e582cd05d20f4c1f283c30046263c25f84cf0e6e01f40e6802d018e234c41188c9298621ac3f8910f0a01008e222873b11a22204364811f0046031e063810396662cbc5988275157d008e46988232986040c5658023173d040e08188ce827f0d7431e813b0e1e197ca6589af038207340e784b50282074c016811f030604fa0a0c70f06ba26bc1e581370eb204fe24b839c82770f243ac86c0805b111439d88cf0fc2232443587f10f860d3416682e9023e263c25f84cf01d2045404d813b027e00b44a4933917d904ee09d935f01fd047e16684450e76233c3f088c90fe21f0c36486470a06026c08f813f2a8625cc9a08c08827f2ccc9a08abe823f047c09dc33d05f1047e19380ff972a2e2c99f8b9e8107003c00a84410ba90056002877f29960ecc00780ff0ba61ad4065869d009a120c38588d70896011428485070336073404184bf0966000408f8015093d047e222873b119221ac9f4808b961e2c248888b02801f04ec0278005001e022c190813d06ba1cbc14982b32aee05dc00389af027e05441cf846725ee047c34b413f800a04ec045800f0642175c09ec35d135e0a440ac859e82770014007808b02ee001c14994cb0766522c09e813a823f1b2408f413d935e0b441ae82930e5e174c3b0411b9ada360c6ca8601023504ee09d89f1055a34cc6d68b1d060e365208fd48b027627c408f8d94824704f4792411f9a6636b43fe8122823734cc6b68dad1b0606746ca4105a2be36aa045c00f000a1dfc00980cb04f6016c36b808b0d49016e1ae805b262d022e39786db094a0b6a009c0050efe1cbc1ae863b051e1c6405786db0dae0764192400f800a004c1498291001e022c07dc007291603ec3dd95e110660602045c35d05260b944e882d71e620f8c0fb8753005e1b0c26f80d506a617b2033cbb100ce2ecc3658bac801b0a74033800d175901d6b2a86c2801f001400982930d3a003c0458007291603ec2e9804d0bbe06042138074820326243c8944e81f7001ca45810d22be0602045c29106ba0a4c17289d105ae3cc41f181f7005e03ec6dc835325d6022a07dc02f061217b44d2867b0117035424385d3009a55e410f405b90b612ca021d4c307e62b5412c8c0a802b2c1ca1e8b0c8027003c002835d069a004c1598161059a00540218373057638047018749224a1f8c60a910d1785010e59c8b85159a2e5c5bc81a30e3e1d14021401586ba0acc0b08139002a0dcc1a684450e361cec46488cf11961f8402d89490e8a228202dc71b0d5622fa00ac2cd088a203c3f88857002a443c07d82fe802b2cbc9ba8b2c80270d34002835d1c6a43cc009805b051e005442d9177000e3e8c0fb948b005e139404580fd8576024416680f587920f4c067ce0f226d022e1a6829d16722b345bc81a31e75016e009800521e638d41a6835d072e016c04580cb059a02449c196530795032e1ae83cf1e6212ca045c34d16722b345bc81a3013a3cfa02dc34d088a3d943a28e1112da1acc5fd40499bfa38441628dc88043087c25e804c802b001402d80130042005431e865f051e0a5471a834d06ba26bc0248719081a018c33182cd012101261a680050e961d3c8638ddf059a3e8c04840218c7a197c20e835d088a01241e9874f0ea61c64863898f0ac20b3425f802080b7004c31e865f000a0a3c14a835d092a110ca8a87190c26198c39082cd0e9e38d41a68ddf0ece074c02d80910465016e38d873b1192233c3b8805b0e76233c3f088c90fe215541a6808b068a0d3c887898521760b2c24787728123024460d8c7b1b620cf4151906e81230d147ec8e1120de383c89281011785012687983b51bbe4d440e98fa3059a01241a6873b119e1f84045873b119e1f84464886b0fe20d141a7802d221e3f647c78f3f215a0b2c4b380910e7a046418d837f01da182c2f340498e76070c46487f110ae443c597917d1659004e002835d0d3a196414780130e32) (q (ReplayFast.packedGroup 6 0x141cb8057008a1dfc04d872f0c861b6c1a5409b869a43cc34e84451eca4fa46ec8049158e2cd404e8b7280af00141ae89af2b6205e402b4081a5c605fc3a585c880fb1cbc8b492d480af0f2436284eb0eb245a2009c00f000a0d744d78293052a004c8bb81f3073a015c268843b004d01d65d88b85159a2e843a1891880af0a4c0098007001e00141ae9177270626bc0f9839d00ea0a5414786d90efe0ee421187190956001c02380db069a0b349a680570c3205c4196874312de1b9a03ac293069a0a5405c94ab02720dcc0b084f904d211bc15d826e808f2ec43a18520808305442eb4013800a0a54147800f135e0d741dc863d00261c62011cb7917662b345d081a311c5004e038874d2155003e007800506ba008c145829117c626bc00980b1008e53f43bd804129060f0c2ea40418792111c1f192ea8027003c03e800f000a0d74009802300820a2c148877f17c626bca6583b300ea175407d872f01020f3c1e481e907c600cc23384750d2e1b8420395ed01d10206a41870b010205ec0f4840703721ac2040c72f0066119c23a86970dc2192a03ad4cb05160d744d782d10ba655e421b85330cdd0106145800505220d744d789d1062e0b5c0f48759006605e487680808047003c03e800529960ecc007821300261dfc4d7834d0176008c01694ef015a014caa88406805b084c14b85c90ea6037a011c00529960ecc1ae800f00260e5c10985c70efe01042c180b30046073432780050b8e0e5c4d7865680471a741a682cd11ae0114016802300920aec02b8074805b026c01640b38c861b6c36b91631f65026e1a6869d009219fa016c37b00590106a6585c7072e26bc04d88d702f2534c059821d00824d8405b80d50ba61a94ad68487009a2fe410f40b3842219ba04dc1cd0c9d01662648124802700141ae800f05260a3c3bf8be3135e0d3400982130c7a016405d809b0d46190405940bb87c60ba419a40b38c7a0a544d786a30562199432f94fd082a4d643a9898e813711041e184ff236e133c0744013801e004c03ec16702b6175a02dcb39170a08845d94013800a0d7400782930efe084c02c80130792431c33192d10eb243b202cc63d0e5e1b6c0ec82d2802700140078293135e0a3c14a801300b6008c1668213069a1dfc15d92710baa122403a82fb01761fcc3fa86c90fbe207c02b898f059648ec3a28ddb097e237402c8d8c80af0aec892871f00ae312a03acc0b17ee300c1388601046e306a011cb79170a2ecc5cb8ba100461c7c3a2940480b70a4c1668445005a1cec46488cf0fe21f84368874512920d3c8878966805b1cec46487f11eca1d14598910f1729004e4aa8156802305440af8032801f00141ae8011056655dc00789af0026016c397802d02ee0c8416e813d009e1c2c2eb8151073e119c21b92f721da1a4c34b80b30d49016e009800506ba00441599577001e1a7401682e5000e522c1b9870b06060054811805b038a175a02dc1610eae12da016c013000a0d7400882b3005a09ec02d402d800a2874ae04013800a0044007829306ba0acc13d885f104e0dcc02789af0bae105c21d850e80230044002877f29960ecc007835d002605dc1498007005a0f3c1e48f31223e0f8c03a83cf03a601f415683c907a605dca45808b226d01d61e9948b0ba6165c35287530bbe1a442f89235013500b60bb829329960d744d782cd060a0c0c03a802c81671d4c5f483cb0a0e141421b81ef078500b6156817729161cbc2ef808b005a02bc1e99136815f0f2c3af82412a0a122c311402d8d921d4c3e3802c8147048c58e4075a916174c16885f10d4a107434885df100a04143648b1d14062ca2009c72f000a1dfc1ae801301960e5c2e3827b00b6190c36d871905a6174c2c1402d805a01d40918d95163a35b41578d8280eb2c9c6c58d71055e367a016cd5d0246355200acbb1018220b45d44011800a1dfca65835d002a0a4c008802d00ea0f3c1e48f3103ee447c017874f0061026e04580ce80eb001c34e82f507660c1418180750342022c79f85d5039e201424488d91d55022e1a287be80eb522c051402d801e00541498011000e0014a45869d05220a2ca6583b3135e174c35a8009009a120c20e846480230014007801505261a74148828b29960ecc3bf835d135e0b944e882d71e6204740e98fa307a60f8c3168649005a00440458075083a020c40d809b015213f40a386c281370c2419b83f0811700144d7800f29961dfc00a829305160a4417282d706ba3cc44e881d31f460f8c08e862d0c9200441e980090ea6107436184fd06120cdc041881b07e1020e443886b0ca236546b692411b05008e5cb8b8d0c022e82008c02d07a61a741d984450e762324467888710d61f840088023083a01d62ea83c3039e12f2016d56d00e9008e222873b1192215c44386510046551c6b5917d1aa5008e5bf82a7172100460d085d30012013424187530eaa10740e681cf0d86194425f913b09fa097c0458309066e004416382cb05461c1412c8d8e8023004407f854505b10056002877f29960ecc007835d135e0d3400a802301961a742e382cd04f61c2c46b805b00a6011417485d50c1207040e680e507ca54142438ddf097a074c29a802d0122047a016c34d088a1cec4688881005a018e0248f64805b040c07f83411c55008e00a834d000a) (ReplayFast.packedGroup 6 0x26bc007873100120b841ae806102ce510c206953b29fe18fc4f582e50272001c181806b0023001c1d9869d00b100060078731000a0d744d78001002a15e430b8011079e07cc0138047038e1e1497b86e8808f0a441458046804f0d744d783b32992532c2e592f708310046002800f0e62005430b857900020d744d782e1004e0a44023878525ee0042023c6170af21cc41ae89af299601ec01992f70382172a013c2e105ca0d744d783b329960a4c41085cb25ee150c54c8030802b00141ae800f0e62000400a8f31079e447c38c862d0566532c1d983c905260f4c01380072916173c1568041905a026a013c005002a0d7415994cb07660f3c0008f3103ee00bc00d800f223e0a4c1e483e31f4626bc0bb81cf0d3a173c2e88731009a115c01385cb043e023c08392eb06110056000800f0e6200141ae89af05c2010400a8291002204ac97b87852a0a0f040234015800a01041ae882100020b84172800f0e6226bc1d9800705260a44181812b002a04f454c8515008f1d541e540158d3a42a404580148083001400082e50012001ca458001000a0b940038303060a0a441ae829329960b84abb82cd001e26bc02089eb0a3200cc38981870ba204dc352804d078a173c15680470b6a1a443648057100a028c593405797662b343ed8ba0808f1c4c39882c10ebd0106002835d00020a4c172800706060c1414894cb05c255dc00789af0ede00cc00a94ff0c5a1a7441688051639002600283b329950006002835d001e1cc402385790e3200041e781f30082002400383c907a6173c03a89af052a108a023c00500820024003835d00020f241e9800f135e032ca4585d90cb2173c003805b069a0aec0674009800a0d7400083c907c60f3c020800f0e6226bc13380090af207cc25192370e3202cc0bc863d25c6116434f869d0ba2128c0268555043e009ea2a806c80130d744d7801f019500060078731000a0d7400483c5000215e430b85fd0e321af49eb4001801245d400480270eba55dc020800f000a0d744d782eb04ce004400f80010c86310200fc63d0bb1000600282eb004e00241e283d30082003c398801f2aee0d744d785d10b5e16e40e681cf0b6a1a8c38c81370c7a10dc026870b0002066c0238798804f00248ba9577001e00141ae89af05d6009c32186db091a0a546204027800a26bc1ae800f00821cc400f80090b9e099c17583c507a60d34abb85d1039a073c0e386a3004e1584389857d0b62107c2ec8437009601340008047161a2c04594874501de2b32023c34d10f2018c55f8bf51595009e002800f0e62007c02081c70ba21a8c0e089af06ba00242e7826705d60f1438c81370b9618f421b92f3009a547422890b12ab21d1471083ad1ae900260078731000a0d7400485790c2e519c3af4009800a377c1a6800f0e6255dc166835d135e3e8c02b95050c3e3a141e081f709661c64143801b040618f432c865b1f9a001c01380090122011a02bc0051bbe0104007873106ba1d7c1968e7128ce4d34007857d000a0d74a7f8731135e0bac03c86bb083e1764022843700961a7428385d10b621a02020c00f0e6200141ae89af004a0f3c1d994cb009e0acc09385150ae61132012c00f0e6200141d9801f86ba26bca65804f04f604ac46b8719089a18f431a4013958e299c2af8b98801f00141ae800f00262dec0f69179080a1d544234013801e00141ae89af00ae0a2c14881e70026130c01790ab0eaa0f32009c057001e0104012801f000a004c2ea89af05220a2c0f3891b06ba01c41f1874f078606ec0184071879a10cc428401597621d0c00a4041800a01f4a6581390026009400f89af00ae0a44007828b03ce0d740388041098501c60038071030227c43d8407d87660dcc00289af00ae0a44007828b03ce0d7403e84c303e6070409b407d8026009400f800700e206044f88d3b1b5e35c42df8d5c803f015c148828b001e00144d7801f00fa11fc8cf84392b8a02a41d2407d935e0ecc1b986b5038202d4019401f80ae0a2c01280070026001400f94cb233e04f4134869d20aa21840d4401f80ae003c00289af05220a2c0f3877f004a001c009835d07660dcc2e982d1009a1a942aa9579085e10dc1dd8c3f039a073c00f936b0eb61bb40804057804a001c009805700fa0f4c03ac2ad0136010c03a407d800a01f400780250026015c003891b072e067c3bf82ad26a20b349a688d70e160cb402985d5010202747688508813b0d34003869d012102065d88b3903461d0c892407d8102004c012800700ae0014038807d07a60ab4021809b8136365203ec72f055a4d44166934d0dc601f43af4081800a0d74009800f004a001c3bf891b072e067c02b808081372c742988daa80874f9c40d804280fb17fc0d5807d13e24f9c0708b2680fb2c746088d331b561d0c0c5407197622de45d48b850f5e2e3202bc005001e004c1ae92e302fe235c25540258026003c002835d004a27440f9829100ad00960078005135e01f401280ab26a207cc175807100a6012ca0b4081869a1a743dd82bb1c2203f203ec005001e004c1cb8057008a02043bf835d0136008c04e82cd07920f4c056864300f902b61a682ad0d3a012415d9136813b003c002801301020e5c04d85d51236067c3bf809d0c861b6c36b84a51f6502761a6869d01221eea04dc013001e))) (q (ReplayFast.packedGroup 6 0x1b4a009c01300561ecc02c405b8ede0a2c1488f690065008e0288caf0092007c000835b051600142ee829310961dbc34e82ad235a1ccc1d785b90b66065405f93370062008c31686c90056103400984bd0a6a01bc02d874127e6095202dc8c9110e215c32982690e72513c078405180921774000835b003e0a4c34e826905160a448d6800504ce01441f383931eee00cc02b857d0c2e128c51184a70cce01640ae8ab50e8e248202cc4710dee42c202bc03300ae06c2028c733075e16e40c9933700661b7c7bb40399a6600e455a401f803e0e5c0248001000a1ccc1ad80170af2185c3c385f703ea0eba00bc7cb002d007e000834d00920014399835b003e533c13485dd00a250942bc86170cb21e1c1d78a2307a61d4c2538629132e2404a27879109de18342124051800209a4a67834d000a014404c82cf00d101461ad85e900ae0fb200fd5c3003d0126002800106b6509c378804900ae0004002835b284e09fc39985cd00a215249f7843680af1ccc3e9819303f20fa41d74055819a03641a995ca80a30a4c2b885cd0ec2165a024c0050ae200041ad942704fe002414b804386322ffa004c0050ae200041ad94270cb6165a002c0010e66001400489af06b60d8c1d483e1278e537c1d782b70a86175a004c5d7000a00041ad815902d2002402183a906e60a2c28b82fd05723dda021c00502b20004399835b0b260dcc28b814527a6038c02f40238e660d6c14393e1294656543af924f075d0026000800502d20564399835b0b2a164c38c80090c864ccc9c3859f05e209748ce80950045002600080050b2600240b4873325790026000826906b61ccc00285930e3205a40ac863d08460bc404c919d059e0d42002c001000a4f14004871300021ccc2eb85750ae616442bb804305220a2c16891610126026406680d71346141c2ad91e100aa42c44f28039123d010e00487130092176c2eb857300a23ea400295ad195e0d342bb81fb091209a4021858f059e095c3a482bb0fc6406c7c78707208d010e00280090e2601242ed85d70ae60144ad68fa90aee07ec000873306b645bc25a805707a60fa402a834d04d20b3c12b8043129d015e2c885730e261ccc27f82992c161d7a028c0090bae15cc00280492b5e01442bb81fb0045014600485d70ae60124002895708c20b3c492404980120004399835b0bae176c2ba85910aee0124149829105160b44424916101260264066869d0a0e156c9b14049800a00242eb857300921a742c782cf0fca230c4609197111621c434a937711d9012613489570132268ca7d95c3216201a2013c71306b60d9c12382bc80470d3413482cf004624b410a824f0e3a08e4013404787d2063c1d740358e6606641e183e7075d009e430845280274a9400940098012175a009d171061100262cb80010e66004c8de85db04d200241ad87190c5a001420e92c9095e10fc013864306ea0e543338051156a2404416402d81a2529a013c733057a41e4a3480d301c6039c191875f265a188c184817e8027165c2ed841d259212bc21f800100120d6c39987190c5a004c19b858f04d2009c016883522be1d1c3d4402d99862c74ae48d94804f09a43a088c9110e194439c8df1216100961348a65206640ec8e5920f0211004e1348013289e01244168738802709a45328df121620592006c0c520f100262eb85db0886165a002c005052209ec04b800d00020d6c002800907c21ccc8d6812f075e00f49e381d306c60b9414882930e16025c38c84c3018a18b433881f30bae165c057841d0025005608d8daa802709a43338011291604148af811a80232ef443a4009800a00041ad827b05261ccc00494a305e63b54aca875f01c6039c1d78623262601540cc9555005e463c06185d68013001413d8291012e0024006c3650bad002604b800500020d6c14887330e3205e408b827b05be142c15e86bd0d720a4c34e80090a4e175c29285ff0019002608b8001235a1ccc1ad800907261d7c2ff85d7001b00041ad87330e3218b4002830305261c2c17a858504d2176c2cb92c9087e00347c48e39289e037401d8e97001f4b3c0a5400d82ca2ef40094009875e019409b400580021ccc1ad800506c60f849e394df075e18e4003c6430df6050a002d4cf1cde0004399835b000a1c4c13d93bb2312038c27040059cde1cccac38719050e0ebc47586bd262617ea000c005135e0d74007873100024ecc004815b0b9e489c3bf8011079e0f240f483e3002a0a44149828b086e10444f5857b04ce510c97b80072a761cc42e881cd0382073c02686a10292172c10f800d210242547f98fa11d96417c87c90f7011e1d7408981071c720c541398119006a03b4111805c802b00144d7835d001e00040049227042600441e481cd002a1c4c3a986c0802b0f3c0f487310e32193c0bc4011801e0004004800506ba489c3bf85cf03fe1cc44d7827b00220bd4148829305ca0c0c1828411000e27aca21840d2a7606842e881cf02921a8484090b31d960b142db401180020014007800906ba489c0ad89af0426007c38587c48013003c002800127661cc41ae89af001204e40aa8167104200541e783b3041e0094149828b0d9a10dc4f58267288654ec34e800700ce205c8b88010804b0014000835d0012058c0aa800f0e6226bc226838d005900560128001000a) (q (ReplayFast.packedGroup 6 0xd6c2c28f7105a20d9420e8761086e12c438c85cd022e512c316949303a607f401d87e50486020c01ec87d105a365469982f7156900ee0e98e8d03fe1d0446488d1110e220432888750cce09b410880d301d6043c9e9803f001f3e2471c803b001e027a01bc0050002001c34e8e8d0e660d6c1a68397006e4be40bf85d7284a4c5430b81790d6e193c99b824b07a650cc16a8e11019d00de0008005000e00ae1cb802581e601dc0258842800f3a34399835b052a0a4c147863d000e08ec38c815502620ebc09a83e9292500661d585b328e50026439807f024900160008733000a0ec400489af07c24f1ca658547278a391c0f9827902be0f449f04009800200141ad802b00120aac4f582b900323ddc28d4019800a00ac00480010556063415b83b106b6006401e829702be014c0e885d104d63e6c02686a5043e16c4345401980020d6c015800500120aac73795af031a0ec412893870ac215e401e83fb195e3d040e885d10272152c500893113fa27cc4df871b0fb500260158001000a002400c941f05160a440a8805507a100660158001000a009415b80370b8e4a3400c8484806f0094737800100560adc399800500120cec1ad9387052a1b6423085611356507c09c804080471efc45682d50dd50026000835b0e660014004941f02c20544015804900460ae4145822b0a3e0bcc0278291006e00f41d881890baa12f40288f6907850146000800500560024024802305720d6c399828b0522507c0b08151006e00f42ea822b0a3e0bcc02784bd25d619ec184404f9ed202f201bc56f006d008e0008023283d012600280010012507c0b0829300560a2c115813906b61ccc012851f0ce21c642b08caf055a152c3b188c3160232848cb891080470ec41ad81b5230d0026000835b000a00ac39980250092008c0b0815102be00249464049804a000401580050666507c0af928d0d321752021d3872579002631d80090cbd01064a0854b1eca1c944f4402b800200141d8873306b600948e18245036a0dd2012c001000a0ec4399835b075606d4011c00106b654f40024017884608a2004c65b1199001eae188bc800b002400089af278e00141ad8007024e005c3b483731171005e9e293c707c21ccc1ad93e1075e3e8ca1286171f960cb435c8dd70c2a1b92003c001001226bc0028269278e4f141f0873306b609ec00b83af27c20ca401e89eb000e0bbc415829305220c1420f83cd00661ed433881910bfe023c08a8535004617741e186670c220e24313887d10fe221c4658f250e822ad2011c001001226bc0028269278a0d6c39993c707c2005c1d793e1000e09ec19482ef060a20ac01e82910f6a023c08a853513d6107c2ff86710e260a4c1ba85990cce1844313887d10fe221c46580c90e824bb200bd3c5278e0f84399835b1f4604b42bc86171f96519c148931508c6375a004c02300020d6c0028009056e005c14887951daa00ac1b9803d00821ccc01282ad025205ac0ea81e10c5a19c47a485ff0c2e09a465781a70c2220b439c9400804b0adc15c835b13d63da42a14017808600240028001004a00040028009004600ac02080170087002400f800480831ccc1ad863b0f1e0a54094402b8002002401182b7000a0d6c01591ad072a0a4402187b50c2e0102021c02300020d6c0028009056e00ac14887951daa0ae47b44041856e1ed40d881df0c4207e2015c0410056008c004800500020d6c02194250c2e1abc1ca8552808700ac02080090046005e73795af002d0106015800100460024002835b270e0a4c2bc8e6f08c232bc1fd80cd01ae09944a185dd086a3ea436489250e3622c4a758345129500ae000800900460adc002835b284e15c43418281003e0a448d68055072a1ed40ef861703f1008e004800106b600ac011837303c2461a011c02305220024002800106b6010423d8043284a185c9f1852c80870014004800100460a2c148835b13d6015402b40418bba00ae000800506b6509c316800900460a4c009829105161ccc02a859f03260ebc2e686a507a6163c015890112da14a2015d0b10081008e00280090056007c00087330046004c00b402b800a002400f823f0bb9007e000873306b61e3c2b8801f2579009639980238af2185c3c18a98802f32bc15688c111160b3c3698f250ec9004e32186db1881002600993d301b209e400280010012470c83c93370c2e1ccc07181f9002e0d6c2f483ed032649843e9400980264f8400280010e660d6ca1386f10ae20a1400682bd28d24cdc06c80d301c60c8c0fc803d00120a4c2f6869d0b9a01348a385b90cfa1654206830080130004002835b284e0a142b88009251a007e0b4804280130004002835b284e18fc2a180088027004c00280010e660d6c1bb801f05ea013c1b9828b05260e9c1d5869d07ce064c0f094270046528c32690b500564bdc20685cd2846013402481af25d61d4c811807300490126a11804d0aaa1dda011cf7702f1007e009800500021ccc1ad804f06e60e9c1d5808d0b7216cc0c985bd21ea078445592bd089a19642e6879306d60f7ca1183830eed004e00f800106b60a2c1498049000a1ccc2ee80511096004ca128579118a16343d695548027007c000835b0516001402485dd05260144425869d04d246b4657802307d20f9c1c994a300b64a1c3168013105a) (ReplayFast.packedGroup 6 0x20d6c0028e8d000e00244d793c7278a07a4001829105c2119c2cf85190bad000e9e381e90a760f844d7821301be147c0a1822f0a56554c00181e50acd002600080051d1a525c0028009000e0004399800b001a05541ad828b00c210dc117953a801b0024002800b01620004746873305264de410d828b046a09b40698029021e53cc09a8447007a54fa005c0050002001c399835b001627ac006800f02c6018426182b706e61e8a007c00b001a001c000835b13d600140048e8d0e6646b42f4801f001e15e498a86170a46118c999869f085e2a64a77839304da1d7c0888016801f1ccc03b804f00960fa40ca8010801700040028e8d0e66003c00585d6801f00140008e8d01f200040028e8d0e660d6c198800f072e01dc027804b07d2004694683ae801f00140008e8d0e6606da004c001000a3a34a4b800f00120014008815502ce004c00080050012003c0088e8d01f100460008007000a1ccc8d6810b0522119c3218678801f00040028e8d292e003c003800500220004004835b13d60dcc3664011801e00040028e8d06b6001c004829105161464399801113d600cc2be81931532187c3e981e3091a0a4c22c85dd0b6a005400c84bd254a4a9c10c4019a42a57b42ad4015995e0e0431687330ce245bc24083af07ce023c05290b1105a00e2008c167010e0a443cd8120801f00040028e8d001e3dc42eb400f8002001474685d700120a2c14882930002001c0028e8d0e660d6caab816705a2167c1b2841d081a115438c944b096218b43219493093612bc0e994df001e1a441c8875f0bfe00b4136866700222a4c55d8aa7176e0052007c0090526001c000835b0e660a4414583650e32190c002816705a2103422a84af0962167ca258117083a161417a8e8d03fe1b8437180c501d203ac05295ed08be003c14f810c801300040028e8d0e660024044800b0bae004e002800700023a34399835b08c615e4a1293150c2e058ca17933715320e4c8d6400b810e05fa004c0090002001474694968013002c004800d8002001c399835b003615f402140098002001c1ad800b13d61ccc00280090032117403082b7003a004c62086c9001900761ad89eb073900660128004802f19cc97e8020801b32bc15688a10ec6008a005c0010e660014024800982ce021c015400780020014746873306b6001c00489af07c24f1c9e2836303d24f842f483a7075e520c3858373043a3624b0e86e51f95002600080051d1a1ccc1ad8009001a0554005828b292e018421b90ed2a75002e0008733001600140068163257a0dcc1ad81551d1a4a3400c400d800a002400380011d1a003414580b126f2086c11a826d01a6043c1798446801b0004002800b000e3a34399835b0b8e0e5c018800d0bae15e402780e301ca0fa43108230801b0e5c399817f00ee012c946800d01c6039401b400daa1e524a005c005001200047468f6d00160554013400b8012001400082931eda0a3c3998087000e3a341ad8017005e00740209493026a04b40f587190cb2196c1ee80a70422002c0268035075e4f4c00680e7266e139c2ff84ff0a6a1c6c3a088c911a222043138196806b0f9c3aa80e91e9211dc2ee401d81c64f4c00e4017800a00048d680091eda0a3c1ad8295000e3a3439982b10bd20e7421180170d4643b438c860f0aa200d49e9839120f2038c0de40358aa21ccc01a80e3006f0fa437283af11e255c200ec733008d002600080051d1a00dc01d873306b600741458373000e525c00480610afe22ec0a284d900bd0026002803b02ce001c6578037027242c4004401d806e001401d816702c6001c00e876310cd00ee022828b0522000401b8007000a3a34a4b80510cf2463c01d803e80a300140008e8d292e011414582910e660d6c019843721da0b4402893150bad014600280011d1a525c022828b06b61ccc21b82d1052200cc97b803f0e26175c140804fa37e524a022c0010e6600dc1ad80070b8e00c43898397000a3a34012942502fe175a01bc001000a3a3401b8155292e009e1b9828f05261ccc1ad85e9089a145c113802680170d3416a81a5156e29bc5438abd00162aea01bc00500020a4c003828f0e660d6c14a8e8d01e600dc0f18135025a19e438c8659009e011405b404f8e660874136804581a64f4c1d783d3195e0d343b182d5019d009e02f8026806f009497c8016800f00040028e8d0e660d6c00389af07c24f1c5f193c506c60bac0f493e104ce10dc2f483af082a01843c0869d0e16011410e826d0bba0444312401d80021ccc95e85790099001e0038055000e0a2c002801d02c6059c0aa8179007d001e0008005000e00740b3873306b60dcc0b18297251a013413f90f5075500760008005000e3a34399835b006e525c01e852f015609ec38581eb003900f6746873306b600f49bc80b100ee086c0f1813504da1c64a2d810f02221b54704403da92e1ccc1cb8077014e012c94685c90ea6051c1d7823d2ae100de00080051d1a0d6c01b8055007a02140f5957101410136000800500933a342eb403d80020014003803700760ab414582911d1a525c01f862d02de1f9407b88a100790106952956f043900fe00080051d1a0d6c0d885d680770a2c14882f500021a740028e8d0e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40664 : (runProg 6 (evenMask 217) (s40664,get4 s40664 0) p40664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h52 h54 h64 h82 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s40664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z7285 u52 52),(R u1 Z4 1)⟩,⟨Z653,(R Z4584 u124 124),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5289 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z6493 u28 28),Z2402,Z2402⟩⟩,⟨⟨Z189,Z3762,(R Z7610 u52 52),Z189⟩,⟨(R u65 Z849 65),Z4820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5524,Z1814,Z1814⟩,⟨Z2652,(R Z6791 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z3974,(R Z7825 u52 52),(R u71 Z361 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z5019 u124 124),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R Z1972 u110 110),(R (R Z5691 u112 112) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2943 57),Z6900,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z519,Z4316,Z519,Z519⟩,⟨Z1359,(R Z5153 u84 84),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z7080 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7360 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u7 Z707 7),(R Z4654 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,Z5423,Z1717,Z1717⟩,⟨(R u127 Z2446 127),(R Z6683 u52 52),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z269,Z3818,(R Z7689 u28 28),Z269⟩,⟨Z924,(R Z4874 u124 124),Z924,Z924⟩,⟨(R u108 Z1849 108),(R Z5549 u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6829 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4050 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R Z5048 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5723 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6935,Z3018,Z3018⟩⟩,⟨⟨Z546,Z4386,Z546,Z546⟩,⟨Z1384,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1384,Z1384⟩,⟨Z2206,(R (R (R Z5850 u112 112) u120 120) u124 124),Z2206,Z2206⟩,⟨Z3415,(R Z7150 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7438,(R u65 Z62 65)⟩,⟨(R u71 Z746 71),(R Z4686 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5466 u112 112),Z1750,Z1750⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3840,Z7724,(R u7 Z306 7)⟩,⟨(R Z968 u84 84),(R Z4907 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5574 u120 120),Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u125 125),Z6851,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z458,(R Z4111 u120 120),Z458,Z458⟩,⟨(R u32 Z1197 32),(R Z5093 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2044,(R Z5759 u124 124),Z2044,Z2044⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6992 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4478,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1484,(R Z5219 u120 120),Z1484,Z1484⟩,⟨Z2226,(R Z5989 u28 28),Z2226,Z2226⟩,⟨Z3451,Z7197,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,Z7471,(R u71 (R u65 Z125 65) 71)⟩,⟨Z785,(R Z4749 u124 124),Z785,Z785⟩,⟨Z1770,(R Z5488 u112 112),Z1770,Z1770⟩,⟨Z2613,Z6759,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z3877,(R Z7754 u28 28),(R u71 Z329 71)⟩,⟨Z1054,Z4968,Z1054,Z1054⟩,⟨Z1920,Z5667,Z1920,Z1920⟩,⟨(R u127 Z2868 127),(R Z6881 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4184 u84 84) u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5113 u84 84) u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨Z3317,(R Z7051 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z625,Z4540,Z625,Z625⟩,⟨(R u127 Z1592 127),(R Z5266 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2310,Z6175,Z2310,Z2310⟩,⟨Z3512,(R Z7252 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7296,(R u1 Z12 1)⟩,⟨(R (R Z675 u30 30) u46 46),Z4603,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5295 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z6513,Z2408,Z2408⟩⟩,⟨⟨Z194,Z3778,(R Z7621 u52 52),Z194⟩,⟨(R u65 Z856 65),Z4843,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5529 u120 120),Z1818,Z1818⟩,⟨Z2658,(R Z6808 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),Z3994,(R Z7846 u52 52),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5030,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5696 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,Z4338,Z525,Z525⟩,⟨(R Z1364 u28 28),(R Z5159 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5832 u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3375,(R Z7105 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7380,(R u65 Z29 65)⟩,⟨(R u7 Z716 7),(R Z4659 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5427,Z1726,Z1726⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6718,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3824,(R (R Z7695 u28 28) u52 52),Z289⟩,⟨Z935,(R Z4883 u112 112),Z935,Z935⟩,⟨Z1854,(R Z5559 u112 112),Z1854,Z1854⟩,⟨Z2731,Z6836,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z421 65),Z4074,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5054 u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5734 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,Z4405,Z557,Z557⟩,⟨Z1390,(R (R Z5181 u84 84) u124 124),Z1390,Z1390⟩,⟨(R Z2210 u44 44),(R Z5857 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,(R Z7156 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,Z7443,(R u65 Z66 65)⟩,⟨Z754,(R Z4699 u120 120),Z754,Z754⟩,⟨Z1755,(R Z5470 u120 120),Z1755,Z1755⟩,⟨(R u121 Z2550 121),Z6740,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R Z7733 u28 28),(R u7 Z316 7)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4917 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1895,(R Z5579 u124 124),Z1895,Z1895⟩,⟨Z2825,Z6860,Z2825,Z2825⟩⟩,⟨⟨(R Z464 u26 26),(R Z4122 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1205,(R (R Z5099 u84 84) u120 120),Z1205,Z1205⟩,⟨Z2049,(R Z5766 u124 124),Z2049,Z2049⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7009,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z589,Z4484,Z589,Z589⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5228 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2235,(R Z6023 u52 52),Z2235,Z2235⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3733,(R Z7578 u28 28),Z155⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4764 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨(R Z2635 u52 52),Z6766,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3895,(R (R Z7766 u28 28) u52 52),(R u71 Z333 71)⟩,⟨Z1064,Z4975,Z1064,Z1064⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6886,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4218,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u121 Z1279 121),(R Z5134 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z5803,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩,⟨⟨Z631,Z4556,Z631,Z631⟩,⟨(R u127 Z1598 127),Z5271,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2319 u46 46),Z6307,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3521,Z7260,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7300,(R u1 Z16 1)⟩,⟨Z680,(R Z4622 u112 112),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5301 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u63 63),(R Z6527 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R Z7647 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4855,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨Z2662,Z6812,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z369 71),Z4018,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5037 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5702 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z532,Z4354,Z532,Z532⟩,⟨Z1372,(R Z5166 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2164 108),(R Z5839 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3382,(R Z7130 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7418,(R u65 Z33 65)⟩,⟨(R u7 Z723 7),(R (R Z4665 u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z293,Z3829,Z7707,Z293⟩,⟨Z942,(R (R Z4887 u112 112) u124 124),Z942,Z942⟩,⟨(R u108 Z1859 108),(R Z5563 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2741 u54 54),(R Z6841 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5065 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5740 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6969 u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z574,(R Z4414 u124 124),Z574,Z574⟩,⟨(R u90 Z1423 90),(R (R Z5188 u84 84) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2217 108),(R (R Z5866 u120 120) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3437,(R Z7178 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R Z7448 u28 28),(R u65 Z70 65)⟩,⟨(R u32 Z768 32),(R Z4714 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1759,Z5475,Z1759,Z1759⟩,⟨(R (R Z2581 u52 52) u54 54),Z6745,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R (R Z7739 u28 28) u52 52),(R u71 Z320 71)⟩,⟨Z1038,Z4933,Z1038,Z1038⟩,⟨Z1902,Z5655,Z1902,Z1902⟩,⟨Z2831,Z6866,Z2831,Z2831⟩⟩,⟨⟨(R u90 Z469 90),(R Z4142 u84 84),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5105 u84 84),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2057,Z5775,Z2057,Z2057⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7019,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z593,Z4495,Z593,Z593⟩,⟨(R Z1499 u125 125),(R Z5233 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2277 108),Z6043,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3498,(R Z7238 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3739,(R Z7589 u28 28),Z160⟩,⟨Z811,(R Z4806 u112 112),Z811,Z811⟩,⟨Z1791,Z5499,Z1791,Z1791⟩,⟨Z2643,(R Z6777 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z3927,(R Z7794 u52 52),(R u7 Z337 7)⟩,⟨Z1074,Z4997,Z1074,Z1074⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,⟨(R u57 Z2934 57),(R Z6891 u28 28),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5141 u84 84) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 Z2112 121),(R Z5812 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3335,Z7070,Z3335,Z3335⟩⟩,⟨⟨Z641,(R Z4562 u112 112),Z641,Z641⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z5279,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨Z2336,(R Z6343 u52 52),Z2336,Z2336⟩,⟨Z3528,Z7267,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7346,(R u65 Z20 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4644 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5308 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,(R (R Z6561 u28 28) u52 52),Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,Z7668,(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,Z4862,Z917,Z917⟩,⟨Z1845,Z5545,Z1845,Z1845⟩,⟨Z2695,Z6821,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),Z4030,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5714 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6924,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z541,(R Z4364 u124 124),Z541,Z541⟩,⟨Z1377,(R (R Z5172 u84 84) u112 112),Z1377,Z1377⟩,⟨Z2189,(R (R Z5844 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3388,(R Z7143 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7427,(R u1 Z39 1)⟩,⟨(R u71 Z739 71),Z4678,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨(R u57 Z2524 57),(R Z6729 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z298,Z3833,Z7715,Z298⟩,⟨Z961,(R Z4898 u120 120),Z961,Z961⟩,⟨Z1863,(R Z5568 u112 112),Z1863,Z1863⟩,⟨Z2758,(R (R Z6846 u28 28) u52 52),Z2758,Z2758⟩⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,⟨(R u32 Z1187 32),(R (R Z5071 u84 84) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2036,(R Z5747 u120 120),Z2036,Z2036⟩,⟨(R u121 Z3060 121),Z6985,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z578,Z4473,Z578,Z578⟩,⟨Z1464,Z5214,Z1464,Z1464⟩,⟨(R u108 Z2222 108),Z5961,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3445,Z7191,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z7459 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z774 32),(R Z4733 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1763,Z5482,Z1763,Z1763⟩,⟨(R u82 Z2590 82),Z6753,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u71 Z325 71),Z3873,(R (R Z7746 u28 28) u52 52),(R u71 Z325 71)⟩,⟨Z1047,Z4962,Z1047,Z1047⟩,⟨Z1909,(R Z5660 u120 120),Z1909,Z1909⟩,⟨(R Z2851 u63 63),(R Z6872 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4166 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u57 Z1248 57),(R Z5109 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R Z5781 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3255 127),(R Z7043 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z615,(R Z4506 u124 124),Z615,Z615⟩,⟨(R u32 Z1558 32),(R Z5255 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z6095 u52 52),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3505,(R Z7246 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3757,(R (R Z7595 u28 28) u52 52),Z164⟩,⟨(R u82 (R u65 Z840 65) 82),Z4815,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1797,(R Z5504 u124 124),Z1797,Z1797⟩,⟨Z2647,Z6785,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),(R Z3947 u112 112),(R Z7806 u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5003,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1951,(R Z5685 u124 124),Z1951,Z1951⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z512,(R Z4244 u120 120),Z512,Z512⟩,⟨Z1352,(R (R Z5146 u84 84) u124 124),Z1352,Z1352⟩,⟨(R u121 Z2121 121),(R Z5819 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z7074,Z3351,Z3351⟩⟩,⟨⟨Z649,Z4576,Z649,Z649⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z5285 u112 112),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6429,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7275,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7292 u52 52),(R u1 Z5 1)⟩,⟨Z654,(R Z4594 u112 112),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5290 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2403,(R Z6495 u28 28),Z2403,Z2403⟩⟩,⟨⟨(R Z190 u84 84),Z3763,Z7613,(R Z190 u84 84)⟩,⟨(R u65 Z851 65),Z4821,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5525 u112 112),Z1815,Z1815⟩,⟨Z2655,Z6792,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z3978 u84 84),(R Z7830 u52 52),(R u71 Z362 71)⟩,⟨(R u82 Z1103 82),Z5023,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1973 u118 118),Z5693,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2944 57),Z6901,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z520,Z4322,Z520,Z520⟩,⟨Z1360,(R (R Z5154 u84 84) u120 120),Z1360,Z1360⟩,⟨Z2131,(R Z5826 u124 124),Z2131,Z2131⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7370,(R u65 Z26 65)⟩,⟨(R u7 Z710 7),(R Z4655 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R Z5424 u112 112),Z1718,Z1718⟩,⟨(R Z2449 u112 112),Z6713,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z270,Z3821,(R Z7690 u28 28),Z270⟩,⟨Z926,Z4877,Z926,Z926⟩,⟨Z1850,Z5553,Z1850,Z1850⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6831,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z402 1),Z4062,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z5049 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5728,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,Z4392,Z547,Z547⟩,⟨Z1385,(R Z5178 u84 84),Z1385,Z1385⟩,⟨Z2207,Z5853,Z2207,Z2207⟩,⟨Z3417,Z7152,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,Z7439,(R u65 Z63 65)⟩,⟨(R u71 Z748 71),(R Z4687 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨(R u121 Z2544 121),Z6737,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3841,(R Z7725 u52 52),(R u7 Z308 7)⟩,⟨Z969,(R Z4910 u84 84),Z969,Z969⟩,⟨Z1883,(R Z5575 u124 124),Z1883,Z1883⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6854 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4112 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u32 Z1199 32),(R (R Z5095 u84 84) u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2046,Z5762,Z2046,Z2046⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4481,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1485,(R Z5220 u124 124),Z1485,Z1485⟩,⟨Z2232,(R Z5991 u28 28),Z2232,Z2232⟩,⟨Z3452,Z7199,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R Z7472 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,(R Z4754 u84 84),Z795,Z795⟩,⟨Z1771,(R Z5490 u112 112),Z1771,Z1771⟩,⟨Z2629,Z6761,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R Z7760 u28 28),(R u71 Z330 71)⟩,⟨Z1056,Z4971,Z1056,Z1056⟩,⟨Z1921,Z5668,Z1921,Z1921⟩,⟨(R u127 Z2869 127),(R Z6883 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4206,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 Z1274 121),(R Z5130 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),(R Z5794 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z7055,Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z4542 u120 120),Z626,Z626⟩,⟨(R u127 Z1594 127),Z5268,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2313,Z6271,Z2313,Z2313⟩,⟨Z3515,(R Z7254 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R Z7297 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R Z4610 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5296 u112 112) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z6521,Z2412,Z2412⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,(R Z7625 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4845,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1819,(R Z5530 u124 124),Z1819,Z1819⟩,⟨Z2659,Z6809,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),Z4002,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,Z5032,Z1129,Z1129⟩,⟨Z1977,Z5698,Z1977,Z1977⟩,⟨(R u57 Z2948 57),Z6911,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z526,Z4340,Z526,Z526⟩,⟨(R Z1365 u28 28),(R (R Z5162 u84 84) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5833 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3376,Z7121,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7412,(R u65 Z30 65)⟩,⟨(R u7 Z719 7),(R Z4660 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5428 u120 120),Z1729,Z1729⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6720,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3825,Z7698,Z290⟩,⟨Z938,(R Z4884 u112 112),Z938,Z938⟩,⟨(R u108 Z1855 108),Z5560,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2735,(R Z6837 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z4076,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5059 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R (R Z5735 u112 112) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6944 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4408,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,(R (R Z5184 u84 84) u120 120),Z1391,Z1391⟩,⟨(R Z2212 u44 44),(R Z5858 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3675,(R Z7444 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z758,(R Z4702 u124 124),Z758,Z758⟩,⟨Z1756,(R Z5471 u124 124),Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3860,(R Z7734 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z4918 u84 84) u120 120),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1897,(R Z5581 u120 120),Z1897,Z1897⟩,⟨Z2826,(R Z6861 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R Z465 u26 26),(R Z4124 u84 84),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5100 u84 84) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2052,(R Z5770 u112 112),Z2052,Z2052⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7011,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4486 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5229,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2241,Z6029,Z2241,Z2241⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z156,Z3735,Z7581,Z156⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4766 u84 84) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨(R Z2637 u52 52),Z6771,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z334,Z3899,Z7776,Z334⟩,⟨Z1067,(R Z4976 u120 120),Z1067,Z1067⟩,⟨Z1925,Z5676,Z1925,Z1925⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6888,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z488,Z4222,Z488,Z488⟩,⟨(R u121 Z1280 121),(R (R Z5135 u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5804 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7060,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4557,Z632,Z632⟩,⟨(R Z1600 u96 96),Z5273,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2320 u46 46),Z6323,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3522,(R Z7263 u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7325,(R u1 Z17 1)⟩,⟨Z683,Z4631,Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5304 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u63 63),(R Z6539 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,(R (R Z7650 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4857 u124 124),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5539 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2663,Z6813,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z370 71),(R Z4022 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5038 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5703 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,(R Z4357 u120 120),Z535,Z535⟩,⟨Z1373,(R Z5168 u84 84),Z1373,Z1373⟩,⟨(R u108 Z2166 108),(R (R Z5840 u112 112) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7421 u52 52),(R u65 Z34 65)⟩,⟨(R u7 Z725 7),(R (R Z4666 u112 112) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,Z5449,Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z3830,(R Z7710 u52 52),Z294⟩,⟨Z943,Z4890,Z943,Z943⟩,⟨Z1860,(R Z5564 u124 124),Z1860,Z1860⟩,⟨(R Z2743 u54 54),(R Z6842 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u65 Z430 65),Z4086,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R Z5066 u84 84) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5741 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6975,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z575,(R Z4416 u124 124),Z575,Z575⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5190 u84 84) u120 120) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u108 Z2219 108),(R (R Z5869 u120 120) u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3439,Z7181,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3691,(R Z7450 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 Z770 32),(R Z4716 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1760,Z5476,Z1760,Z1760⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),(R Z6746 u52 52),(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R Z7741 u28 28),(R u71 Z321 71)⟩,⟨Z1041,(R Z4934 u120 120),Z1041,Z1041⟩,⟨Z1903,Z5657,Z1903,Z1903⟩,⟨Z2848,(R Z6867 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z470,(R Z4150 u84 84),Z470,Z470⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5106 u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2069,(R Z5776 u120 120),Z2069,Z2069⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7029 u52 52),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z599,Z4499,Z599,Z599⟩,⟨Z1553,Z5250,Z1553,Z1553⟩,⟨(R u108 Z2283 108),Z6059,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3500,Z7240,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3741,(R Z7590 u28 28),Z161⟩,⟨(R u1 Z823 1),Z4809,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R Z5500 u120 120),Z1793,Z1793⟩,⟨Z2644,Z6780,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z3931,Z7798,(R u7 Z338 7)⟩,⟨Z1075,Z4998,Z1075,Z1075⟩,⟨(R (R Z1945 u46 46) u54 54),Z5682,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z6892,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z500,Z4237,Z500,Z500⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5142 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2115 121),(R (R Z5814 u120 120) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z7071,Z3337,Z3337⟩⟩,⟨⟨Z644,(R Z4564 u112 112),Z644,Z644⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5281,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2339,Z6347,Z2339,Z2339⟩,⟨Z3530,(R Z7270 u52 52),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7351 u52 52),(R u65 Z21 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4649 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1706,(R (R Z5310 u120 120) u124 124),Z1706,Z1706⟩,⟨(R u127 Z2441 127),(R (R Z6563 u28 28) u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z247,Z3803,(R Z7671 u52 52),Z247⟩,⟨Z919,Z4864,Z919,Z919⟩,⟨(R u108 Z1846 108),Z5546,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6822,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4038 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5715 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6925,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z543,Z4374,Z543,Z543⟩,⟨Z1378,(R (R Z5173 u84 84) u112 112),Z1378,Z1378⟩,⟨Z2200,(R (R Z5845 u112 112) u124 124),Z2200,Z2200⟩,⟨Z3390,Z7145,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R Z7432 u52 52),(R u1 Z40 1)⟩,⟨(R u71 Z740 71),Z4680,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5459,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3835,(R Z7716 u52 52),(R u7 Z302 7)⟩,⟨(R Z964 u84 84),(R Z4899 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1864 108),(R (R Z5569 u112 112) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2761,(R Z6847 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z447,Z4106,Z447,Z447⟩,⟨Z1189,(R Z5088 u84 84),Z1189,Z1189⟩,⟨Z2038,(R Z5748 u124 124),Z2038,Z2038⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6986,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4474,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1469 u30 30),(R Z5215 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2223 108),Z5963,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3446,(R Z7192 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z777 32),Z4745,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1764,Z5484,Z1764,Z1764⟩,⟨(R u82 Z2596 82),(R Z6754 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z326 71),Z3874,(R Z7749 u28 28),(R u71 Z326 71)⟩,⟨Z1049,(R Z4963 u120 120),Z1049,Z1049⟩,⟨Z1911,(R Z5661 u124 124),Z1911,Z1911⟩,⟨(R u127 Z2862 127),Z6875,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u90 Z478 90),(R Z4170 u84 84),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5110 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5783 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u127 Z3256 127),Z7046,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4518,Z618,Z618⟩,⟨(R u32 Z1559 32),(R Z5256 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),Z6127,(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩,⟨Z3506,(R Z7248 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z166,Z3758,(R Z7603 u52 52),Z166⟩,⟨(R u82 (R u65 Z843 65) 82),Z4816,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1799,(R (R Z5506 u120 120) u124 124),Z1799,Z1799⟩,⟨Z2648,Z6786,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),Z3955,(R Z7810 u52 52),(R u7 Z342 7)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5008,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1954,(R Z5687 u112 112),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,(R Z4246 u124 124),Z514,Z514⟩,⟨Z1353,(R Z5149 u84 84),Z1353,Z1353⟩,⟨(R u121 Z2123 121),(R (R Z5820 u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z7075,Z3352,Z3352⟩⟩,⟨⟨Z650,(R Z4578 u120 120),Z650,Z650⟩,⟨Z1659,Z5286,Z1659,Z1659⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6441 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3547,(R Z7276 u52 52),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7294,(R u1 Z6 1)⟩,⟨Z657,Z4598,Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z5292 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2405,Z6497,Z2405,Z2405⟩⟩,⟨⟨(R Z191 u84 84),Z3775,Z7615,(R Z191 u84 84)⟩,⟨(R u65 Z853 65),Z4822,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,Z5526,Z1816,Z1816⟩,⟨Z2656,Z6806,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z3982,(R Z7832 u52 52),(R u71 Z363 71)⟩,⟨(R u82 Z1108 82),Z5025,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5694,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z6907 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,Z4330,Z522,Z522⟩,⟨Z1361,(R (R Z5155 u84 84) u124 124),Z1361,Z1361⟩,⟨Z2136,(R Z5829 u120 120),Z2136,Z2136⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7377,(R u65 Z27 65)⟩,⟨(R u7 Z713 7),(R Z4657 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨Z2463,Z6715,Z2463,Z2463⟩⟩,⟨⟨Z287,Z3822,(R Z7692 u28 28),Z287⟩,⟨Z928,Z4879,Z928,Z928⟩,⟨(R u108 Z1852 108),Z5555,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6832,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4064,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5051 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z5729 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z548,(R Z4396 u112 112),Z548,Z548⟩,⟨Z1388,(R Z5179 u84 84),Z1388,Z1388⟩,⟨Z2208,(R Z5854 u120 120),Z2208,Z2208⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3670,Z7441,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z749 71),Z4695,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R Z7730 u52 52),(R u7 Z314 7)⟩,⟨Z976,(R (R Z4914 u84 84) u112 112),Z976,Z976⟩,⟨Z1893,Z5577,Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),Z6857,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z462,(R Z4114 u124 124),Z462,Z462⟩,⟨(R u32 Z1200 32),(R Z5097 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2047,Z5764,Z2047,Z2047⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7002,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),Z4482,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1487,Z5223,Z1487,Z1487⟩,⟨Z2233,Z6001,Z2233,Z2233⟩,⟨Z3454,(R Z7200 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R Z7481 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z805 u96 96),(R (R Z4761 u84 84) u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1773,(R (R Z5491 u112 112) u120 120),Z1773,Z1773⟩,⟨Z2632,(R Z6762 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3879,(R (R Z7761 u28 28) u52 52),(R u71 Z331 71)⟩,⟨Z1058,(R Z4972 u112 112),Z1058,Z1058⟩,⟨Z1922,(R Z5669 u120 120),Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z6884,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z484,Z4208,Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z5798 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨Z628,(R Z4548 u124 124),Z628,Z628⟩,⟨(R u127 Z1595 127),Z5269,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2316 u46 46),Z6299,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3517,(R (R Z7255 u28 28) u52 52),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7298,(R u1 Z14 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z4614 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5299,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z6523,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7636,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z897 82),(R Z4846 u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1822,Z5533,Z1822,Z1822⟩,⟨Z2660,Z6810,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5034 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5699 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6912,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z529,(R Z4342 u112 112),Z529,Z529⟩,⟨Z1369,(R (R Z5163 u84 84) u124 124),Z1369,Z1369⟩,⟨(R Z2161 u46 46),(R (R Z5835 u120 120) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨(R u7 Z720 7),(R (R Z4662 u112 112) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,(R Z5429 u124 124),Z1730,Z1730⟩,⟨Z2507,(R Z6721 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z291,Z3827,(R Z7703 u52 52),Z291⟩,⟨Z940,(R Z4885 u112 112),Z940,Z940⟩,⟨Z1856,Z5561,Z1856,Z1856⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),Z4078,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5063 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R (R Z5736 u112 112) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6960,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4409 u120 120),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,(R (R Z5185 u84 84) u124 124),Z1392,Z1392⟩,⟨(R Z2213 u44 44),(R (R Z5860 u120 120) u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7445 u28 28),(R u65 Z68 65)⟩,⟨(R u32 Z761 32),(R Z4703 u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1757,Z5473,Z1757,Z1757⟩,⟨Z2556,Z6742,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),Z3861,(R Z7736 u28 28),(R u71 Z318 71)⟩,⟨Z1023,(R (R Z4919 u84 84) u124 124),Z1023,Z1023⟩,⟨Z1899,(R Z5582 u124 124),Z1899,Z1899⟩,⟨Z2828,Z6863,Z2828,Z2828⟩⟩,⟨⟨(R Z466 u26 26),(R Z4130 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5103 u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2053,(R (R Z5771 u112 112) u120 120),Z2053,Z2053⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7014 u52 52),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u108 Z591 108),Z4490,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5231,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2270 108),Z6031,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3470,Z7222,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z157,Z3737,Z7585,Z157⟩,⟨(R (R Z809 u96 96) u112 112),Z4780,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,(R Z5496 u120 120),Z1789,Z1789⟩,⟨Z2640,Z6772,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),(R Z3903 u84 84),Z7777,(R u7 Z335 7)⟩,⟨Z1070,(R Z4977 u124 124),Z1070,Z1070⟩,⟨Z1928,(R Z5677 u120 120),Z1928,Z1928⟩,⟨(R (R Z2902 u54 54) u64 64),Z6889,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4226 u112 112),Z493,Z493⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5136 u84 84) u124 124),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u57 Z2097 57),(R Z5805 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,Z7061,Z3328,Z3328⟩⟩,⟨⟨Z635,Z4558,Z635,Z635⟩,⟨(R u32 Z1614 32),(R Z5274 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2332,Z6331,Z2332,Z2332⟩,⟨Z3524,Z7265,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z7332,(R u1 Z18 1)⟩,⟨(R Z699 u94 94),(R Z4638 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5305 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,(R Z6549 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R Z7665 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4860,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5540 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2664,Z6815,Z2664,Z2664⟩⟩,⟨⟨Z386,(R Z4024 u112 112),Z386,Z386⟩,⟨(R u7 Z1141 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R (R Z5705 u120 120) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z538,(R Z4359 u120 120),Z538,Z538⟩,⟨Z1375,(R (R Z5169 u84 84) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R (R Z5841 u112 112) u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3385,(R (R Z7135 u28 28) u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7423,(R u1 Z36 1)⟩,⟨(R u71 Z733 71),(R (R Z4667 u112 112) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5450,Z1740,Z1740⟩,⟨(R u57 Z2521 57),Z6726,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z295,Z3831,Z7712,Z295⟩,⟨Z956,(R Z4892 u124 124),Z956,Z956⟩,⟨(R u108 Z1861 108),(R Z5566 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2744 u54 54),(R Z6843 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R Z5067 u84 84),Z1177,Z1177⟩,⟨Z2030,(R Z5744 u120 120),Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4470,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1447,Z5210,Z1447,Z1447⟩,⟨(R u108 Z2220 108),Z5957,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3441,(R Z7186 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R (R Z7451 u28 28) u52 52),Z88⟩,⟨Z771,(R (R Z4722 u120 120) u124 124),Z771,Z771⟩,⟨Z1761,Z5477,Z1761,Z1761⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),Z6747,(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R Z7743 u28 28),(R u71 Z322 71)⟩,⟨Z1044,(R Z4935 u124 124),Z1044,Z1044⟩,⟨Z1905,Z5658,Z1905,Z1905⟩,⟨(R Z2849 u63 63),Z6868,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4154 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5107 u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5777 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7038,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z605,Z4500,Z605,Z605⟩,⟨(R u32 Z1554 32),Z5252,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),Z6073,(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3754,(R Z7592 u28 28),Z162⟩,⟨(R u1 Z825 1),(R Z4811 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,(R Z5501 u124 124),Z1794,Z1794⟩,⟨Z2645,Z6782,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z3935,Z7800,(R u7 Z339 7)⟩,⟨Z1076,(R Z5000 u124 124),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z5683,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z6893,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z503,Z4238,Z503,Z503⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5144 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z5817 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7072 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z646,Z4566,Z646,Z646⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5282 u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6405,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3531,Z7272,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7353 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4650 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨(R u127 Z2443 127),(R Z6623 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z267,Z3805,(R Z7687 u52 52),Z267⟩,⟨Z921,(R Z4866 u124 124),Z921,Z921⟩,⟨Z1847,Z5547,Z1847,Z1847⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6824,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4042 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R Z5045 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5721,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6933,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z544,Z4376,Z544,Z544⟩,⟨Z1379,(R (R Z5174 u84 84) u112 112),Z1379,Z1379⟩,⟨Z2202,(R (R Z5847 u112 112) u120 120),Z2202,Z2202⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7434 u28 28),(R u1 Z42 1)⟩,⟨(R u71 Z742 71),(R Z4682 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5462 u124 124),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3837,Z7717,(R u7 Z304 7)⟩,⟨(R Z966 u84 84),(R (R Z4901 u120 120) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1867,(R (R Z5570 u112 112) u124 124),Z1867,Z1867⟩,⟨Z2764,Z6848,Z2764,Z2764⟩⟩,⟨⟨Z451,Z4108,Z451,Z451⟩,⟨(R u32 Z1193 32),(R Z5091 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2041,(R (R Z5750 u120 120) u124 124),Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6987,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z580,Z4475,Z580,Z580⟩,⟨(R Z1470 u30 30),Z5216,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2224 108),Z5969,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3447,Z7194,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,Z7463,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z778 32),Z4746,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,(R Z5485 u120 120),Z1765,Z1765⟩,⟨(R u82 Z2602 82),Z6756,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R Z7751 u28 28),(R u71 Z327 71)⟩,⟨Z1051,(R Z4964 u124 124),Z1051,Z1051⟩,⟨Z1914,Z5664,Z1914,Z1914⟩,⟨(R u127 Z2865 127),(R Z6876 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z479,(R (R Z4178 u84 84) u120 120),Z479,Z479⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5111 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5784 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u127 Z3257 127),Z7048,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z620,(R Z4526 u112 112),Z620,Z620⟩,⟨(R Z1579 u63 63),Z5262,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),Z6149,(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩,⟨Z3508,(R Z7249 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z185,Z3759,Z7605,Z185⟩,⟨(R u82 (R u65 Z845 65) 82),Z4818,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1805,Z5521,Z1805,Z1805⟩,⟨Z2649,Z6788,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),(R Z3963 u120 120),(R Z7817 u52 52),(R u7 Z343 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5010 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,(R Z5689 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6898,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,(R Z4248 u124 124),Z515,Z515⟩,⟨Z1355,(R (R Z5150 u84 84) u112 112),Z1355,Z1355⟩,⟨(R u121 Z2125 121),(R (R Z5821 u112 112) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z7077,Z3353,Z3353⟩⟩,⟨⟨Z651,(R Z4580 u120 120),Z651,Z651⟩,⟨(R u1 Z1663 1),Z5287,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),(R Z6443 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7295,(R u1 Z7 1)⟩,⟨Z663,Z4602,Z663,Z663⟩,⟨Z1680,(R Z5294 u112 112),Z1680,Z1680⟩,⟨Z2406,Z6503,Z2406,Z2406⟩⟩,⟨⟨(R Z192 u84 84),Z3776,(R Z7616 u52 52),(R Z192 u84 84)⟩,⟨(R u65 Z854 65),(R Z4824 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5528,Z1817,Z1817⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),Z3990,(R Z7842 u52 52),(R u71 Z364 71)⟩,⟨(R u82 Z1114 82),(R Z5027 u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5695 u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,Z4334,Z523,Z523⟩,⟨(R Z1363 u28 28),(R (R Z5158 u84 84) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,(R Z5830 u124 124),Z2145,Z2145⟩,⟨Z3373,Z7102,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3627,Z7378,(R u65 Z28 65)⟩,⟨(R u7 Z714 7),(R Z4658 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5426,Z1724,Z1724⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6716,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3823,(R Z7694 u28 28),Z288⟩,⟨Z932,(R Z4881 u124 124),Z932,Z932⟩,⟨(R u108 Z1853 108),(R Z5557 u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2719,Z6834,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5052 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5730 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z6938,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,Z4403,Z551,Z551⟩,⟨Z1389,(R (R Z5180 u84 84) u120 120),Z1389,Z1389⟩,⟨Z2209,(R Z5855 u124 124),Z2209,Z2209⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R Z7442 u52 52),(R u65 Z65 65)⟩,⟨(R u71 Z751 71),(R Z4698 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6739,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R Z7732 u52 52),(R u7 Z315 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4915 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1894,(R Z5578 u120 120),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z463 u26 26),(R Z4116 u124 124),(R Z463 u26 26),(R Z463 u26 26)⟩,⟨(R u32 Z1202 32),(R Z5098 u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2048,(R Z5765 u120 120),Z2048,Z2048⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7007 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z588 108),Z4483,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1490,Z5227,Z1490,Z1490⟩,⟨Z2234,Z6003,Z2234,Z2234⟩,⟨Z3456,Z7216,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7486 u52 52),Z141⟩,⟨(R Z806 u112 112),(R Z4762 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1779,(R (R Z5492 u112 112) u124 124),Z1779,Z1779⟩,⟨Z2633,Z6764,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R Z7762 u28 28),(R u71 Z332 71)⟩,⟨Z1062,Z4973,Z1062,Z1062⟩,⟨Z1923,(R Z5670 u124 124),Z1923,Z1923⟩,⟨Z2888,Z6885,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z485 90),Z4214,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),(R (R Z5800 u112 112) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z629,Z4554,Z629,Z629⟩,⟨(R u127 Z1597 127),(R Z5270 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2318 u46 46),Z6305,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3519,(R Z7256 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7299,(R u1 Z15 1)⟩,⟨Z679,(R Z4616 u124 124),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5300 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2425 u63 63),(R Z6525 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7642,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4847 u124 124),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1825,Z5534,Z1825,Z1825⟩,⟨Z2661,Z6811,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),Z4014,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5036 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5700 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6915 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4351,Z531,Z531⟩,⟨Z1370,(R (R Z5165 u84 84) u112 112),Z1370,Z1370⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5838 u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3380,(R Z7126 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7416,(R u65 Z32 65)⟩,⟨(R u7 Z722 7),(R (R Z4663 u112 112) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,(R Z5447 u112 112),Z1731,Z1731⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3828,Z7705,Z292⟩,⟨Z941,(R (R Z4886 u112 112) u120 120),Z941,Z941⟩,⟨(R u108 Z1858 108),Z5562,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2740 u54 54),(R Z6840 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u65 Z427 65),Z4082,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5064 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5739,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6966,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4412 u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1393,(R (R Z5187 u84 84) u120 120),Z1393,Z1393⟩,⟨(R u108 Z2216 108),(R Z5864 u124 124),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3430,(R Z7165 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3679,(R Z7446 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z762,(R Z4712 u120 120),Z762,Z762⟩,⟨Z1758,(R Z5474 u112 112),Z1758,Z1758⟩,⟨Z2560,Z6743,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z3862,(R Z7738 u28 28),(R u71 Z319 71)⟩,⟨Z1032,(R Z4930 u112 112),Z1032,Z1032⟩,⟨Z1900,(R (R Z5584 u120 120) u124 124),Z1900,Z1900⟩,⟨Z2829,Z6864,Z2829,Z2829⟩⟩,⟨⟨Z467,(R Z4134 u84 84),Z467,Z467⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5104 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2054,(R (R Z5772 u112 112) u124 124),Z2054,Z2054⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7017,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u108 Z592 108),Z4494,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5232 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2272 108),Z6041,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3471,(R Z7225 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z158,Z3738,(R Z7586 u52 52),Z158⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4782 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1790,(R Z5497 u124 124),Z1790,Z1790⟩,⟨Z2642,Z6774,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),Z3915,(R Z7789 u52 52),(R u7 Z336 7)⟩,⟨Z1072,Z4996,Z1072,Z1072⟩,⟨Z1931,(R Z5678 u124 124),Z1931,Z1931⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6890,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z496,Z4234,Z496,Z496⟩,⟨(R u90 Z1317 90),(R Z5140 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2099 57),(R Z5809 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,Z7069,Z3333,Z3333⟩⟩,⟨⟨Z637,Z4559,Z637,Z637⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z5275 u124 124),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,⟨Z2334,(R Z6341 u52 52),Z2334,Z2334⟩,⟨Z3527,Z7266,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7341 u52 52),(R u65 Z19 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4642 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5307 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2439 127),(R Z6551 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3792,Z7667,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4861 u112 112),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5543,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2665,(R Z6816 u52 52),Z2665,Z2665⟩⟩,⟨⟨Z387,Z4026,Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R Z5040 u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R Z4362 u124 124),Z540,Z540⟩,⟨Z1376,(R (R Z5170 u84 84) u124 124),Z1376,Z1376⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5843 u112 112),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3386,Z7138,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7425,(R u1 Z37 1)⟩,⟨(R u71 Z736 71),Z4675,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,(R Z5452 u124 124),Z1741,Z1741⟩,⟨(R u57 Z2522 57),Z6728,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z296,Z3832,Z7713,Z296⟩,⟨Z958,(R Z4896 u124 124),Z958,Z958⟩,⟨(R u108 Z1862 108),(R Z5567 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2757,(R Z6845 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z436,Z4098,Z436,Z436⟩,⟨Z1182,(R Z5069 u84 84),Z1182,Z1182⟩,⟨Z2035,(R Z5745 u124 124),Z2035,Z2035⟩,⟨(R u121 Z3059 121),(R Z6982 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,Z4472,Z577,Z577⟩,⟨Z1461,Z5212,Z1461,Z1461⟩,⟨(R u108 Z2221 108),Z5959,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3443,Z7189,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,Z7454,(R u7 (R u1 Z89 1) 7)⟩,⟨Z773,(R (R Z4724 u120 120) u124 124),Z773,Z773⟩,⟨Z1762,(R Z5479 u124 124),Z1762,Z1762⟩,⟨Z2589,Z6749,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R Z7745 u28 28),(R u71 Z324 71)⟩,⟨Z1046,Z4960,Z1046,Z1046⟩,⟨Z1908,Z5659,Z1908,Z1908⟩,⟨(R Z2850 u63 63),Z6869,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z473,(R (R Z4162 u84 84) u112 112),Z473,Z473⟩,⟨Z1235,(R (R Z5108 u84 84) u112 112),Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z5779,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u127 Z3254 127),Z7042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z609,(R Z4502 u120 120),Z609,Z609⟩,⟨(R u32 Z1556 32),Z5253,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6075,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3503,Z7243,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3756,(R Z7594 u28 28),Z163⟩,⟨(R u1 Z827 1),Z4814,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1796,(R Z5503 u120 120),Z1796,Z1796⟩,⟨Z2646,(R Z6783 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z3939,(R Z7801 u52 52),(R u7 Z340 7)⟩,⟨Z1079,Z5002,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5684 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2938 57),Z6894,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z509,(R Z4242 u120 120),Z509,Z509⟩,⟨Z1341,(R (R Z5145 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u121 Z2119 121),(R Z5818 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z7073,Z3341,Z3341⟩⟩,⟨⟨Z647,Z4570,Z647,Z647⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5283 u124 124),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6407,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3534,Z7273,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨Z705,(R Z4651 u112 112),Z705,Z705⟩,⟨Z1713,Z5421,Z1713,Z1713⟩,⟨(R u127 Z2444 127),(R Z6645 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z268,Z3806,(R Z7688 u28 28),Z268⟩,⟨Z922,Z4870,Z922,Z922⟩,⟨Z1848,(R Z5548 u120 120),Z1848,Z1848⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6827 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4044 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5047,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5722 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6934,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z545,Z4382,Z545,Z545⟩,⟨Z1381,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1381,Z1381⟩,⟨Z2204,(R (R Z5848 u112 112) u124 124),Z2204,Z2204⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7437,(R u1 Z44 1)⟩,⟨(R u71 Z745 71),(R Z4685 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5465,Z1749,Z1749⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3839,Z7718,(R u7 Z305 7)⟩,⟨(R Z967 u84 84),(R Z4904 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨(R (R Z2766 u118 118) u125 125),Z6849,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R Z4110 u120 120),Z453,Z453⟩,⟨Z1195,(R Z5092 u84 84),Z1195,Z1195⟩,⟨Z2042,Z5757,Z2042,Z2042⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6990 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4476,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1472 u30 30),Z5218,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2225 108),Z5971,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3449,Z7195,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R Z7466 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z780,Z4747,Z780,Z780⟩,⟨Z1767,(R Z5486 u124 124),Z1767,Z1767⟩,⟨(R (R Z2607 u118 118) u122 122),Z6757,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z3876,(R (R Z7752 u28 28) u52 52),(R u71 Z328 71)⟩,⟨Z1053,Z4967,Z1053,Z1053⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨(R u127 Z2866 127),Z6877,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4182 u84 84) u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5112 u84 84) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5786 u120 120) u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7050,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z621,Z4535,Z621,Z621⟩,⟨Z1591,Z5264,Z1591,Z1591⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3510,(R Z7250 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3760,Z7607,(R Z188 u84 84)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4819 u112 112),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1813,Z5522,Z1813,Z1813⟩,⟨Z2651,Z6790,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),(R Z3967 u124 124),(R Z7821 u52 52),(R u7 Z344 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5017,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5690 u112 112) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2942 57),(R Z6899 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z518,Z4314,Z518,Z518⟩,⟨Z1358,(R Z5151 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7079,Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4582 u124 124),Z652,Z652⟩,⟨(R u1 Z1666 1),Z5288,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6489,Z2401,Z2401⟩,⟨Z3572,Z7284,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40664 ok40664)
