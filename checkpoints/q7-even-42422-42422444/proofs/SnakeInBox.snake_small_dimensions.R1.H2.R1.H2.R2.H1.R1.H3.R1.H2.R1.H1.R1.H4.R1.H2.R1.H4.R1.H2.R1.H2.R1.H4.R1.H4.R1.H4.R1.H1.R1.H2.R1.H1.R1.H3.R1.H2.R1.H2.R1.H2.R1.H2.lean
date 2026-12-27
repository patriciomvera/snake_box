import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s27378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 96218610196643) (lf 1035922479141093420) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159877) (lf 882780298319003656) (lf 7047159877) (lf 7047159877)) (node (lf 1925227) (lf 7969885243834116915238) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 8486258962213521129496) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416811) (lf 8412679167994082541622) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 7674512144379207122956) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 7674755366246876266558) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 6862999529118679597084) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 1026937269984690260) (lf 3557187605) (lf 3557187605)) (node (lf 5973401685) (lf 7453367392674450538516) (lf 5973401685) (lf 5973401685)) (lf 3309863)) (node (node (lf 981870491076804746) (lf 837761896110571560) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1441185969645944864) (lf 1071944680097038368) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15504023779) (lf 7453376406470775062560) (lf 15504023779) (lf 15504023779)) (lf 3375461))) (node (node (node (lf 1597579) (lf 981886982677020730) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 8412535051706494795828) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509478091) (lf 7010528434717234380808) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 7969849217236121141290) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 8486313005409049673752) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 7822338323837052616762) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 891789696731217932) (lf 5704933443) (lf 5704933443)) (node (lf 761917) (lf 8560181070686570725444) (lf 761917) (lf 761917))) (node (node (lf 99516339626117) (lf 918820092333621276) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 1026938369496318038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 7305658335394219212826) (lf 52232909840411) (lf 52232909840411)) (lf 3211577)) (node (node (lf 87971467575444) (lf 8634040089182418419752) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613893) (lf 909831586185822270) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 936839987327189028) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 116557561593940) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 954862084565925940) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 7453367386077380771848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877774) (lf 7305766433879904206896) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3288473613) (lf 117657945423896) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8486457149184428113996) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 7674701295563557027852) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 7969930299621600002122) (lf 3293453) (lf 3293453))) (node (node (lf 14362787986) (lf 1026906483659112476) (lf 14362787986) (lf 14362787986)) (node (lf 105015911211163) (lf 128657491050586) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 7674755346455666966554) (lf 6510321741) (lf 6510321741)) (lf 3293511)) (node (node (lf 53328528744465) (lf 6862999537914772619308) (lf 53328528744465) (lf 53328528744465)) (node (lf 954875284410613892) (lf 5682227753418909384712) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 909831583300042788) (lf 128108608643239) (lf 128108608643239)) (lf 3375485))) (node (node (node (lf 92368641532036) (lf 15435874315) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218878664867) (lf 1026919678603984948) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 7969930263337716285448) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7969930285327948841008) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 10201464856) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 7453178241490100633620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293467)) (node (node (lf 119307280490633) (lf 7895981175048344272936) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 7010528447911373914144) (lf 14967029966) (lf 14967029966)) (lf 3490133)) (node (node (lf 12013887651) (lf 8412634126500250615852) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121538) (lf 7305604282303086018568) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 1071975465952673828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 810733704162213916)))) (node (node (node (node (lf 548871) (lf 963869285632622644) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 8634103141776224976940) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352457) (lf 972852292208590856) (lf 5973352457) (lf 5973352457)) (node (lf 109412288167125515646877738) (lf 8191264187117543702566) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 6641602569237720039448) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 119858981978166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 8781316788803793485836) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 8781560010671462629438) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 8412526031313100505116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482930) (lf 14227865684) (lf 1482930) (lf 1482930)) (node (lf 53332287332377) (lf 7674755343157132083220) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 1286173) (lf 8412634124301227360296) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 111058929401892) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 7674755349754201849888) (lf 15772475619) (lf 15772475619)) (lf 3506533))) (node (node (node (lf 873787397950750852) (lf 954875280517398604) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2751782921) (lf 7822338320538517733428) (lf 2751782921) (lf 2751782921)) (node (lf 129206509461699) (lf 7453277314084833198088) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584194605) (lf 7674737340853250474026) (lf 7584194605) (lf 7584194605))) (node (node (lf 647215) (lf 819738702581776408) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 7305658327697637818380) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 7896161312436369653788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434217) (lf 14362083414) (lf 434217) (lf 434217)) (node (lf 122610245066907) (lf 7674611231267590848538) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 2214846491) (lf 981877085260431400) (lf 2214846491) (lf 2214846491)) (node (lf 5704884293) (lf 936857582399258694) (lf 5704884293) (lf 5704884293)) (node (lf 127558718603460) (lf 891806189405683748) (lf 127558718603460) (lf 127558718603460)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 119856096346202) (lf 13221666949) (lf 13221666949)) (node (lf 127555161366694) (lf 8412679166894570913844) (lf 127555161366694) (lf 127555161366694)) (node (lf 112713566560397) (lf 8560172030501967134728) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 7305793455477668479024) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 1035911484024815640) (lf 5435957257) (lf 5435957257)) (node (lf 3288703017) (lf 117661435084876) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726246480931749908) (lf 7674737324360576057356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260687) (lf 8781623067663315697738) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 8486529180390187106332) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466155389082) (lf 15301640288) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241755165) (lf 8781559990880253329434) (lf 6241755165) (lf 6241755165)) (lf 3490121)) (node (node (lf 88521156264080) (lf 8043591158634331406380) (lf 88521156264080) (lf 88521156264080)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 972885277557686308) (lf 135805324288199) (lf 135805324288199)) (lf 3473789))) (node (node (node (lf 221195) (lf 1138800) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 1053941276368257076) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 8781623031379431981064) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560262124484747264048) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 7895963154052764991516) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1053954470507790412) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 7010483405318030360596) (lf 135804653084887) (lf 135804653084887)) (lf 3522845)) (node (node (lf 32437673631771) (lf 8486276985408123666472) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309487) (lf 792708309462679560) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 7674638256163890004000) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 55528357437477) (lf 7896161321232462676012) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 720650709586149384) (lf 5973270597) (lf 5973270597)) (node (lf 62129454243941) (lf 7305703377987562766374) (lf 62129454243941) (lf 62129454243941)) (lf 810740301231980584)))) (node (node (node (node (lf 548899) (lf 1053941278180196404) (lf 548899) (lf 548899)) (node (lf 1035923583082487970) (lf 1035922479812231212) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12101532535098593280008) (lf 7305658325498614562824) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 129207851638955) (lf 8191327237512327004198) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 8633850929201975492632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 100063075106870) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440332) (lf 6493947545257412608012) (lf 14027440332) (lf 14027440332)) (node (lf 16510681304) (lf 8781587032269226901566) (lf 16510681304) (lf 16510681304))) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1035944470044786772) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 6125039693076896153626) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)) (node (node (lf 18143888187405) (lf 7896161319033439420456) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 855777395541000234) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 8781559994178788212768) (lf 15772442787) (lf 15772442787)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 1035940073810214988) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 8633995059783214399540) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 7231979435594699227144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7969903260431649685546) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 8486421091800106762264) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 12483035194) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 7453250294686092181516) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7969903275824812474438) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957885309060) (lf 8486457122796149047324) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405152774043533336) (lf 1053959968065929302) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122060489179290) (lf 7453340374375221149722) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 6375596059) (lf 1053934678895755304) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 972891876976427088) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 855780690384781348) (lf 61029942616135) (lf 61029942616135)) (lf 3391859))) (node (node (node (lf 581639) (lf 126453166162016) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8634058110177997701172) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 8191246156226359771144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 7453376415266868084784) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940489) (lf 8634103130781108699160) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526761) (lf 1026932871938179148) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 8191264172823892541452) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 8560289163674697580624) (lf 3195157) (lf 3195157))) (node (node (lf 10805780629) (lf 8634112140179386712092) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 128650377511008) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 8781650062872800903194) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293515)) (node (node (lf 10805772432) (lf 810742498443296812) (lf 10805772432) (lf 10805772432)) (node (lf 56630151012419) (lf 7969624018563054534664) (lf 56630151012419) (lf 56630151012419)) (node (lf 127008828350631) (lf 936859778536783908) (lf 127008828350631) (lf 127008828350631)) (lf 702645114081869848))) (node (node (node (lf 1269899) (lf 7822122132363240767512) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 7822338321638029361206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 666609713080860684) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7674728344649111994430) (lf 1728691) (lf 1728691))) (node (node (lf 1466515) (lf 8633832917002489233436) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 8412679184486756958292) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 909808493555646484) (lf 122609976631495) (lf 122609976631495)) (lf 3178789)) (node (node (lf 85232590831888008332066826) (lf 6862999535715749363752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 909804098395127820) (lf 12819284142) (lf 12819284142)) (node (lf 12986944728738600517664) (lf 7305766425083811184672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490139)) (node (node (lf 88255274378863047984037892) (lf 116559775957036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094343) (lf 7453205256490795139080) (lf 7047094343) (lf 7047094343)) (node (lf 62129454227497) (lf 7305766428382346068006) (lf 62129454227497) (lf 62129454227497)) (lf 1053934681110429736)))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 11543642156) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 8191102041038283653128) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 7969786166841337839658) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 7896017195049270280216) (lf 139275) (lf 139275)) (node (lf 11611226252) (lf 1035927977370370102) (lf 11611226252) (lf 11611226252)) (node (lf 14027423888) (lf 6125039685380314759180) (lf 14027423888) (lf 14027423888)) (node (lf 1007725) (lf 8781695118660283990078) (lf 1007725) (lf 1007725))) (node (node (lf 117108525703317) (lf 837755300114546716) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292339) (lf 14227996756) (lf 12819292339) (lf 12819292339)) (node (lf 1794139) (lf 7969714100451206758426) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 88521223397517) (lf 954855487496159272) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 936845487771353136) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 8781587015776552484896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 963886877818667092) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 8043735278220454035508) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 7969849198544423469064) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 8191291210914331230250) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 113261375783050) (lf 8412670144302153367576) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040468655) (lf 12483166266) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 7453277316283856453644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765))) (node (node (lf 12215058578) (lf 8412679153700431380508) (lf 12215058578) (lf 12215058578)) (node (lf 32439015923739) (lf 119854284406874) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 7969876230037792391194) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 2214830105) (lf 125355600674856) (lf 2214830105) (lf 2214830105)) (node (lf 117111747289221) (lf 1071971068778758224) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 936845484885409828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 1053967666459263076) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 98963563479092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 7969903241739952013320) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 7674755358550294872112) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715081) (lf 1035911484695953432) (lf 10805715081) (lf 10805715081)) (node (lf 797232803100295312) (lf 13690994764) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 8191327223218675843084) (lf 118761551593620) (lf 118761551593620)) (lf 3162395)) (node (node (lf 14563942553) (lf 10469900316) (lf 14563942553) (lf 14563942553)) (node (lf 499757) (lf 1053967664647323748) (lf 499757) (lf 499757)) (node (lf 122610245099727) (lf 972865486348124192) (lf 122610245099727) (lf 122610245099727)) (lf 3375445)) (node (node (lf 2886000675) (lf 100067101294636) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 7969660047360073564168) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 972891874627551268) (lf 135805189808295) (lf 135805189808295)) (lf 83572212629528))) (node (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 954863183003811894) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 7010429357724455305228) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 7969885257028256448574) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 6862963500321660567580) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8412697198885266473044) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 7453277320681902964756) (lf 16577650887) (lf 16577650887)) (lf 3162407)) (node (node (lf 120407060603027) (lf 8486313014205142695976) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228259873) (lf 891800695001890848) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 8191210140623480274976) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 981879283209945132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047012361) (lf 8560009900915381501960) (lf 7047012361) (lf 7047012361)) (node (lf 128108608659625) (lf 8781505954281794551846) (lf 128108608659625) (lf 128108608659625)) (lf 837764098019508268))))) (node (node (node (node (node (lf 155653) (lf 837768496066019380) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 1053936877919010860) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973254153) (lf 891787497707962376) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 8781541983078813581350) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 8633832914803465977880) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 963870383332311094) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 7969660049559096819724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023639) (lf 7969903271426765963326) (lf 2023639) (lf 2023639))) (node (node (lf 46732801187861) (lf 7822230220953321111580) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074917) (lf 1035944469373648980) (lf 4094074917) (lf 4094074917)) (node (lf 6510288983) (lf 7674728321559367811092) (lf 6510288983) (lf 6510288983)) (lf 3326247)) (node (node (lf 981886983818403978) (lf 8633913988392851816488) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1597507) (lf 96765278027812) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 7674737335355692335136) (lf 15772459235) (lf 15772459235)) (lf 3391845))) (node (node (node (lf 1335443) (lf 1026922978950807610) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 100067638165556) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 7453250292487068925960) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 8560145027595900534826) (lf 7315742765) (lf 7315742765))) (node (node (lf 385031) (lf 8633886957998994522136) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 112162668904506) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 909804095509135372) (lf 6107619411) (lf 6107619411)) (node (lf 14020074998952721350716) (lf 7674755369545411149892) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 117108525670533) (lf 8633995046589074866204) (lf 117108525670533) (lf 117108525670533)) (node (lf 450613) (lf 1035945568885276758) (lf 450613) (lf 450613)) (node (lf 104576584825608357357961290) (lf 7453232287984164061210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277113)) (node (node (lf 87971467575436) (lf 117659019165736) (lf 87971467575436) (lf 87971467575436)) (node (lf 6778560579) (lf 909831586588475454) (lf 6778560579) (lf 6778560579)) (node (lf 128108474425541) (lf 999890383049900068) (lf 128108474425541) (lf 128108474425541)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 117657073090646) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 116560312827956) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939107644646129676) (lf 7674728314962298044424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 7453340386469849055280) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957261) (lf 8486484142194890063896) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8634031101774372962380) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 7969849200743446724620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162383) (lf 8191291228506517274698) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 1035913683048071196) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 14630649946) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 7969903251635556663322) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 6509830169) (lf 7527082324569524437036) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878448541828) (lf 5903588682303826657288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726957799) (lf 936853181466918948) (lf 135805726957799) (lf 135805726957799)) (lf 3391869))) (node (node (node (lf 92369178402948) (lf 15436177510) (lf 92369178402948) (lf 92369178402948)) (node (lf 129204361732267) (lf 125356405981236) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 8191291192222633558024) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 8191291214212866113584) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 6346436651858344083484) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8634112166567665778764) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8559982885914686996500) (lf 119311441748167) (lf 119311441748167)) (lf 3326235)) (node (node (lf 119307817394313) (lf 8043555127638289121320) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341815) (lf 15435956326) (lf 4228341815) (lf 4228341815)) (node (lf 122610177982670) (lf 7453250305681208459296) (lf 122610177982670) (lf 122610177982670)) (lf 3539285)) (node (node (lf 15235113123) (lf 8633995055385167888428) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178887) (lf 7453178234893030866952) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266164902) (lf 7305676356389798494246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954848892238331932)))) (node (node (node (node (lf 286731) (lf 981883684142137396) (lf 286731) (lf 286731)) (node (lf 100617059360931) (lf 1026915280557473836) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047094281) (lf 999873890375467016) (lf 7047094281) (lf 7047094281)) (node (lf 131407411962059) (lf 8560199068592405823526) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 7822194189957278826520) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 1026920777310273590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965261) (lf 693631310845132812) (lf 7583965261) (lf 7583965261)) (node (lf 16577650871) (lf 7969930293024530235454) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 810733702350274588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148162708) (lf 8634103163766457532500) (lf 12148162708) (lf 12148162708)) (node (lf 5973385241) (lf 7969903248337021779988) (lf 5973385241) (lf 5973385241)) (lf 3260715)) (node (node (lf 18143888236565) (lf 8633995053186144632872) (lf 18143888236565) (lf 18143888236565)) (node (lf 97322144410151951708749891) (lf 114357464334372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 7969903254934091546656) (lf 15504007363) (lf 15504007363)) (lf 3539301))) (node (node (node (lf 1089541) (lf 981896878281670732) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 8043699249423435006004) (lf 7046766631) (lf 7046766631)) (node (lf 129207314768067) (lf 7674638242969750470664) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693645) (lf 7969885246033140170794) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 100065759117336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 963872581281824826) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7453232280287582666764) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 8560226106682844512324) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 8043735265026314502172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434201) (lf 125358687682646) (lf 434201) (lf 434201)) (node (lf 122610245001371) (lf 7010555466210603302938) (lf 122610245001371) (lf 122610245001371)) (lf 3211583)) (node (node (lf 4228128799) (lf 119858042454056) (lf 4228128799) (lf 4228128799)) (node (lf 6778626117) (lf 972886379418288198) (lf 6778626117) (lf 6778626117)) (node (lf 15369781444) (lf 909820588183601188) (lf 15369781444) (lf 15369781444)) (lf 3482023))) (node (node (node (lf 882786900221427845) (lf 119856096477274) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127554691580040) (lf 963869283820683316) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724033677) (lf 7453376393276635529224) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 7453367408067613327408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1053925882802733080) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 981896875395989580) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 7969885229540465754124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293455) (lf 8781650089261079969866) (lf 3293455) (lf 3293455))) (node (node (lf 2214797321) (lf 8634103132980131954716) (lf 2214797321) (lf 2214797321)) (node (lf 102816283967642) (lf 1053968763756265568) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 7969930273233320935450) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 88521156264080) (lf 810742497369554988) (lf 88521156264080) (lf 88521156264080)) (node (lf 6912794691) (lf 7305541231908302716936) (lf 6912794691) (lf 6912794691)) (node (lf 128108608413863) (lf 909835981346619428) (lf 128108608413863) (lf 128108608413863)) (lf 3506557))) (node (node (node (lf 352267) (lf 6198808653873847435288) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 8781695088973470040072) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8781623053369664536624) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 8043537106642709839900) (lf 1220755) (lf 1220755)) (node (lf 12550840499) (lf 128656551526476) (lf 12550840499) (lf 12550840499)) (node (lf 14967054551) (lf 7453205263087864905748) (lf 14967054551) (lf 14967054551)) (lf 3178785)) (node (node (lf 50031738724379) (lf 8633850937998068514856) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192430) (lf 936823497136144392) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 7969786161343779700768) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 55528894308389) (lf 954857685445673004) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012421) (lf 6125039683181291503624) (lf 7047012421) (lf 7047012421)) (node (lf 7047274597) (lf 7453277330577507614758) (lf 7047274597) (lf 7047274597)) (lf 837761898996252712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375549492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 126455380754476) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1663051) (lf 7453232278088559411208) (lf 1663051) (lf 1663051)) (node (lf 130857656139978) (lf 7010555475006696325162) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7526974222789667537028) (lf 774702706307989528) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634470540) (lf 12214599734) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 7010456379322219577356) (lf 114912791199888) (lf 114912791199888)) (node (lf 1007723) (lf 8191327250706466537534) (lf 1007723) (lf 1007723))) (node (node (lf 117110136283283) (lf 7822257242551085383708) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405351) (lf 126458065109076) (lf 3691405351) (lf 3691405351)) (node (lf 14564384921) (lf 7010483408616565243930) (lf 14564384921) (lf 14564384921)) (lf 3440941)) (node (node (lf 85837127663781805736280084) (lf 8043735271623384268840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 909820591069544490) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 7969930276531855818784) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 1053954472319729740) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 918833287546896436) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 7305766411889671651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 8191264189316566958122) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 918817894384107544) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 7969759128750899150860) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 8781560015069509140550) (lf 3227913) (lf 3227913))) (node (node (lf 12282175635) (lf 954848890426392604) (lf 12282175635) (lf 12282175635)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 7969849208440028119066) (lf 120410617757850) (lf 120410617757850)) (lf 3408193)) (node (node (lf 6375858207) (lf 92366493712424) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 999913474338046032) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 882802288551657508) (lf 61029942616103) (lf 61029942616103)) (lf 3473779))) (node (node (node (lf 1122313) (lf 9329049696) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 119858847760436) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968260748) (lf 8560181037701221892104) (lf 114362968260748) (lf 114362968260748)) (node (lf 13577312605488510992464) (lf 7674737344151785357360) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 1026904285441196056) (lf 10805715085) (lf 10805715085)) (node (lf 97318390276241) (lf 1035940071327137868) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708356) (lf 8560199054298754662412) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227925) (lf 8781650092559614853200) (lf 3227925) (lf 3227925))) (node (node (lf 10268876937) (lf 126454307012636) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 15704342624) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393756454942) (lf 747685501624156192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342667)) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 5682263782215928414216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 972888576092618788) (lf 135805726941383) (lf 135805726941383)) (lf 810731505138958360))) (node (node (node (lf 1400971) (lf 8043483061248158040088) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 8412634131997808754742) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 6124985642184786214924) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 7969876249829001691198) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1728659) (lf 756690506821730332) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 8634040113371674230868) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 999880487445233684) (lf 135804653068487) (lf 135804653068487)) (lf 3195173)) (node (node (lf 85232590957989897477251082) (lf 7822230227550390878248) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192430) (lf 909804098797781004) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600452128) (lf 7453340377673756033056) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277151)) (node (node (lf 88255274414891845003001860) (lf 8634040091381441675308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436399625) (lf 7674566185375712411656) (lf 5436399625) (lf 5436399625)) (node (lf 7047258153) (lf 7453340380972290916390) (lf 7047258153) (lf 7047258153)) (lf 11274616843)))) (node (node (node (node (lf 1597573) (lf 12214255627) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 7527091336166825705524) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8560036922513145774088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 7305766430581369323562) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 8043591147639215128600) (lf 253969) (lf 253969)) (node (lf 11812577420) (lf 126456051843126) (lf 11812577420) (lf 11812577420)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 7674737355146901635140) (lf 1007709) (lf 1007709))) (node (node (lf 99516071190661) (lf 102265050841116) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388647) (lf 981902372954128470) (lf 12282388647) (lf 12282388647)) (node (lf 52233044189259) (lf 765696601867190298) (lf 52233044189259) (lf 52233044189259)) (lf 3211569)) (node (node (lf 86322065875085) (lf 116559507521576) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 972874284790382640) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 8191327234213792120864) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260783))) (node (node (node (lf 2483200005) (lf 116557561462868) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 954862083492184116) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 8191210127429340741640) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 8781587021274110623786) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 8634031073187070640152) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 8043735291414593568844) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 7969786150348663422988) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149))) (node (node (lf 14362542226) (lf 981870487116922908) (lf 14362542226) (lf 14362542226)) (node (lf 94905178124558541550665770) (lf 14630518874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869901) (lf 7453376403172240179226) (lf 6241869901) (lf 6241869901)) (lf 3457347)) (node (node (lf 53328528777241) (lf 126455112319016) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 999917872384557144) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 972874282441244708) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 125353654616164) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532267570048622602) (lf 12080382004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 8191264170624869285896) (lf 5436465227) (lf 5436465227)) (node (lf 1007735) (lf 7969903263730184568880) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 126454038577176) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 8486529206778466173004) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 693635708891643924) (lf 1761367) (lf 1761367)) (lf 3195163)) (node (node (lf 14563877001) (lf 6641602578033813061672) (lf 14563877001) (lf 14563877001)) (node (lf 499741) (lf 128658162139236) (lf 499741) (lf 499741)) (node (lf 122610177982670) (lf 999887084515000352) (lf 122610177982670) (lf 122610177982670)) (lf 3391829)) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 5903651732698609958920) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 999913472794427428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1026904287253135384))) (node (node (node (lf 80999653353768227677749252) (lf 6346436649659320827928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8412670160794827784246) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7231790286609372577804) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 8191246185913173721150) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496403) (lf 7822194192156302082076) (lf 15944596496403) (lf 15944596496403)) (node (lf 6863008549520194945170) (lf 8486484175180238897236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 8191147083631627206676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 120409073885339) (lf 810740299420041256) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 891800695404544032) (lf 499761) (lf 499761)) (node (lf 7181475939) (lf 7305793446681575456800) (lf 7181475939) (lf 7181475939)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352517) (lf 747672307484622856) (lf 5973352517) (lf 5973352517)) (node (lf 15638257833) (lf 7453367402570055188518) (lf 15638257833) (lf 15638257833)) (lf 963864887586111532))))) (node (node (node (node (node (lf 286725) (lf 918833289358835764) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 94565516967980) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 909801896485879816) (lf 7046995977) (lf 7046995977)) (node (lf 109412288176133265261609034) (lf 7674755353052736733222) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479126669) (lf 756688307798474776) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 8191264200311683235902) (lf 2023607) (lf 2023607))) (node (node (lf 83417800140907063963435012) (lf 8043591149838238384156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 1053958868151566420) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 7453376399873705295892) (lf 53332287348761) (lf 53332287348761)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 102265856147496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 108859906113572) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7969885240535582031904) (lf 15369789635) (lf 15369789635)) (lf 3424613))) (node (node (node (lf 1597587) (lf 102263910432826) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 837768493180338228) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 7231916385199915925512) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194661) (lf 7453367404769078444074) (lf 7584194661) (lf 7584194661))) (node (node (lf 385055) (lf 810731503327019032) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 8412670162993851039802) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 936825693676011532) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 918820093407363100) (lf 117110136348821) (lf 117110136348821)) (node (lf 450601) (lf 1053959967663194198) (lf 450601) (lf 450601)) (node (lf 104576584825608357357961242) (lf 7674593216869081333786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359035)) (node (node (lf 86321998758028) (lf 981877084186689576) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 936856482887630916) (lf 46734412128323) (lf 46734412128323)) (node (lf 127558718603460) (lf 1044926379994693668) (lf 127558718603460) (lf 127558718603460)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 1026938372113596502) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 8043744285419708792884) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114897932) (lf 7969876220142187741192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1076488969238724782) (lf 7969849220534656024624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 119856968712216) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 954875278705459276) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 7453367388276404027404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211535) (lf 8781587038866296668234) (lf 3211535) (lf 3211535))) (node (node (lf 2214797333) (lf 85769423945756) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454634) (lf 1053967664244621408) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241820749) (lf 8191264180520473935898) (lf 6241820749) (lf 6241820749)) (lf 3408201)) (node (node (lf 87046200935750735069642768) (lf 7822230229749414133804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276495052932) (lf 630578717038575624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 972881979022753828) (lf 131407277777095) (lf 131407277777095)) (lf 3416479))) (node (node (node (lf 92369178460297) (lf 128652189499498) (lf 92369178460297) (lf 92369178460297)) (node (lf 102815948431523) (lf 1035926877858742324) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 8560226073697495678984) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 8781587024572645507120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252833928) (lf 6641584557038233780252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 1035940071998275660) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 720657306655916052) (lf 14564384979) (lf 14564384979)) (lf 3375389)) (node (node (lf 972865490711117960) (lf 774711501327269928) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309023) (lf 15704391786) (lf 4228309023) (lf 4228309023)) (node (lf 53332690051161) (lf 7305703374689027883040) (lf 53332690051161) (lf 53332690051161)) (lf 3359063)) (node (node (lf 1017911383730471075) (lf 918828889500385324) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1035945575865442498) (lf 7674539163777948139528) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870067985174806694) (lf 7453250308979743342630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10470121500)))) (node (node (node (node (lf 548875) (lf 98965375418420) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159817) (lf 1044909887320260616) (lf 7047159817) (lf 7047159817)) (node (lf 131407411962027) (lf 8781559997477323096102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552835717) (lf 774702705234247704) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 1035927976699232310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 6125012663782550487052) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577798361) (lf 8191291221909447508030) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148162708) (lf 125358553464916) (lf 12148162708) (lf 12148162708)) (node (lf 6510288921) (lf 8781559987581718446100) (lf 6510288921) (lf 6510288921)) (lf 3309867)) (node (node (lf 18143888236557) (lf 918826690477129768) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 118755510911012) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 8191264183819008819232) (lf 15504007331) (lf 15504007331)) (lf 3359079))) (node (node (node (lf 872488965) (lf 112159514951756) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 918833286473154612) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 7969786148149640167432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 8781541985277836836906) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 7822338305145354944536) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7010528436916257636364) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 8191327254005001420868) (lf 3482023) (lf 3482023))) (node (node (lf 7822230218758660702340) (lf 954848889352650780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557105689) (lf 1035945569556414550) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244874) (lf 7453277323980437848090) (lf 122060489244874) (lf 122060489244874)) (lf 3244351)) (node (node (lf 6375612447) (lf 1026913080728879144) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 1044943973456347206) (lf 6778691653) (lf 6778691653)) (node (lf 15571132612) (lf 936842186350477348) (lf 15571132612) (lf 15571132612)) (lf 3506545))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 1044931881915957384) (lf 117659824472116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114362968260804) (lf 7674737322161552801800) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 7674728336952530599984) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 83570400690200) (lf 5436088337) (lf 5436088337)) (node (lf 7583703081) (lf 8412697194487219961932) (lf 7583703081) (lf 7583703081)) (node (lf 119311307530437) (lf 7674755338759085572108) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 8191327260602071187536) (lf 3326223) (lf 3326223))) (node (node (lf 5972959257) (lf 1026906484464451612) (lf 5972959257) (lf 5972959257)) (node (lf 855786745484361882) (lf 126451354222688) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 8781587012478017601562) (lf 53332690034775) (lf 53332690034775)) (lf 3195211)) (node (node (lf 10805805208) (lf 8412526040109193527340) (lf 10805805208) (lf 10805805208)) (node (lf 6912860231) (lf 7453115184498247565320) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 936857579513495588) (lf 131407143526599) (lf 131407143526599)) (lf 3539325))) (node (node (node (lf 614411) (lf 6346382606463792283672) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 12080513076) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 5682263784414951669772) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7305793463174249873470) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 756690505747988508) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 13691125836) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 7674566191972782178324) (lf 135804250415303) (lf 135804250415303)) (lf 3211553)) (node (node (lf 50031738740763) (lf 774711502401011752) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819316918) (lf 972852294557827080) (lf 12819316918) (lf 12819316918)) (node (lf 53332287299617) (lf 8191147090228696973344) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 7231844327605877866504) (lf 4765294601) (lf 4765294601)) (node (lf 7584161895) (lf 7969786164642314584102) (lf 7584161895) (lf 7584161895)) (lf 1026913083346157608)))) (node (node (node (node (lf 1138821) (lf 12080021515) (lf 1138821) (lf 1138821)) (node (lf 1035927981531660455) (lf 1053936878321745964) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829979623499) (lf 7674593206973476683784) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139946) (lf 7305703380186586021930) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046280383705464964) (lf 94568200896536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11812577450) (lf 1026920778115612726) (lf 11812577450) (lf 11812577450)) (node (lf 114912791199888) (lf 7453178237092054122508) (lf 114912791199888) (lf 114912791199888)) (node (lf 1007707) (lf 8781623061066245931070) (lf 1007707) (lf 1007707))) (node (node (lf 86321931657349) (lf 7896044218846057807900) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309031) (lf 1053958868554301524) (lf 4228309031) (lf 4228309031)) (node (lf 14564368537) (lf 7453205266386399789082) (lf 14564368537) (lf 14564368537)) (lf 3457325)) (node (node (lf 85837127663781805736280076) (lf 954855486422417448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 909820591472197674) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 8191291205416773091360) (lf 1876069) (lf 1876069)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 112159515082828) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 112162266251316) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 8560199070791429079082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 112160387203096) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 7010555458514021908492) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 7969930297422576746566) (lf 3260681) (lf 3260681))) (node (node (lf 14429905049) (lf 116558702215196) (lf 14429905049) (lf 14429905049)) (node (lf 33539064422427) (lf 14362214486) (lf 33539064422427) (lf 33539064422427)) (node (lf 999919527894007962) (lf 8191210137324945391642) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440961)) (node (node (lf 1318945) (lf 11275075624) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1044949471014486096) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 891809487940616228) (lf 57731273252903) (lf 57731273252903)) (lf 3506547))) (node (node (node (lf 1677860873) (lf 1138784) (lf 1677860873) (lf 1677860873)) (node (lf 58827831877675) (lf 1026919677798645812) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 8781541966586139164680) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488510992432) (lf 7969885249331675054128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 125354526933016) (lf 11879456909) (lf 11879456909)) (node (lf 797232803100295312) (lf 1053954470105055308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551708308) (lf 7969930265536739541004) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277077) (lf 8781695128555888640080) (lf 3277077) (lf 3277077))) (node (node (lf 14563877013) (lf 1053928082228723740) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 917600) (lf 4094124061) (lf 4094124061)) (node (lf 12913153249393488019486) (lf 792721498568949792) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457357)) (node (node (lf 2617548835) (lf 819749696624312364) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 5903624711100845686792) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941351) (lf 999910174259494948) (lf 135805726941351) (lf 135805726941351)) (lf 918817896196046872))) (node (node (node (lf 1663115) (lf 8412417942723020161048) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 112162400469046) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 6272559594774731063308) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7453376422963449479230) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 7453232284685629177876) (lf 14967038151) (lf 14967038151)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 810740298346299432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516145) (lf 720657312494387220) (lf 516145) (lf 516145)) (node (lf 12986944727638820388896) (lf 7674701306558673305632) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3318163)) (node (node (lf 1368103) (lf 963864885774172204) (lf 1368103) (lf 1368103)) (node (lf 7047159879) (lf 7969714090555602108424) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 7969849215037097885734) (lf 7584161833) (lf 7584161833)) (lf 11275427880)))) (node (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 7822239241346715402292) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 8781397851398063046664) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194667) (lf 7453340383171314171946) (lf 7584194667) (lf 7584194667))) (node (node (lf 385041) (lf 810731502253277208) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 7453205258689818394636) (lf 5839167571) (lf 5839167571)) (node (lf 893021) (lf 7969885260326791331908) (lf 893021) (lf 893021))) (node (node (lf 117108257235077) (lf 7822338307344378200092) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292327) (lf 981902374027870294) (lf 12819292327) (lf 12819292327)) (node (lf 52233044189211) (lf 792718200034066458) (lf 52233044189211) (lf 52233044189211)) (lf 3424565)) (node (node (lf 88521223348365) (lf 8043744278822639026216) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 999895882152001584) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 792724797103849508) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1026937272601968724) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 8412670159695316156468) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 8560145008904202862600) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 8191327239711350259754) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 954846691403137048) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 954875277631717452) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 7231979437793722482700) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 8781623065464292442182) (lf 3244301) (lf 3244301))) (node (node (lf 117659959230610) (lf 8486484144393913319452) (lf 117659959230610) (lf 117659959230610)) (node (lf 94905178124558541550665754) (lf 125358956118106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 7674737332057157451802) (lf 6241869853) (lf 6241869853)) (lf 3227975)) (node (node (lf 53328528777233) (lf 1053934679298490408) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 1044957167193227358) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 999895880608120868) (lf 131407277777123) (lf 131407277777123)) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 15301959780) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90068884532266470469812234) (lf 8486529193584326639668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465223) (lf 8560199052099731406856) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 8191264192615101841456) (lf 1007715) (lf 1007715))) (node (node (lf 14026940553) (lf 1053925883205468184) (lf 14026940553) (lf 14026940553)) (node (lf 97318457376912) (lf 8634103159368411021388) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775721043) (lf 6125012668180596998164) (lf 52232775721043) (lf 52232775721043)) (lf 3244315)) (node (node (lf 88520954912905) (lf 6715389554328785485864) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074925) (lf 15301738596) (lf 4094074925) (lf 4094074925)) (node (lf 14967062742) (lf 7453232291282698944544) (lf 14967062742) (lf 14967062742)) (lf 3424597)) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 117661570228418) (lf 693629111821877256) (lf 117661570228418) (lf 117661570228418)) (node (lf 9076870068535266394278) (lf 999917870841004068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1053925885017407512))) (node (node (node (lf 81000833945388945089052676) (lf 756688306724732952) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350187) (lf 116560447045686) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 7305577262904345001996) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 8560181067388035842110) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 8412490002516081475612) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8634058127770183745620) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7453340371076686266388) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (node (lf 499745) (lf 936836691678330912) (lf 499745) (lf 499745)) (node (lf 7181492323) (lf 7453367399271520305184) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 88859811120685952419553286) (lf 119858310889516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094341) (lf 765686706262540296) (lf 7047094341) (lf 7047094341)) (node (lf 15638241449) (lf 7453376409769309945894) (lf 15638241449) (lf 15638241449)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 548869) (lf 954862086377865268) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 11543511084) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159889) (lf 936823494652755976) (lf 7047159889) (lf 7047159889)) (node (lf 109412288176133265261609002) (lf 7969903258232626429990) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350157) (lf 981884780768084022) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412365) (lf 8559955859918876213260) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 8560199081786545356862) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 810733701276532764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025196665124454420) (lf 116555749523540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 7969885233938512265236) (lf 6510288981) (lf 6510288981)) (lf 3195179)) (node (node (lf 981886983751221386) (lf 918826689403387944) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 111058526748708) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 8560181050895361425440) (lf 15369789603) (lf 15369789603)) (lf 3457381))) (node (node (node (lf 1597603) (lf 12483387450) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 102266661453876) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314784459) (lf 7305703361494888349704) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194637) (lf 7453376411968333201450) (lf 7584194637) (lf 7584194637))) (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8486457139288823463994) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 972854491231846412) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 112160655638556) (lf 117110136283269) (lf 117110136283269)) (node (lf 450585) (lf 117655261151318) (lf 450585) (lf 450585)) (node (lf 104576584816600607743361050) (lf 7453250302382673575962) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506491)) (node (node (lf 87971467526284) (lf 8634058103580927934504) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042021443) (lf 936857581996605510) (lf 55531042021443) (lf 55531042021443)) (node (lf 15571132642) (lf 855777391849848868) (lf 15571132642) (lf 15571132642)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 117657073221718) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 963869282746941492) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724082885) (lf 8191237149027105013768) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344681134) (lf 8191210149419573297200) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 3288473609) (lf 1026904284635856920) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 7453376395475658784780) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3244303) (lf 8191327257303536304202) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 10469769244) (lf 1677893641) (lf 1677893641)) (node (lf 104466155454618) (lf 125351842578528) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820701) (lf 8560199061995336056858) (lf 6241820701) (lf 6241820701)) (lf 3457353)) (node (node (lf 88521223381137) (lf 7896017206044386557996) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964839556) (lf 6272523563778688778248) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777063) (lf 909834881834975268) (lf 131407277777063) (lf 131407277777063)) (lf 3441021))) (node (node (node (lf 106507) (lf 15704612970) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 8781587002582412951560) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8191327243009885143088) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 7822176177757792567324) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 6125039689778361270292) (lf 122610110881991) (lf 122610110881991)) (lf 3391773)) (node (node (lf 1269787) (lf 8412490009113151242280) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 74775045373960) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 7453277327278972731424) (lf 53332690018385) (lf 53332690018385)) (lf 3408215)) (node (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 7969687068957837836296) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 8781415882289246978086) (lf 1908841) (lf 1908841)) (lf 774711504212951080)))) (node (node (node (node (lf 286739) (lf 1026919680415924276) (lf 286739) (lf 286739)) (node (lf 819750800968704162) (lf 8634112148975479734316) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12101532535098593296452) (lf 6494001586253917896712) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 131407411765419) (lf 7969930279830390702118) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 8412490000317058220056) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 1053942375477149750) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7584096337) (lf 6272586616372495335436) (lf 7584096337) (lf 7584096337)) (node (lf 1908953) (lf 8560226103384309628990) (lf 1908953) (lf 1908953))) (node (node (lf 117108257235091) (lf 6863008536317934354460) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482900) (lf 8634112170965712289876) (lf 1482900) (lf 1482900)) (node (lf 14564384981) (lf 720660605190799386) (lf 14564384981) (lf 14564384981)) (lf 3375405)) (node (node (lf 15944730714125) (lf 112161460944936) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 936839990213214246) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 8560199065293870940192) (lf 15772442819) (lf 15772442819)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 1026932874555457612) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 8486421107193269551156) (lf 3288670245) (lf 3288670245)) (node (lf 8634004080183119200394) (lf 8560081958509419560968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 7674755355251759988778) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 918817893310365720) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 7305676342096147333132) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 8781623064364780814404) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 8412670146501176623132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 335897) (lf 126458199326806) (lf 335897) (lf 335897)) (node (lf 122060489244826) (lf 7231979445490303877146) (lf 122060489244826) (lf 122060489244826)) (lf 3277119)) (node (node (lf 4228112411) (lf 1035920280117837864) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 972891876573773904) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 972870983906312228) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 319495) (lf 125353654517856) (lf 319495) (lf 319495)) (node (lf 127555161366664) (lf 981883681256456244) (lf 127555161366664) (lf 127555161366664)) (node (lf 936861435992506508) (lf 7969885227341442498568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 7969876242132420296752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 10201333784) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 119860458373196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 7969903243938975268876) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 8781623070961850581072) (lf 3178773) (lf 3178773))) (node (node (lf 5972893705) (lf 125354795368476) (lf 5972893705) (lf 5972893705)) (node (lf 499771) (lf 15435874400) (lf 499771) (lf 499771)) (node (lf 53332690034767) (lf 8191327230915257237530) (lf 53332690034767) (lf 53332690034767)) (lf 3260747)) (node (node (lf 10805805200) (lf 8633886968994110799916) (lf 10805805200) (lf 10805805200)) (node (lf 6912925767) (lf 7674476113383164837896) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 972886377069330468) (lf 131407143526567) (lf 131407143526567)) (lf 3383707))) (node (node (node (lf 1155211) (lf 6641530511643681980440) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 837769592691966006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 5903624713299868942348) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7453367415764194721854) (lf 1859763) (lf 1859763))) (node (node (lf 1269907) (lf 8412471988117571960860) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 8043744303011894837332) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 8560009907512451268628) (lf 14564384967) (lf 14564384967)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 94569274638376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819316910) (lf 855760903269236748) (lf 12819316910) (lf 12819316910)) (node (lf 12986944728738600517712) (lf 7231979448788838760480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391835)) (node (node (lf 88253503491431971867082756) (lf 8486457131592242069548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352519) (lf 7305631303900850290696) (lf 5973352519) (lf 5973352519)) (node (lf 7584161893) (lf 8560081975002093977638) (lf 7584161893) (lf 7584161893)) (lf 1035920282600914984)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 128654404042796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 7969741112153366380552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 7453277332776530870314) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046286980775231620) (lf 6862999526919656341528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 125356540198966) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027440272) (lf 720652908609404940) (lf 14027440272) (lf 14027440272)) (node (lf 1007675) (lf 8560289153779092930622) (lf 1007675) (lf 1007675))) (node (node (lf 99516339658901) (lf 8633913981795782049820) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986405415) (lf 128657088397396) (lf 7986405415) (lf 7986405415)) (node (lf 119311374647448) (lf 7674566195271317061658) (lf 119311374647448) (lf 119311374647448)) (lf 3522861)) (node (node (lf 85837127663781805736230924) (lf 8634031081983163662376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161600707) (lf 891809491497566256) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 8560226086891635212320) (lf 57731139018789) (lf 57731139018789)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 13691347020) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 7896161325630509187124) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 8781559999676346351658) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695919) (lf 8043735262827291246616) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 7305703363693911605260) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 8191291226307494019142) (lf 3293449) (lf 3293449))) (node (node (lf 14429905043) (lf 8043744272225569259548) (lf 14429905043) (lf 14429905043)) (node (lf 34638576050203) (lf 1053962166686449754) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 7453367395972985421850) (lf 6510321755) (lf 6510321755)) (lf 3522881)) (node (node (lf 18143888220177) (lf 1026913081534218280) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377247941) (lf 1071971068376105040) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 909823886718533668) (lf 61029808136231) (lf 61029808136231)) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 1035953267949748324) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90067113590792198824411146) (lf 1035926877187604532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 7674755336560062316552) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577312605488510795824) (lf 8560181059691454447664) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 8634112137980363456536) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409704) (lf 112157703012428) (lf 97318457409704) (lf 97318457409704)) (node (lf 117112082825364) (lf 8191291194421656813580) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293461) (lf 8781650096957661364312) (lf 3293461) (lf 3293461))) (node (node (lf 10805780617) (lf 128653330300956) (lf 10805780617) (lf 10805780617)) (node (lf 499765) (lf 126459138850916) (lf 499765) (lf 499765)) (node (lf 12913148743045081579550) (lf 909815090625413152) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 2885984291) (lf 819749697698054188) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 7453151213295266594824) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 1044946171204288548) (lf 131407143297191) (lf 131407143297191)) (lf 954846693215076376))) (node (node (node (lf 1155085) (lf 702645112269930520) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 7896161326730020814902) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 6493920523659648335884) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7674737351848366751806) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 981901273442500692) (lf 12550824099) (lf 12550824099)) (node (lf 16577716439) (lf 7453250299084138692628) (lf 16577716439) (lf 16577716439)) (lf 3309861)) (node (node (lf 102814874558611) (lf 8412526037910170271784) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 87969184907296) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 7969849211738563002400) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973270537) (lf 8191075019440519381000) (lf 5973270537) (lf 5973270537)) (node (lf 15638257893) (lf 8560145025396877279270) (lf 15638257893) (lf 15638257893)) (lf 810742500255236140)))) (node (node (node (node (lf 1335435) (lf 954865384912748602) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 819754094670823476) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 6494019600652427411464) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 7674701312056231444522) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 8412526029114077249560) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 12214730806) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 855760899175383052) (lf 6107603027) (lf 6107603027)) (node (lf 892989) (lf 8191246189211708604484) (lf 892989) (lf 892989))) (node (node (lf 117110136316053) (lf 8043699236229295472668) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577454263) (lf 119861129461846) (lf 16577454263) (lf 16577454263)) (node (lf 51133398212635) (lf 909811792090529818) (lf 51133398212635) (lf 51133398212635)) (lf 3522869)) (node (node (lf 720662262378037388) (lf 963862685677174824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 1044931878828441648) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 909818389160312868) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 1035944471856726100) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 8486457135990288580660) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162573) (lf 7305793433487435923464) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411994799) (lf 7231979457584931782704) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 116558433779736) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 8412670172889455689804) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 7453340366678639755276) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260685) (lf 8781695123058330501190) (lf 3260685) (lf 3260685))) (node (node (lf 14362787992) (lf 119857237147676) (lf 14362787992) (lf 14362787992)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 7969885237237047148570) (lf 6510321749) (lf 6510321749)) (lf 3260743)) (node (node (lf 6509830173) (lf 11275206696) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839618) (lf 5460866824533992112136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 1044931877552914468) (lf 128108608643271) (lf 128108608643271)) (lf 3219847))) (node (node (node (lf 83572548509828) (lf 126453166243942) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884532267569981440010) (lf 8634103146174271488052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 8781559980984648679432) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 8781560002974881234992) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 128653061865496) (lf 11879587985) (lf 11879587985)) (node (lf 97318323159184) (lf 1026932872743518284) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 7010456383720266088468) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 119307817394325) (lf 7822194198753371848744) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094009373) (lf 1053968764158951526) (lf 4094009373) (lf 4094009373)) (node (lf 14967062734) (lf 7969741125347505913888) (lf 14967062734) (lf 14967062734)) (lf 3473749)) (node (node (lf 15235080355) (lf 918828888426643500) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250626) (lf 7010456377123196321800) (lf 126457663250626) (lf 126457663250626)) (node (lf 8781695141208057757862) (lf 1044953867785797668) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 756690508633669660))) (node (node (node (lf 81000834017446539126980612) (lf 8412471985918548705304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 963870382258569270) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7453151215494289850380) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 8781541996272953114686) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 774704905331245084) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 119860995244116) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348821) (lf 7969849205141493235732) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 837755303000948874) (lf 100066832859176) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 401441) (lf 999887086058979360) (lf 401441) (lf 401441)) (node (lf 6913024067) (lf 7674728328156437577760) (lf 6913024067) (lf 6913024067)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 1026915279752134700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383241) (lf 792708304429416456) (lf 5436383241) (lf 5436383241)) (node (lf 128108541542568) (lf 7674737338654227218470) (lf 128108541542568) (lf 128108541542568)) (lf 94567329038380))))))
set_option maxRecDepth 524288 in
private def p27378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f3e2c780288e2b1eac38a4d43a012350c7e7900b03b201ac15183372047097c38487b92049400e1bc8bf09a8701ac1519009200607646a1814302a2409c3dc870904be0cdc5f18ce11fbe3da481150278546409637e9023809e0c547fc8f5e9fbf031c7c84d4383b201ac1518139027e009407380eb1fbe2f8c67080c7044a00bc6a1870704b209ec68f4d458b0618626a1c1b31a8a13d42758d3b07ee350a383c1d9009e01ac38487070f721efc35486fd0d8a004c7bf80ab079616bc22c83df1a753f7e0698fdf1ffd400e15190091826348c02680c7066e40840a1815119ea08e401780570d5e1ef43829002a043034c0e8501381a60722804d0091a5a404c6f5501582ae04e2809ce17055a07647fb81571e3204e40c480e71ffd402680a900920264032804d0132011406e060827f031a406a80fc0e701d63ffc80ed01d031a062c63f501d993a063c675501b80d60cdc12f870d0eea1b047ff800300f5402680581d900d6013c151833704be1c243dc86fd062a40227e8c7090f721bf402782a31fa1406612c870d0eea1b047ef807aa02f09fc13d8ca29fff01ac0d783371ffe05ba80ad0131f9f0de46ae4e098ad6382236dc06b0dde1bb43ce87bf0e161b6c7e7501382ae04e400b90109f5b3eb412d501182ae3fb2807c37f1ae51cae38387bf0e560d9a806c3791ac5402e1bc8d14a013088c7af50078a6e3be27c1c04f200e0f9435785af0f7a3e0a803c05700663f0c7375005804a0f7a801c06b04be40060eb8d9e9fff1b7c12f4ffd8abe15847d9c4af0a651b7e7d986de8e030dd46f546e18dc21c027fcc2231ff13fee1ba8e168e5b0ab40d783371ebe0d9c37e87b90e593fe61148c289fef0dd41bb8d668ea71cc43a94fe380823f8a7fac7bd0db13fce012801707893db67b6825e9fe3010c77f4fef88fa17927f6c0d900bd1b2636480aa9fd7038c23880b89fd3038c7f3c47301713f9612280609fc7054c02e4fe18172005402f46d58f3a1b527efc18903913f761c48fc69eef3ddc0554fdb854e3d7a7ecc0e31fad1d363df874c9faf01cc15980b89fab03547e9443380ea10ca7e9c2b501713f4618a8f5e9f9f097c007816e9f9b02c416e4fcb805a01fa7e4cf950e111b3636680aa9f8f180c20d46c38d8602aa7b0cf6103f51ec63e287b10cc93f16026821f0062015a7e1c38d07b93dde7bb81fc8e5f1e743974fc184f20b527dfc7750e193ef605b84969f7713ac09d47438e621d0a370c7750dc13ee636280aa9f6f3e5435e4257866e095a292c537094615342924fb5856e0dba7d9c79d0e153ec602080db00c13ebe12c8fad80f63eae38687750d813ea615a820e9f4f18c42f2476f8f8a1dba365c6cb01551d6e3e2875a9efb00fc0688f7c9eb7034c7ad4fa582ae018a7d1c47501713e8618281ee9f0f03447c34f9f84b23db60558f6d0e0d3e763de87049f3707642db81fe9f3302ac7bb8f5e9f2f1ee437e4f958f721aca7c8c04f044a3e42392c7cf0e493e4e07081d08e371c1c38d82ce9f2300bc02b46bb8f7e1aea38cc719059d3bde33286a31dee1eba7c7c59b1ecb19947b287809f1b01ac02781d91efe096437d8f8b8f7e1c1a7bbcf770df93e260278f7e9f0f01bc01f80908d8f1b1c055473d8f721cf27c2c55f09f53e0e37c8f7e9f031c043ba87409eff07640fd4f7d8286017a796c0411e593dee35d871b8f7e1c6a7bcc07508de02e27bbc7b90d8d3d6e037819d1eb53d7602b80ab1eba1aba7bac79d0dbd3da67b486f89ee71ef437c4f718f7e1b6a7b7c0ab0db63db63df86c4830701c40c14f6b81d604e27b4c7bd0d5d3d9e3df86d09ecb1f3c3d74f63807e055c02f46ab8d561c023c9c7c50f253d8638080ab0d561b2a7afc1d903f11c6605587191ebb1ef43614f5b808a02423d4c6550d5b1ab43d44f0580863c127acc4850899061e03881869eaf07740ef8672832705ac0c94f55822e3d4a270c67b079e13827a9c2e906153d461b780b70ac13d3e253850f1e9d3d3608b8f4c9e9f049426a4f4d85d60c2a7a5c1c7023206827a4c4a70a223d1e08c84d49e8b140c1e78ebc8ebb1eec3ae47598eb21db63e7876c8ecb13843ac87cf0ec93d0e1a3834905ee09c238ec7bb0e393d0615e826e9e7f0aec1384f3d876e113224cc4270899124624880b109313cee33b8501093a130a79cc017004a0f02786c3951e193cde03a8477072a10ca79ac15101d604a2799c2cf0df21ef438c4f3188fa13d42ad4f2f8162072a796c0d902ba017a2e4c5bf0b9219ca795c2eb06113ca605a80289e4f1894792c6750b423c8e35187850f761f1a790c47707b93c7e341855c9e3b120405c4f1b8d021a4278cc0d902ae072a78bc0d902c6017a78ac473092d3c4e2ff86810ce53c4606f82da9e1f0ae43244f0d80ea11dc2164f0b88e23c261c683de9e0f11c424b4f0581ba0182781c4730abd3c0623883de9dff037402f4efd88e20f7277dc53b0d2a105431085231df31a8c3b68ef78f9e1f023c1c7c50f053bd634a853b0c5e0a24779c6a30e2a1eac3e44ef18d2a14ec20a85269ddf175c7714eed81ee0602775c34f06b62462774c4ab095a00a2773c62905961962772c69705ce0d8c1a7833a9dc7076c15d82169dc314dc34a854d0946148a76fc50309123b6276ec6270a82110276dc2cb0c520a2276cc3cf081d) (q (ReplayFast.packedGroup 6 0xd945eb872b1809400e162836e9fff06c47fdc4690d953fde162836a9fbb00fc02f476b8ed61eba7edc0d100c13f46188833306d53f2e22580949f930e341e24faf83ae00c412c8fc900ad1b6636c8fae9f8f00dc0eb8fab80f63eac12c4faf86fe35727cdc2791f2306847c346d9853e1b64655827f01823e6c7c8821900ba33d40c7803500f61ae47ce900104b13e6e6558f9b1b3d3eb60a380569f37030413f829f006e075c12c87091f7e3e5437a86c103de01ec0c4832b00ae3c646094f918472304a7c6c393072219ca7bbc1b108be1b1a36cc6d9182608e436c8c131eee367a7bfc2c506e13dde063829f006209ec0eb872b04b233d438487cf1f2a050c02b46d98db208bc6cf46d98db233d46cf872b853e09ec01d870183ae0c1412c81ef0d671bd438440ab81560c4438086b31c8634b470b82a9066e06bc0ec872b04bd017606c815d008201727b0c18f0f993d7e3e1877d0add1ace3598ffb1c393d063ab87c29dbb36ac06082a1006e075414281f90df61aec03d87c983123c62359c70105421acc055831103b21f2464a827f1dba09623e4c1d905421f2476ec7091f2e088c0fc47cb9f2e3cfa3e4c25f04b20cdc13f8cbe8d671c043e586b31c86408c69646b38d661f2276dcfdf19ee1f3e0ce90128d671c0415087cb01560c440ec87cf1db630d41128f3f0df63e2c35982589db73b6c11290029db7076415083111e7e1bec7c5825f066e402a3e7c1d905420c4476d8c35044a3cfc37d86ab1f161adc12c82791eb61f3c67e4edb86223fe40ec82a11e7e1bec3558f8b0d6e097c12c833704f22f8c7ad8ce10f9f051c7ef47cb86ca1f2c7fb8e428f970d9438080ab06221f2c6b183791c391f2e3e5900b1a611f2e11187ca8f9b03a43df47cb83b20a8479f86fb1f16097c19b900e8f930dd470e47018e0237ca3e3c04f1ec11f160278f768f83010402f47bf85523ffa396c04f0e59095e03582568f7b01b47e347bb80da3f723dcc46d0aad1eae0288f9a8f43037c0e7406780ce3f2a3cfc2a71f19015e02680568c131a4c30446078d26181a302c6930c09148e34a85228b3b19d42ce459f8cea167a0b7c06902dd07e602781f880ff019c03f425d80d6097212cc06b04b105c6034817082eb01a40ba407b80ce01ea20bc06d082d0f4e02883d282e701a40b941ff809e07fa0fdc04f03f507f602781fc883301b420c407d80ce01f23cec48d1db90c1e33c8306898f19dc26344cb8cee132a264c6770991131633b84c484bf01ac12f441b80da106a19dc6970675149e34a8526867b1a5c19e44c38cee130a12dc06b04b51e661ac8eda8b4319d42d045998cea16622cdc6750b351da63dd87688f0b1eec3c2477f8f8a1f02388c7c50e211b9e3e286e680271ee400946f58f721bd2369c7b90da51b0e3de86c28d4b1ef4352474b8f7a1e6239cc7bd0e951cde39c87368e531ce4394471f8e721c7a38bc7390e2d1ba639c86e88efb1dfc3be47718efe1dc23b5c77f0ed51d863bf87608eaf1dfc3ab47498efe1d221c5c7ab07151e5e3d587968eab1eac3aa47478f561d1a3c3c7ab0f0d1aa63e786a88f231f3c3c8478d8f9e1e32398c7310f411dde39887768eeb1dd43cf46f78eea1bda3b9c79d0ee51c8e3ce87228ddf1e7437746a78f7e1a9a379c7bf0de51a8e3e686a28f871f2c35147c18f861a8a3dbc7c10d451ed63e486a28f671f1c35146658f6e19923d7c7b50cc91cee3d986648d531ebc332438b8e760e2a009c6a900251a9e35380128d4b1a940094f3f809e3f6a790c1a92049149634a85249ddb01cc79f4d4380e63d02386c0dd1e0d1c1e0708f14885b01d4216409780de025a04ac06f012910be03a842e886301d4218427780e609da137c07304dd09c6039827084e701cc139427580e609d2049c06f0125024603780908e0b01c4776418180e206020bfc07102fd061603881848dfb0e5479046f980863c5a36cc19d02ba404a368c03f01a2017a07dc2c51f4502ae07d8df31c86403c70e81d91a6201a472182a1205633f40558cbf018209fc01a818f1f5d02ae698902b19fa38740ec80691c860a841b28c35018e02ac0a186d0897f06240a4c107094212fc77b40aba05633f46988365186a390c0638e1d03b201a4150813f2026062405581b11d0a13ac74181490da33e4435787bd0e0a0964359c27b1b8102ae0178225018e03a40ec80690542013c35981491d0613bc2758e7501563a12359c02f044a031c07481d900d20a840278ba317423e4435786b10f7a1efc35286d90df21c14368801302de05c47bf8f5f04b2041c2bf84a506720cd433e82810a723bda1b2c0d31ec503ee8048d43205203ec8058365201a01a4151833703b2097c35982251fa11b1666784ef198d1ace1518bf120362f321b2c069054637946098d5d19560cdc063818d005a09fc7d640fb81f63fea055c46901563d8436287bf0d4e0f2c00940fba0560a8c035902719c2348c5f18c95005e013c0ec80c7044a09fc12c87090e1a1ee43ba86b30dfa1b047ef8f5f00f6050c07d836502720094383502780d640ac15181af066e40b40ec825f0e121ee4813502f97ae063c5e6502d80d632ac67a827f01d2063c12d86df02dd40ae0a88f6a9a8740246a190299a5a37ac811ce1700d20cdc15681d92045409603480e9031605ba6a1cd431ff5) (ReplayFast.packedGroup 6 0x36dc0c78fc684fb117422f8e5109ea39720fbc03b01830c1408240678db2013c15080671a4e01a411180c1028607dc61180c70296053c0a38d631c6233dc81580eb062204ec7dd84ef1c66389c0d8827c8e4f3e341e241f78286088c69380690542013c0fb8d63019606a40a2814d19ee38c4075813b02723eec27783111c66389c13ec46904fa1b2a0fbd0231962088c76e80d902860c4480a801700bd030603380c106fe358a0a4c44b0291030603381f70182031c6588365184509f6355827c83ef1b6403382231a4e1cac61181f7196200b402b86b11ece1c9c0a88cf701d2063c08283051b553b6e24084be8e4f088c611802d00ae1abc7b982a104fa308c01680570d623d9c18881392056039c67b818f206907de03386d90542349c111872b184602ac03780d30e4e029c0d88e331e3a38dc76d815119ee00bc7ef86af0d623dcc3a581f703fa16bc2db8e2708fa13d41f2802507320e5c0a09011863e0c6433941f79a4e03a403482a10c76013c2d781f70b6e1a9c71383831f5711f481e473b854216cc326863487170e2c39d4edb8542088c611806f01a61c9c0d88e331e3a38dc76d87cf20261abc3588cf703123dcc7b380e9005e041419181fd0b5e16dc7bb8e269e3b0b1478e4f7788fa40e2799c069009e00ac022804700ae33dc6d58e250d6203a40ea83051ece1bcc3538109074e07ca393c0d300de0a84034804f0e4e054467b80e91fbe1abc7fa86c308b202e41628e3708da11ac7198e2709ea3ccc2ad472781a601bc1508069009e0d8476d87cf20261abc3588cf703123fd43618f6701d200bc0b8816f08b20414083849f0a720d4405c8301058a0cec71b872708da3dda395c0671a4e0d9465890110056010467b8dab01d2063c142830500f6041436986bc84fb07e40ea8daa80cf1b6415081d90e5609fc12c87091f2e019c11183271e7d019e36c81d905421cac13f82590e123e5c7ca80c100ee019c1118f3f06fe0c4468a902b19c209f401a8be30f923eaa395c37f00ce325468a872b0db140ee3278636a01b11cc2b0472ba01a1caa81cc4f507c51cae1118ce10e56347a818c1551f753f1e1418fc69f5709fc7d546d99a461b646f2502d89ea0f7280cc0d7054e0764027802b0066392c225809504f209643cf8f8b0b5e3ee478583cd1ca13e4601780c5035201a415380570d5e3e440578280a02f11c42494fff81a6125a7c8c0c9054e013c02b86af0d8a1b0a7bbc7710a453cce81681ce99a30e3427383dc970f009c1e14b71854216cc3268f3303f51b1622c84610d8302e41628e5e8ccb1ca433244bf858a1922033c37f0db2088c033414984f20252033c6d903b20a7c7c880c7097e019c64e827f005a09643848f95206e015a033c4bf1f221b6414f80ab029202bc070806702860a04357815104f9019e06381d9053e1b145b89017170e09fc12c871b1f7e1b042458066970f013c035814f199e40ac07583111f763cfc6688f971eed2dc60ec829f207209fc5b88f9d04b12dc635c80c704fe00b4033807b0e36063c2458d088d8b031c0ec829f16e21b143578f7303f22dce188902a8d8b015c0168ccd01d610241f986c502752dc614f827d06271abc140c1d9171109f60638fdf00ae00b463f4149897e3e4436c814902a2031c0ec804f053e01ac80c827d029e333c81580eb062204ec7dd8f3f09de33443558fff198d09f60ec90192062328a0a4c4bf1f22031c36c81d9009e0a7c035903b02862e1c13e828104fe2dc45b98c7f01d200bc7ef81590d5e1ac47ca8ccf1ee63e743528f6703f23e2412f857f062e0c4c0a485af070611641e883df198d05263638169029140f627a83e4970f050c0ec829f0f3e09642d787091f2a2e1a81dc4bf1a154066063829f00d609fc0169018a073051c63f4d0b834a072225fcf91018e1b6414f84bf206e342a816c519205940de035814719d6050c027814f1b1603ac09c813b1f760c442778d8d1e7e36040d886ab1ff540b60c481709a1712fc7c890311aad2e267b98f9d110707e47e8825e8dbf05bc36f825e897f3e4436c80ab097e050c81044bf897e220a5c3c1591fbe40dc685840907ee34247858d04897f40c40ec804f053e01ac0ac81511ba640b4678827904fa0a040748fdf005e1abc35886a51ee63d9c0fc8f890cfa0c4c2bf84bf008e100c6e344bf97122e1c06984bf012140de0638fdf00ae00cc680503586460412441d03100a6076414f824711061f3c6788fdf0d5e3dcc0fc831120673dfc30b5031818e0a7c13d8faea05b031c0ec829f1f5e096467887091f2a3f7a80bc1d9053e333413f90168f971f2c384502381a6406e0a18fdca02f09643848f97064e07e27c8c6d9203603047c88c9d0182076414f9017194609643848f9703f20c44395902b18fd406e36c81d9053e3e448118c9d17e209fc12c87091f7e3e5c36081f90622406c814c1531ed5406e64e901d203633aa811c1d9053e408c5e6827f04b21c247df8f970d8207e4188902b179a40bc80d8bd68e6f1cdc35150239e5a408a813c2c5204b11fc05c5023834a3c6280dc03500f53e467c88045201a2fc4068900f82a6017a806c0d320170674804c15103913e4636c80ab20123e445f8471b853e1c6c12c4f919f22076414f827904b21c247cb81f906220c8c7bf861706da0d2c1758a6aa013))) (q (q (ReplayFast.packedGroup 6 0x3a47d28365843209146e08e8703ee16cc1b286ce9bf703a4369c6d303ee37026cfc2a703b20cdc12f87091f2e367c7d24deb84323cfa129c0c104a637ac61a837717e137ae6f58d229be7367c7f14deb807e37ac6b9818b201e33f26f5c1891f0e09e401f80611bcb076415382590e123e5c6cfc21913070c5479f425384a6062406082a703b201ac0278f19186a2f3419b81af00de097c7c58c291f71094e0c480c100720ae40e78253186a2f3419b827d180a0b441a48617043a260a129c2531a474074655c041201d094e0c48252874f06bc0d48d7284fb06247c3809117e201140c58bd684a73e1c01f82d100c1030601c8d231bca094c60980c11956367c15b83a704fa0aac7068deb0162038c702840b07fe0fcc7058dfb1bfa0e342e283de9bd702f40168deb0d621aec033807a84fb00e46f28253018209f46554deb9972015a13ecd2318260e9c05e827c9b3f094c60980c1195602f46f28df3055209f469180c1195600e41d3c189031a1e846ae425d8a3205d2060c2531826030411a8d9e818300e406a806f04a6304c6918de501823574062825d074e37cc15b8deb0062367a6f5c0c50352013403480570d6a3e5437781c50172116436382ab1c1a03ec78e8e091c090e9e00786af00ae000c00287be801f0cdc1548ff51f3a392c007825e84bb031406a8189031633d46cf804503ae00c4048805704f21abc7d78f9d05520aac12e8df31c1a0ccc80140c1807203541298c131bca348c70b8deb1be60adc6cf8031018202740e7819d015633d2060c0570d623d9c1d3819d19ea03a40604deb9bd6067467a80e920021efa725c337035e05ba70bc03901aa34b60c481ce874f072401881d7009a015c1d3815119e90e9e35886f31ece1abc03480e9060a1a940f781f3021209e41d38d2c9c0f0c441b84deb81aa073a696c091008e37ea376c36f0d8b0dc435ec2f10695094e01c80db04a61b1469186ed1aba0ddc6f982b71971041635e86d30652041265cc21905b91bb6655821901b6379402e8cf50dda37cc15b82dc8ddb40047b046c584a6086401c80db007e0182129cd231bca1b146ae86ed195600e41298d9f017e063465c8fc684a7357465580bf1a46063406d8d9f1f8e094c3e08cf48ddb00e46918de50d8a35741bb8df3007a1bb404e81531a59359e7c5806704b134b66cf8cf500763e6c3804cf9856e3fa2376cd9f19f21bb465cccb904a7075c074803b060a07dc36786d71fea1bdc790825303dd1bb667c82b71972075c01f81a901b603a401d830503ee1c0436b8f6704f21bdc376809503e6071416a82451c16165c6fd844b02b638142b68e0699f3062c65cc15319e930a622c80b88d67075c12c86b303e11f3e32486470e57162430c46d981b6017a362c03902ae051a360c0351db909f67e38d9e828f036c0e840ab8e02019e13c82da807b036c7ee403980ce37ac6968e17009e0a9c034803d028600e46148ff90296053c0a38d671cb633e43e7902b01d632e41888fbb027602f479f8e5d09de1aac0d88ffb1ca100e66f5872b028637ac05580bb0072359c0a287c119f100e60a18e17054e3df401c40ab9bd6385c1538f7d197202ac8118d66815737ac15386d902863fb201ec0671a5a01a470b8deb054e013c055803d18523fe43608d670352031413e8cb9005a063402b86af0d621ad436186bb0dde0a0422c807d038a02bc21a84870926396213ec0c5035201a4153804f00de1b1406b8e591f22102467c8e5b01d6055409c813b062209f47cc46c580de03140d48069054e013c3628e51207a1b0c357805720320fcc72c46c580de03140d48069054e013c3628e59203203ec02b8e5f0d5e392c36146c5818a06a403482a7009e3e443628cf90d9603ac3558f3f062210240a084ef1cb536de07581408d83385c15386c10176027c06480bd1cb232e403780fb1cbe36dc72885b71f121c0c398863a9b6f11c47ff46c183b20a9c3608cb9005a015c3578f9d04b20a0c6db46c183b20a9c027806f01a6404c2d786c11cba3c747bb8e5f0b6e3942360c0d300de01a40d8903908b211b436050399f721b0c7c586af04b2015c13c802f1eb633e2809c2a70f3e3e2413c86ab1eb61adc67c802f00ad392e15380a708da406472e80571eee1abc2d783659ee63e2201ec0671bd61cac03383651ace37ac70b81d91a5a01a4153804f015600f405d80bf019a32e472c803f00be054c67c80e90316404c7288db700761c040fb82790d9e0254352844b070a392a809cd2d1ace33e40c580e91c2e01a42388db71fef0764153804f007607dc3678f730d4a3e241c186eb8b5e0f7a01ecdeb1a5a359c0d481d900d20a9c81c815302b633e472d80e903161b7c199803d202632e201ec1d9054e013c03780d11fee394401e86c30f8e1bac2d781c51eee15a472e403d83b20a9c02784590d8a02e472c82c51cbe11b472e8f7709ea16bc77e8f8907060e3437d86a7007a392a7fbc1d9054e013c81e86cb0f8e1aac2db8f3f1cbe0c447fb503d88b211ac36050399bd634b46b382a70da232e4811c18d20273f1c6db4fdf827600941ee436580ce37ac1b2872b843a36da1b2c0671c2e37ac15381570e560d9401cccb9018639647f88e4b00723cb467c8db71dbb0a0c380472b80ce385c6f58d2d02ae036415383651972017c36cc04119f2) (ReplayFast.packedGroup 6 0x54c1688cf704fa041e07481f6801f403c67b4003818200e40018107001d05a607182dc820f08a40838169056e0a9c14041698d5e3f1468f41078452041c0d482b7054e07640b48313193a00b402b8b890d5d0c4e19a8169820e06c403781691baa33e46e880d500de0adc1f980b91baa11f46e54169856e0a9c1898fc4820f08a408382a7056e0c4c0b44339871a13bc77e4335856e0a9c06f82810d5e015c016802f080e31fa0b4cfc500ae00b4651410784520354705400f8006003c06081071a6208a464a802d00ae1abc7b98982820f34c47028d31054e076411483151e7e1bec3558f8b0d6e096402b8279005e3d6c670400f80060304153806b009e00e400780d501be038c1d38107197e35cc740802d04520f44204805719fa3a0c35780eb02aa3eec361845f1d09041e1d382a703b20cdc12f82290799003e00180c10452003a01acca31ec233c2007c00301820a9c0ec8039006a06bc0078cbf005a015c3578f9d04b20a0c6e0400f835e2e8c5d083a7014e0a9c0ec806b009e0b1c03b800f1eb633f4074802f00ae1abc3588f731f3a1d2c3528f671e7e3e2412f82590afe19f419c833502d2041c25086a90e1e07dc14786290c6e0e2e1d28e88806b030400182a703b201ac027838b079a097c34b833706722e8465f802d00ae1abc35886b51ee61b0c35d8f670dde3cfc7c48459062219f401a8cfd205635cc0c6807d038a10d424384951d0100d67fa8034879b0a9c035804f0e123e2c7ca8f971f72015c7c48459006600b41e685af198a3c2466343a585720b6a1c5c0390182000c1c582a7001e0e946b983d119fa01ac0278dc11f8a1abc7b986c31e7e0c4422c80eb027205547418409092e3a021e8c0e9005e062c02b86af0d623dcc7b390351e7d0e9603782a703b201ac0278f5b19fa03a401780570d5e3dcc36186a51f1211641c183d1017239d415c8f831d1213d42368e8487170a9c0ec806b009e0cdc12f87091f163e547cb8fb91f8a015c7c4845900660f342d78dc71e12372a01ac0e9031e1a940b8807d020e15fc1e884a5074a0e2a007c2791f5e3702001c0c10072000c0078105056e0a9c0ec80351c0e3cfa082c21d1a3d00d615b86fb1f16010412f400f856e0a9c0ec806b009e00d405880db01be038c5f88c570352003c10c822b18ba04147dc8f8b04b209e416b410588c2117462f8c4b0b8a3c3a007c1a9001e117422f8c4b18b613d42b0404186660dba01ac2b7197200d40208bf1054e0adc0828bcd031a1002082c1a91105010601a82a700820414200440782a20742200cbcd1f8e3012082c2b700de02e46028459043a003c0d88c5b1e3a11f462f8c4b00cf16dc033879e80830adc1538189039205440ac8bd7205e31640748c05043a00ec18282810e021b3c13c8109012213040238c40806b0adc15386df00ee0dac0208fc7080208647f182a71f8e086467880e9006a04147e0807a8803355c0d482b70a9e359c0a9815b033e374c3ef82451bae101c20083f51ba2371c6e58f1b1e15010603b82b7054e07640c4818d203a01040758fe302a608640948d5705fa00dc14182810de207ba669c01500c1333e2c185a48dbf0dac6c786df06d6363c64e81a9056e01ac691854f016a359c0a9815b033e31fc66787df01d209146518cd31fee0fd46634d67803a0adc15381d902720c4479f8d670df5363e15b82a703b201ac027806f017211646c782190db606a43658fbf1f8209626c7c2b700de02e422c82a71c1606a40d88d8d1e3a33e423e8d911b1236042db879f1f1209e438187310c6a192c16c82451b1d382e15b888380de153a36fc21d19451b6e10e8d568a9f02e422c800e86d7055c0e8417386d64054078834a801f0a9c0ec806b009e1b1c3658f971f7e220a001c0c1054e0764035804f007205cc06d80d501be038c5f18c3517e22f341d38c57066e063436d86df04be003c0e280031f161ae47dc848700f905ce06081731a622f8c2a78e0586ee34522a7c2a70a9e06244518c951f8e347a451c03f033a338418a8fa50432347c79f83050deb1bfc39183308a9f0a9c0ec86d3192a347c141854e8da70a9c0ec8f871a3e09e42a7c21d04b20c543e54173818205cc2a786d3054e3f1c6e082a71f8e0ddc6ab46d380ee0a9c0ec8189031a40745f88d7300820cdc12f87090dea407c0a98fe3025208646ab82fd006e0a0c0f7454f854e0764129854f186a0cdc0d78f6104be2f5c385902b0e5e0c441b3454f854e3f1c6e082a703b20cdc3df8f6104be039c3848f97202a0c446788f3f04320172129c07703123c64804902e82e7030415381d900d6013c01c825311460e9c3698c35179a2fc419b806f0db6097c0e2870b1f163dd47dc817308b214642a78c5b1e6202e462582b908d6317a369c6d3197e0ddc64e46d3818200fc8078e05054e076467e80e90da63e6c12c46d38da61c221b2c2a706c9381615381d9066e1efc12f80e90e123e5c6f98deb86ee33aa451c253018207644518c35179a1efc074900b17ad228e12980c1054e07644518cbf066e1efc12f80e701d21c2480a8c7f1fc63e5c1888dea9147094c06082a700d6013c037803f1c0a3c640ce8d9f19fa37ec0ab80b908b20c3c6e086c7060a06c44518e850902185a704c21905a9381601c803f04a6030415382b9039e06746cf8e8919fa)) (q (ReplayFast.packedGroup 6 0x75478c8189020e1b3c7b981f9062205ca01ace1d062a33dc78c81891b56075408381f91ee61b3a007c003013a02ec0608039001e031406480bd006a34546a08c95045201bc03382b71fd634ec1f68d3708961242033cd3103b20c5479f86fb1f16096413c82db016e3ffa01ac003001e02f406480c5013a02ec0608039006a3274666840700cd04163b9855480cf019c65f82b7098231fc0748067197e0adc14086cf039e06240fb8ca280cf08a41c540358006003c06480c50176030401c806f006a08a408282b72016362407d8feb1b22019c6c04105806a000c00780c50182076404e8105038a35ca082c1d91eb609e42438258806b000c00780c1007200d411482b700de032406281d90132027405d804f020a33ac6c480e9005e03ec7f58d911b0216dc7c4879f0df609e435383851afa011c7e54105856e01bc06481d9013a02ec14086cf0de2041401781091fd605240e48491011e0b6a0e4c1c91b9605641fb8dd282930adc04e828101d21b3c0a4818903ed052605d81ce821303a46e88107060a1c040c4810903e609e41d68091008e3a8a082c2b700de34247f58d0501f634341f685b71a021e7c023814881573e341e040358006003c06480c50182076404c809d009e00d46b98ceb1b120cdc074802f04be1c247cb80130706355c10f8f89079616bc7808d80806b003c06082290006003c0648099013a02ec0608035015603a41c5802f03b2013c1d180471b8239bc1828597031204140fb45979cde07240ac84031d050e8e01781d9009e3704182870104f2024404a8189089607dc73781058d9e1b5c35286f7074607ca055c1d9038a33f201ac1d9038a3a02007c003013a030401c800f17c600d469882b70156325406180bf1a82345426085971e5a3382055c0351a620adc05d8d1f015608740828d15019a350416e82db048a09e46a3879f0b5e16cc6a4819d88ea1922082c19d02ba0722055c0351a62027405d8ce11a3e00ec15b821d015500d60828035192a02fc68a805d1a3e0a0c6f24105813a338401a8c95020a165e3608d1e806b381445186d2801f00e401a800e8a9f129c26944c1843205a2200cc9d0d82355a1e6c3cd017e033466643cd993a030c6c44035856e1bb2007c0030182003c01a83cd080213045e680bf17e113060ec809d01760cdc12f87091f2e37ca01ac00f00720304001809d006a130461a8335066e03ac0a8902b02761a2c19082e905e20ca444b44c1813a057402e8219048a130465f8dc11d0e030c01b82830d663a042cb8ff11cdd130602e821903b20cdc12f84878e123e5c5b98f3e806b067478c8034879b0304001809d001e094c602821d0669094e05d8045201d00d61e68334801f03040ec80030132027405d800f006a094c24384c119fa35cc07480cd1d02370410e803f03b2013c01d870103ee09e436780951ee61a942258f89070639bc2d78f01070a39d2260c1d90f7e03a46f5448786ca03a43df8401997e02fc6b9436599d602fc63f42538182076401c800301760274007803506ca121c12980e90f7e1002243c38b19fa32fc3608dc0871707640e2436583b200fc6cf8cfd01d237ec384825904f23e941b2838a880308746e04035986a1f345eb400f801e00d4129818b0db5094e10e8cf0806b003c0ec8253079a32fc10e8034879b08641e683d1843a30121e6c03f1f49003e1e681d9038a003a1e6c7c9066b076461a81c5866e0c543e5825e801f33f40c58d728007000c01c80c1001e0cd41e68cf71a4e08a41e88cb1005a015c07584010d621aec03d82790d6a1bbc2438d630352071425080e31c5e10242b58e31206238ca250c2b705b5121e15b8f1087a310041e68cf7056e349c03780d507a206746b184871f8a36aa243c1a900d2013c35a8f950dde071405c84590d8e0abc71b80fb1e3a38bc2b58e3288030f3467b8d2703120f44658818d1ac6037c80443d1879a33dc11482b71a4e01a4027806f01aa3ccc0488dab04f207540188fc50d623e5437981ef05fa3cd405c8d6308b206a436382af1c6e3dfc801831906950f366938229005e015c3588f67079a041c6d543cd845200bc02b86b10de606240c78cb101aa3ccc0488dab04f207547d04335801e000c0608e1d055a08a418a8dab04fb07547e28f6903f1003e00180c1007209f418982b71846036c693800f19620cd416ac29905a90cd606d82451b5638d419a803703aa01a402780e9060a063c08386cf0dae1b5435286f70d7e0e0c0f9807d0b2a165c21a8e2500860f0a020c47f07bd003e61180db1a4e003c0d48f631ac5003e6118dab007e036c1e6800f056e03a40fb86cf1fea01040b743cd807e062478c8d63031633dc0a980eb025204e41d3c2e9061109f600180c104fa0c4e10e8daa84fb000c70e80391846349c060827d062636ac18a81af055a036c034804f03aa07e435586cb08b20ddc6b181571fc10cd66558cf68627000c6588e1d018200e418a8d27016e0ae471b8dab035e0ab4034804f03aa00dc0fc86fb0d561b2c230846d08d638bc7198e2709ea3f7c77e8153070633dc07486a684fb308c70e80db1a4e09f46d5806f062a06bc1568069009e07540fc86ab18521b2a13ecdab057238dc05b8c23007e0c540d782ad01b601a402781d503f21bec3558f670d9611b42358e331c4e13d47ef806102ae) (ReplayFast.packedGroup 6 0x3d043ce4d238c6615f4302414f8296053c2ba4d1f811e0a5a395c07500e61caa3d3c7850f4d34760378073053119f633e857d1ded346e24586529a2715e433a8ef69a1b01d4038853090ab21342a688549a171f342b84d058f5e33fe3b084c299fb10547704cf9823e0c3a67bc66f061133d607c81a499e333940c68c70996b0a0c13d8cb4993f327c13f8db099d733ac0f381ed0fd933ae3f481e9101d32462bd859a991f01bc039807102d601e46758c9104f6323a66fc5e70b4d1f8e28484c5893e13123ebc07500e2337a3e8c7d10fc61f4c08187d68fc703fc07e88068fa31f443f081010fc533ae037807300e2322c68d827f1a39337e25485328b7b16f43394ccd8f6a1ab432947a98f521ed2649c7b50f0e1662620c69706a63102419c7b50d5a195a417c07500e618743138625106635144174c5d98ba324a64dccff031e330a62ecc5d19d2063c64d4c939926344a663c49708a533166998d77031a330a65fc07500e23eca65cc06f00e2068a658c06f00e20692655c32310050e8e1d187b299471afc2614c9d8f061dfc32e859a9927337c0c88c9298bb062c0c68c7898b70aec0ed82109897011c04a4c418c4609543db8725067507860f081e30ce530d617b8c2f8ce6078c1a54c298ede1de42b84c1380d60a7c3654c0588ce0e242db83d297e335bc0c68d2e97c71bb42194bd7855a06cc3634bcd843e07540f74ba382360c3a2aac5670aa92e865ca8ec70ad6362a5cac5670ada36325c9c34102fd2e2606f80b896e711fc1f14913922630bc1148dee922708ec111823918351c063128700914712c427983990ce5225e25783cc910715ec2cf47df887210dc63d42cf81c2034c640416d8bae085a03ec0af03a100de01b82ce8013119c30182ab018610e403e86b91f3a1ce420b8419001200440b9816d04bd01ee7db807a8f9b1df43e147cb80e60af405c47c98b161a2433947c1816202bc32342cf88720a1403f8f7b059d1efe05b80b104220064030479f81de05023a5c4e70e8311f41f146d388ee1b4a16fc3411a850b5e16f80af05ad1cf62408f0e8e1f0d5c513470986b6244a380c5790b351bd624e84ff09891bbe2bc8f8e8ddb12bc297413181da05fa095c131002e04aa373c6e70ef11b7e33685a48db70af41b846d78952134a36ac6750f691b4e1ca83de8d9f1e143ca43c7811e0a6a1dfc3bf00360f1a361c7b50d5a1962360c66f0b551afe3b087c28d7714dc2b846b389521352353c2eb06951a963ad87830b32198426146658952135a304c7b50f2e18222e9c66d0b4d173625384d48b2f05ec2bfc4270a6513061db85aa894b09a41a544878b06184a203c4270a5910062c385a487a31de42b743cd82f614ba1e5c58700510e8e3ae84c487170af41b743838246135a1b2c5870b0a00a219ac5830b550c5e254852c838314e40e04313824a0c32140c2690c29094e2c185a683ef09a41a241f385d60d120cac1bf032907162bd86088383127c2934183809e1d0439e86ab0d8e002c0fd417380da119c3614147808e024a084c33706cd041e0708fe6820b162430940e981d239542018e4881d30fb41fb8e4e818300fc04940bf8ab212bc296409b81de05fa033c5290e0901562c48646807303d4175817e806b036c0218fe4801f05fc0c180f70a59000e01c8003001e00d461180e90296358a01ac14301b600d46b181450f8233da01ac143028d003e001806700aa019c05d80030286041c0078be31a2a02fc7ee8c94801f041c033809f0136003c0018143007200d4084817317e2030405f81c1179a0f4403780eb19f204e409d8c5b0622136c79f81050dfd05ce03380bb0006050c3e04109854e05cc05d814300ca017c10c803f06ca042405f8400806b041c0338003028600e40e2803517e2033462b41c5879a02ec0a18fdd02e5041e03380bb020d052623f839e80cf000c0a48067038a052c68a41c580ce052400781c5000507262c88fce838b0a9c114814b206d05be2e685d30ce50536114816e8293003c15381d9009e01ac00181430072019c0a48be317e206a40b981c501c603040a682b718b203ac7dd81390276316c18884ef189611a47dc86cb1f161aac12c8f3f04f238220e2c1a9054e013c035814318ae053462c80eb1f7604e462d831108be1b2c355832f1e7d05ce5f8814517ad052601c80db001e000c0a187c1029105be153838a8293052468a814519c1052606d82a7203640740848fc719e205146ab410998fe051464e40e981be03a2083c00301d3050c0e840c1854e0cbc19a400f8006003c60980670296357204cc399072e19ca033c003028600e401ec0df03a1003e01c80030286036c3e0800e807701ac15483371ed900d606d87c0801f000c67a800f028a3572007c0390006050c06d8d0b028600f2001c0390182000c05d809d0136003c01a8c23018a02f46b18cb12016349c6d58cf7043e00ec15b8d2d00cd00ee10f81d519ee387418283150dea07e201ac00f0006026404d809d018200d46b1803b017e094c658403b9ac6349c5c98b95009e33dc074818b1b56075401d8107060a1b3c36b8ff51ee61a9437b8f2102e2129410e81d503f207ec2bf81ef05ce0d4c18a83170cca0cea033c0e903aa041c3678ff51ee605bc7e881f8806b3cb401c80c10006003c1898d27013a33dc01a82b71b56)))) (q (q (ReplayFast.packedGroup 6 0x251a493c5410a86249a842c679161a417c4f8508385e21a143395081a0ee09c2496d0810a6e14f4496508195ee150c495507f85e20d3283ec3ad20f7351c67fccff0f1141e61ad835911ed41c62a390709df30d5c77c50778b0e16aa83ac507075a130a839c0f9060d41c629c853f127541be0b38251069541b624f8ca2a0d7023c14c504f8412413a82fc35d20bd41a61808ef6a0cf0d643e150658a7214fc52750638a72151429f8acaa0c314e429f8b3aa0bf07b482146c583021b141a450598d2641620e2c251038941268248788a0bb07ac4b74fa980323ea282dc685064141662a28442879716b42d383bb0795415e19588bea0ab070c3e65045a08a107c0bd8f5b0a5e19b433883470b560eec80b87ca994719dc6515017810a068c80b81a4a0a70ca44b550519afa3cc2763c1bf03722272221c3af0c4219dc3e187b30c121d5c3c2844305063b1a825c61f20953d8e311862113853d067b18f4102f6225c0d18d730349413e3448f3095bb2b74316862b13c52b76504862f15b941360f68ec6a097188c31089e09ec7008c0128f62923b412c826891d0a8224b2826c5430a922af2825c5450a7e151c49050498ec2132a823c24f01820a6a822c4b702fa14ba35fc6bf09951b160c086c4a0871a4c2bd861f20833c8c2cd503f888e11bc26984ab095210ca81ec46f092d40e60df81b9118d40de0888028a06b10cc237845687070ee41c143d18ede0f42818c025003604b280dca6d14b6299c4be861d0c66348c80d901ea05f0d3c5125023865226e280fc48f0bea194a0e2c61f0389406e3c887a2a0330d0c3395017838e04b2809c39d086524061ab8900a01f1a1c27d500b8d0613ea804c7610f113e961ab8fa4a00319b433384fa9fff0e842d24ffb81de06027fcc38f0b553fde07084969feb11ec3234fed8bee16047ee4fe58af217a43128c929fc717f42d64fe1891e1f327efc7930f4a194a7eec6810bb53f6e19489be9fa30ca4191897e9f9f141c2808a469f9700a417c8fc7896619ca3acc49f03821d642614a8b86462a2a7e0c32913791cde1ab873707013eee3198b128b730f3c2dc4f8f8c3a3e3a7dbc3ad1e753ece2478b649f5f0f742f24e3589fe040c0df8e350de93eb61918a8e9f4b0d6c4864a9586462a527d0c3bb08ad3e6e0df87cc9f3309dc159829a9f2317bc6a34f8f891e1b0a578c50315e13e262818af290df070c4374f8383b60aec13b4f7f804605fa65ac6331e891826349861f0af61822480c35b069e2402534c69314d5297e5348a5f0c3a2982534c6250c3e29a201dc1af0075327e65a8c9e97af013c5eb455588be1552084c2a902112dc61138b709d8f187c7634ea3890a3a8a0c9c355032500be0178fac9bdf0fe46f747e38a721f8a6c5c1b11b15351e30f8d46979b00c45e64f7d81c6405a7bdc2b71711095e15482568f77118c3dd47b983661ee23d5c2ab0f55397606a8e5c9107187c4414d238c3a348a380c5e90e0105b6161816c8deb14fc37a4f6d81b63f9272fc5c11cbd3da601f8fda9e833d047b480949e5f05647974f698032006c7b1c271016e10ba7b0c17b0a613d6e0bd852f0ce20d2a7a0c0af016209c4013842e9e6b1204799c2bf0171334623e8cd09de705ec744428b9de60a2a798c2f106413c8615a82149e3318942cc4eed83fa3da402b4ee5827e36dc0b24edd83aa08740fc41ff83b207fa384c34f0e113b1e1d788829937326c6994ea387e6385a750c6890b02176a03dc0db05b900b6016807a8a5318942d087a70ca903de07b8528818303440604e89895214ba0c9c53d03253a163398f8d1d0716340144e81871a3bf26d5c34b06e517162e280409afb076c77640bd855a0c543e2407b817a01ec02b48fd8296031402b48ef8b1e109430948e591ca23bc47b81eb11f923be0f381e91211239647188ef03da2392321c01b071e35f41748daa8c83190405b86429cdf09a414a4e5f8cce19b41208f57056a084272ec2911cb7011c0484e598086017a728c62b0b31392e1ab82e31ded36c62db8db09c6f14e424f84c29c6b1d6c719c7790ae9372e0ea8dca8f9b1f342ba4e25897219ca70ec3ad0a023a7270bce1707fe101475c4e179d36102c7504e0b8b4a382633684d69c0f2fb45f983e717dd37be1f88dee9c0b09547724dfb83b21f1a6f9c2a71f1109f610f827c9b97086c6e544c58a7213126bfcd7b07e635fa6f7c3eb188537ae2bd861f0b352f562c085a697a716042d545e38af216622efc5e30cce177a5e1c4270c252f065e08bd5177e06345e94bc197822f0c0c78bda978306440c58bc09bcb07b431685a09baf18946854dd5893a130a02ac5e100aa178a6e9c5810bc11dae33d876b09c1374630786110bb5372e15087c69b8f19b433881e49b8307546d8c2af03f536ae269812c9b3f3ca41ef4d91816205640e84d8f871e10b2294c529030d36367ab820e9b1714840ba4d8183660ac41b34d7d89620e743394d7382a204ea0ffc2a703fd359e02483c2925f0ef42d548b99ace22e443a8101125d22e607e81031171359e44f890901fe28f26b1c211003e02e26aec62f0881355e253868b0ce5351e1d68d3b8af6166269bc6250a7e141c2f786a5875a1a9225ec661097a167a698c7a50cb134be21384549a5b160c1318614888b1ed43aa84449a4f1a2c27d479d8a82) (q (ReplayFast.packedGroup 6 0x280a866c5f90b4d3e860458fa0a08b006c04583bb1d953c3617b83449de701c4768c5870b0a4332766c5a71cc719bc2c390969abb04b47944d518cce169a6a4c473083e113266bd0451ec1331e23c856098970b2c3614bb380de01d405680b5198d1d6629c8758945741541a247d383ca09ac05c46df8a7e14dc57f451b80e2007c84b44e98b0a16aa1cec49708990a1e36f8287076e12441da8d4908620ef41ce84e9094e3d242878683088a43346a88813102220143e9880b091e143420a8ec089d30a1c1db849113c635241de83b5073a157452d8a6d2036123c5d984e90a363b3426684d1196243340118587210604f2274ca2b09d2046428a8cd709aa059c24d90d50ef215cc0da81a7189603440b24d51901a43326a4c4a91de605ec29984791a91335e08c8f4b189606924e1c359138529462be86330c0d13a634a869314a10a1e14384a91de605ec269853308f213a42b048998bc2176c1038646850f0a1c36fc2eb06250a1e46490af073a296c143851b8a1a140c44c42879aba0e748578d5114b6406c5158a6913c6232428d84910dbe135c0918a6d091e3aa42b78bb307d610143bc8eb718c61dfc78686d100be036c7618cd71cc610ec14389c28dbf179c36f4d5d873a42bc6a88a5b2036146c2488d5d14da123c768501b94a615345264d5d8bfa17dc5358a53146a105480d4d51a196048c6ae84d30d1e35442d250d986b2274a86bc35912b528c63178a30a1ab1dbc3bf8359139e270c77889c89457150429b8a2aa1a70d1c1a4807320a9434603880730691433e05681d11971433682a802902ee425a6bacd751d1a15b46bc4d758ad2159c6ba50b39aee3a2c2b58e92a0ab0bdc17c8028a06f161c0f25035855a09f26a8c5851aa201bc7655021891e3b9a794c1a12042069278fc54d1df53b2e81a84548d83115406b8496873b0e742548ef302f614cc23c85611a92134c274c4e9088a1b0484b4d49876e0e3c217439d873a146e2ae90af077a0ed42ae84a71e3e143c26a8111088a3ca42af444585ee161c339439d873a0f4685986230c3a28621cec51b0cf20e741d083b721260f444268b4113fa2b3c6a4869306ba122458f84450a0601dc3e681b5034e044408c813a87a319e41e88ecb206e0d744008d490a0627da81bc69507421ed43aa8503206d3b2e4338d490a062cca1e8c3b70cf23b2c1ae8a1713ce200420a8d4909120f42765c695076e0e843da87c30eaa1df476590d1206f40dc1db88371a922b22765c3b710ce2bac6a484891d950e761ce9093219a2b3c8578b1f1686123446488c50a0a2d04349867913fa0d7482a50cd8cf2433427e84d309b2129c08c90cf21a60d744fb85051129434e27e84d3094e126c869850d1181434e2a685051df622d2867cb330a0a237a866d0cd06ba285c50c89e7215e123420a83d187a227da866c6950cf21f0c3be90cf0d2a19e486890d3219a42bc3e6848d1669434e8578ac8a1a31a543db876d0a9a3b842928d0b082a059c0da81a10386046445a50cf96ca2bac857848d1d972ccc2a6856e873b0e747658454a19b42bc865811903862302765c08b00de3b2a81bc415091211021e8c54d07a23b824f1c9e30c42188c30e89e49e7b143482a4ecb9aa213026aec66d0981146e33c8b53140e2cec349835d0c46146c1d083b721262b643da84150eaa35742458b548a372d4c503862306ba1a4c59d839d0cf22d5428d909315b21ed420a87971a462f4c5a7451b96aa2d4c50386230d263cf422a8bd3219612143208b4f033618cc28d4a8786462a1a6a8c66d0b0e161481b84d69a930ef41da84a72016143c2e681111a921a0c01482f70ce535262c385811b3d147e34285150d21146e28d87b50d5a194c2f385ac8a3b11d424b451b8a363b2c28e8d488a37146c28f8d50a197136426b868f0dbd432630e8623140942be253850f09a542ae2f085dd213311fc1ee439d873a11e42af439d9de63cdc805909908620e6c1ce838f09ae420c6db5099876e42642d2868f215e134a847c251211d42663369098a0a30bc482848c98a2a42aa39ac32b11911c4e16587130e6a1e64147825100ee0d140d38361036a0e02863c695168133d633c87b30f6a1c7438a8307051a01dc67a50c58a26430e2fd8f1aa18306d40d050bf8bce1a4285ec50720d942ee2fe8690a0db1a5483646578596195a85ccf5b208a3d02859d0b316c942de178868520a142d65b28b41142e2d8434a877f0f4a3ecc2f68ee695fb14fc29b8afc9d0b37943d38ee695d300a417b8e84942b07b479249e393c62ba43178a14a16718a450b50b1871e10c24f1c6270c52278a805c4a7201542be33685aaa15b1a3c2d24b5996b218a43128a0896b32d643168a14a1330edc26b866f0b0e0e7484b843301da11bc84c8180a157046426c4acd8a8214dc56650a983da07ac4b250a786462a4a805c50f2015429638e8663060d41468288344a1471a242c686729e870dc47a150a1808a035404850918cda19a4848509f86b2272a84ec35920a9426e529853714b5426603a838300520e3c22b819b09ad425e1a58347057a09c284ad095120e14f452750958a6e150c4825093a12614dc2a08acea1272b6429d8b3aa12308342f2508f86c20d22846c66f068942262549088a117161c2d3508989a61acc843c38f1acd249e4938ad90a92) (ReplayFast.packedGroup 6 0x27f4251867f0a6e392c2bd8a16851b0e041788685216e0d2c768836904a235f408c88c90a2a3d2c16d81a503420e84348815700ee179c123828d065225ba1c0c35714060c8c33a8a89153e276429b82cb03da1ed439b8715036a0a3c03b81a28517280c86c8a6b14da274c526909b0596398c3bf87610e66419c0d281a100ee06d4145908f0701419e07c81190dea290a510c12120da419c17882eb144141b6090904520ce0bac79480f905e20b8403e8a0320da375e4538a4d0a0a375a836c3570cea3d0429b86a30e3e0c1c0f6832313b13d0619588c49baf19d480d90d914da229c84d81c31bad28867a08a20a0cf425c7e0c0230275181e2bd86069e830cac46a407d82f601f46a48683197e225c25785590a6630bc21782eb05e20be400d838f1e863bc485780af025a35ce04a8151034535260bd90630ce212dc84b834b00323bc47a08561016202546b981a280fb05ec6a48683197e12bc2998423185e0bc482a808b1e863f6c03e81a2985f30bc84b4d4982f604847e08671095212d484b8019078a419c6a48560a0cf05ec7e08671212e006425484b720ce3d3480b8347069614c420f87caa0cf05ec7e08d5d8ce2425c00c84b709523cac6ae4f4182f63d04298506382f60f34663ccc70a65412e5ac861d0c46282a822c61f16b1407e3498f231a750a361ae81ed1bca0a347fcc7170f153f6e08a808b03490a2e1ac82cb05152bf62548afc9f8305ec29983cd083e158257cc53f0a6e2be27d9c53f0a6e28e27d0c3b120a93d662478f3c94432884193889e9e3f1e9c32c444f890a113a539c7850e2527ee1ac89fa8f2f0c8c539475986b2342a0e2c415075e38dc3ac875f02ce1e5c0e2834a94ef0c8c53b4acf89462b3a779c67f1ded2b768258adc93870d5c4e14ed1a12e0d2c011802709720782766c675208539ae80485a08883122c22042878342068c022812c84d73d8c45a4121824209ac1438f2b14850486795826b0242296a2d4c0b10ac10486090817b04d63cac76685f70d1e17f42d44e638d26188c833413d81e604f266bcb370add2f5633b850921392b3e1ac8f1e9463104c7ac483385960d6441947e394621f8a4e7c3a10899048609085f70bfa09ac1438f2b0d1e296c52185a985ae190453589d314da299c28382cb0c6639aa090c26b1e56296c795826b050e290c0908bb31da23cac1d0826b14a614fc135850721b20f448364121939e2b6414389cf158e273c56789cf04d628d450189cf050e2aec28386771e9a04844f189e7159222d41ac854d0386342a090c2eb02420a1c66b8ef317aa0f042d44bd589622f524e7c435050e09ac4e782eb0242335c0bb8f4d0ba604ec5eac6831de619ca090c121061928c607c830a939f296c52984351576290c21a89cf0a0e28c2135c2fd04d52cde3be87ac95fb05ec86d49df9de219f602381a485c7122479e426b84d60b8c0bd8ecc85c70d5c1358bd505c5195e1d48ca285c72bf4501826b13be19e41438fdb13c62aec3bf87b70f4a1e4459b8fb30cae278c24f82e306462a6a171c6790f6e1e4433e82e31cc519f63db87910cfa398e54f8fa114e9335e73190c8966f0a1c86a8167166d195e5678b43167e27f424686330cad2cde50189e315761dfc3d28b3716862cfc23c89fc966f280c4f187c30ee21dfc3d28fc119ae2cdc573847913cd3f6e13589df050e3b341e88071140619e476883a11fb62d0c59f8aff13fa123c16585ed0a7e1b0a7edc6790a6e1dfc3d290bd162627c423c8b189da3411476885a49f832c4c58c85ed21b932d61918a8895fb09ac4ef8bd50cf20a1c1e88afd216911e62f6902084d70d5c1438cb51f8205ec831826b1cc61b6c338853308f23fe42174fb3958e2bfc5898b191f4310546914cd795da2cdc5a14cb59f66277c1438bb31f8205ec66b8e631f4216ac1d990550db60f4465a4fa181163e8438381a28db70d2c36d8346996b05ec731868f0d2617dc32082872106126c25785ab0e820e8465a853f0a0e328a65acaf5162632d458c4fc19f6617dc2fe85e713be0a1c1e886930cf23f0429f877f0f4a3f6c50c896f203e284a7edc6930cf214fc3bf87a520423f6a80fc633203d3f0633c8fc121bb27c4349877f0f4a2c4c58c863320a70b2c32a4fc18a6e0ca44c9426b82f60a1c178826a9f6717f416b89df0cf20a1c3478b1721ba3ecc7e09052a1bb285c5b282cb0a0e2e6a7d9c53f0bce3eca7e0c6291f813ece3bf87a5142e3ecc7738b64a1b719c425b9097003235723d1c78d0f45435673182f12193425c57b85a899bf151456b4ad58c662d3a4efc9df1d9a17f419489b493bf05ec56a81670cf20a1c1ab8cdf13be2aec3e1877116a62c2456c8b3716754186159834499bf0d5c0bd8ad50cf241845a990c90efe1e945aa817b208a01c450382cb1da2337c3198b4f218f17dc2d34cdf8c52337c32a506182f641841438b089453150429f8a28a17311e4217426b84d60d2a840c3a91e75418e0bd90b90a612aee8318aba9463127c8408a309ec7127c20a850714630ea424484c308821d543af49cf9ec628c44e75081882a29aa135d0970032009c13583c121013bc60d081a501a6025259bc49f1de12bde00c802707812b5634a8693166d2aee56a85410a6e2aea56acabd0a762bda501c693218d277e50186210c46277a501cad50c5e))) (q (q (ReplayFast.packedGroup 6 0x70603e8f2b0381059e03e8f2b02ce14140e0452786562332282c2f1140e296c5aa81ed0a0a046438945058656233a227c52720de18221c0c357213d0706549832314b5059e79582f90af6187c349867500fa07040b382e105e214142ac90a70701070603e8a0682cf01f417c8f2b0c0e1a1476881670f2a19d4731877116762c240e0861f0d26296c5aa81ed089d181e33a861f06b21a4c28287590ab2398c3db87710f22225c30381670fc5181e30f8ed106961a0412887370c0d225e5438a4e8fc7070422787d383da296a3cec5170d211e5659d853916111d66548832314b11c4e1ac861f0e261e142f78c908ab3419429c8a868a0b141451d451b8116069a1c0ca4f143e291c84f8a3b093e3bca17cc381112e12bc0bd8683185e0be417885591ffa32fc7a180af0272225c2ac84af02f61a0c6178cbf0a3610bc00d8d731de1146e0bd84231fb641521c0c3810952418a1c0c38105fa05ec30f807d20c635243368671096e2bf428d83470696425c7ed82511afa0af480b8f430fa6107c7b0848108fa424439b8607140e2d545a7879503da1e14380473795aa2d52282c32314f10e0603e83811e9a296a1c0c17b1aba418a171c7490f110a2e28785cc838b41744e9407d824201f4501828b038a2b341c08505167a1cdc56e8ae116b6298c33c8f6305c62c347a488d48e6f2cf456682eb1e9a3d3c5ad87e3161914165668add06ae27ec1ac89cd13c228247a78f6313d90e0603e8121051607141c08b3d0a0a2b845ad8b2b14c6128c2a686791df51416090807d0516071459e8f4d15c22d6c59588d5082a15340e185048d7b0d644e64381824207141ac8a0c84d7144c34841c58d7a0a2c0908add0702071403e8a7304d51cce1d68ac684d72b7413585370cea280c18987b70eda1ccc50b8cfd13ed1cce29b867514061ed43c387b70eda2d9420a8ee1149a0ebe0f683ab11050c4e1ab90d884d72b744e185370cea280c3da87870f6e1db451a83af15922bac4f381ed0a4a0c8c441816714ea0e84178868511923b420e2c38102420a2c56e807d14061af41898f4f0a6e3d3457681c511be09ac45f41c59e9e0bac39981c5142d1cce29b867506b20b8a221c41508850c4e7a682eb0625141629b850518523b82189c675075e0c4c46f8895159e2302189c5370cea070c189854d0a0a342c2b883590ef2285c3b78cfc86272ccc4fb841506b241641898af4875f14dc56489e7116a15341d746bd870201f45a143af838614143ac438182420a2c56e807d14063cac39b86bd0cea2b74501838113ce285c4e9841506ae1e741d083af215e27c21c0c5370cea2b7450182cb06b20e04575848d0bde1b0a1c0c5370cea2b741ac83810cea280c51a84150f3a41641d090af14851af633a86bd13ce285c4fb8af913a51af629b867505960d6435187b70e2e1db477c873314d62ccc0f685251dea0c8c0b382510d7a2a72399c2cb0a6e19d41ac87b70eda1054770879d20b229341d08af511920c8c46081c30e653be651a8ac903da14943cc832302ce094435e8a748e6f01f41458f2b212627f439b8a5295f3128c2a683571df507160e289f08e3f12343e641c58a120712145c1210e3e2d7438f812106920a2c03e8a031e563be47a48af90a261a0c5ad8a0d14c619e47a0863316ae0ca434885fb13713d061ac877f0f4a0b2c85f86549df33cac38f81211c9723546ebc32b14c51f8e33b8a0d11aa398c3b087e28e3f04841a4828b00fa1c7c539c67514062d0c50c8b650a6e0d6473187b50ec21e1c5398a6d03da220c1d090af19eb0eb458c4a7385d63d347a788e10fc62c6238fc67502420d24145807d140629cc7a68f490e3e285c4fe89d313e214dc1ab88338f6a1e1c7c8471f9e92144c7a686750d060d245018359059633d429b86a30f6e1ed438b871f0eda1e1c6eb8e4b03da1e64147832304a201dc77c81670382113c09a8a9c889f104c16583590cea1a8c38b828f00ee1e643da87871106180c1d0844f10653be61a581a505c241ca725cf9114d5375e5218b17217e421267aca5315fe14fc39b4a738cea04841a4807d140629cc29b8f2b19ea22544e983571eb133d603e8121069229cc29b867514060d643bf87a50bde40825acd05714852d0634184a7215e048c7d08c2e94e723147958a218656294a1a4cb590c3a188c30f8a0a85170a2c0b3807d140604841a48a0d16562cf41ac85250a6e1dc43e186791e56298a294c5ef0a510d261a48f4d0cea0a2c0b3807d140629cc1ac8a211686401c1464a7393ee27f44e985371df21492510cf4d06b2288429f853721362bfc5a081ed0232232438a857b074219c4539859e94430d6433a8a030f6e1db45108a530a4a2932510c6750e6e14941c08b328e6f19d45a083818bde417a1a4c28b0cea059c03e8a0307023cac6eb8357069214dc7a0434994061edc3b68323051a0b2c1a487338e6e0d8419590b711550e064fb89fd112a141429b85250a9a070c61443498386231429288c0851b2d0c2928b3485170484145904b0516288403e81211e9a280c5318b5d141a2cf433c82cb0a6e0c8c54b82f10d0a42dc76883610232430439b428b8242411433a8a211e9a01f4501828b06ae0a341b090b7068e0d2433882e104a20e040f68cf50a7e14dc57f8715823219fe28a84d4870319d450189d913ee) (ReplayFast.packedGroup 6 0x1c42f3907f0ffa1cac3e782dd1fba19bc18487eb184201cc038885d104e1fd440b81eb17ba0cdc5fe47fd8412178433783208d4f01cc03886a68fd701bc03982930ffe1fac2f888590ffa095441147eb8fe21f9c12a87ea8fff1ffc432825510492f1e5e38bfd050a307a84fc8570bde217a84ec6d31e02114a84dc027004a0bea704c3b71c121302848c2991fae0a6a847c025096a42160bf853296770adc05c493f927e150c59d4d4580e601d46a2508185320354049435f86be150c3bf45e58bca1bf43094e339a6e38ca4d6c97514aa07a44e541e7a15227fc0f389ac9ecb3d942cc50798d5e015a839c44b028d41c610b8246a0df15e4649501f8c3e407a836c0d5034d2a1e54388cea0cf0b4c14d4ff984aa37ac7fc8798a0bf07a46f544e789ce1bf282ec4a909aa3d86098853285130d4c144427183c209c26e6cc0707ee37325c3c019170d3c7e02280969c07122c32c4de9876e134a6b4c625046a08e42d0cf1f0b4132a62138f608a4f17b429340079bfe380c6f480071951025606480c51ad100fe01f80949d67012426947659baa12743b24d35835206b40d58d34991b06440c58c8c959f19a45674e51857e09da706c47107c537f61d58e5099cf339c6fe85b11c19339e2da85b31d6533766398cdd031a339a822c031208941661628646a0af00841e1504d83c209ba007c341001d412e1c983c2a08b08c402b504381e605027efc017004a0f0a7e6c027004a0bec7c647d38fa60d127dfc0dd092e3da4248846f08a935d66ba90b29f3b160486342bb83b60aec1074f0f81b60ad416e4e5f81de04ea504c477072a0f924c5c00d00221f1a3a8c751128e06e44674751838606fc43c473985723f3478746e59cbe16aa35dc58121991ae6236863a842b0b0c10a43558a9a1aea19ec5431a150c2e33785a685cf30bc014810d061504960928f52832b0b9c2a18355032a0d8c37287250679096e7ef860484b3434c0778028820f189c4c5407f94120ca41928a228013041c23884fa800f180c15284670872002413f8007000a105c12c8fbf0ea1002621c827f0c060a940678467001201fc35c8f9d0e72096c0b58418a02f3d5c10947e780e601bc14987e69fcf03747f3500780e60aec05c41e384e609bc0f186129fb7160c30a4fd18eb61d127e3c58905013e8620986128a4b05ac2924f9187da3aaa7c0c28104d24232084c1af02113d8e04784548c13187c304492da0e224b269dc35720f1190e30f8d3a87370e6c3214f4f8b6e30147c081fc993b19d464e4f4d8eb615148404f4b85de0c2a7a1c06f00ea1152068c689041242aa04ac0d101293d062c283b50b493c5e78b81a6959b2b34722837f1aed3bee2d685a70b0a0f0277cc20303c917562ea86729deb1a242f04ef3895212b40c34cb1996204648674ef1809204b2731c02902ee434a70cc4b1073d0a2612a828893830d3c4e04ab78d2e1a4c55b4aaf8d2a1a5c5574da780e201cc1a54cad993e384c65682851b4d2b1e5638b090a8a2b626d7c0751cc532ee29f899a9967329c70c8cbb050636ea653cca704f60a146594ca7994e09fc6d74cd99bba33641428e669dc314fc2ba49fb8b0a0ecc2d2417982f227ea768c2b305721852741c0ef0271398e1c780289ca70af413b4e4d8ce20c2a3e9c6710cde1f4a6bec2c1042135e66158e4d07da394a6b9d0b90a6535b63448d6b985219ca6aec38d185d26164bf8363130935267228dc504f638823cac6df0f2933f6079867299ef02bc1b74cbf8d163f1a648ccf70b4d30be17682ef005130a617982f500512d061618210967306640cd8164963b070c2a084890ae92b1e29f8541158d2bf62838503146d2be677480290222135256ac117061d2b3e3388320959b0dd41bb8d6a95930cac4be4a87918a15344604a7794ee0dd41bf8d7894ef391c1bb8d6c94e72c1c2808b26949f01241e0812d05d23e3250fc48915d9244e489823d047608ac6074a158d0a0bd4190415f8346057c0d24a099fa225f24fcc48913f127ee25b852e93f30ea42838ea6939b0d7450a49c394ee28da44bc3ad203d22361018dc69067133c76547e3815e0dc23e9c39f20a91c4e1c683e08c1315ec3024607893e127458e45b9893a26722acc2b706e114a63498b168a4f18cc2dc450594860c8c53e44d7875a14a2227c2c91b75110e29f8a42875f1a1c33982f98b163a0a0e2c3b109ad070607c83a109b1059e1b882c50582177a090c1ed038901f603e8121169201f45a98f2b089e059c17c807d070207045039093215e0e8430f86930cea1ed43c387d311050706503867507021a4c30f8abb0f6a1e1c1d78505088628b40f681c08a0b293c8268aca875f2af41d78a3a88871a4c221444f9e56059c17c807d0702113c4e589f9140a14144f58f4906562232282c61f0d2619d429c8832889f3cac03e838102ce0be42828a59089e2c1c7a48526889f07b42278b388a0b3cac0b3868305f215ec30f807d0a0a3d24253850f215e433c1c184d507420ec40888b4103362ba439b86910bce34ec3c087830f221e94302865308261214229450587021e5430f86930cea1ed43c3850503da3e4451d45058cea17bc821444f8a7219d4349861f0f6a1e1c0e0c3ad1105059e17c807d1e560e040b381c105e2187c349867516762ca48498ad909461edc20a876d089d)) (q (ReplayFast.packedGroup 6 0x31ea70bc23f1e1d384e20283df071a31ea6fdcedd18e1379e00385b50b6631f48138c8891ef322432780b707b223da6e5cdcb18e1378e78a8c849a2b10245df465183560a7e18e8c78846701ac2eb8c7d00a2171c64380bb016202bc0568d15177e037406c8ce5190231bc63b845d0ca20a7c13d82330e3206b46428c9907de320a68ac5d71a29369618e8d5b828203c467e421f83ae0a9c10f81fa9a87036c5df80e31a430fcc64044f188b6117422f8c7f18fa32142788a089a2b31f42e38d0f87f2321a684c60f0a66158a681c60104ed33c61fd8c8299cf172c3df83de99cb036c05c4ce186ee31e266dc0e306363202655cc77028602ec655431980d60aa4363427384e62efc22c81350632320422e8c7d19a73f0c18dc3ff18f50c661398bbf013e02a422c8135028600cc18c8c7c80670c447e18e0d07ba31ec2d78689013200cc18d8c7304523bb2656c2a1054e31dc7ec8c74863311a42b08c8484e704d40ab8cd3190232b463c8319063e336c63e846b04e60b146444cdb81323bf2669c13508ba116c63e86fd18fd32b61bb8c6e995741146384c99835231b40ad84eb1cbd2f2637c8c6f07ce31ec1f88bc8992f056c6414c958df20b3a647c019004e077c0ee8c8f03b602c406c80dd01b631dc14981db18ea09ec6418c8118de15b401383df0b96321c1198964991f1c6c1ee80b100c1312606c80db178f2f1c637427388d209cc642436b81b20daa37cc3f307de0f9c5df8c830df231ea615c3eb18f5308611f8fa900c1307e1c3881d18f5004602786cd0f8e1d4c008841a96e30754638464d80d637ea000c1fd0f8a3dcc00090788437086c638400b819606b4005427388c6117463f8c8100ea3f9a07bc0f718ea37cc38187310c6a18043018c7f0a563cda07bc47d057a1f2c1a080d901ee13d404d879f063e2224826400b8c9a16cc11382a105be01ac034800b18ea31b45b881fb06820af413c870304e61cc4300863485bf0a8402787c70d961c640e981d90eea09e463a863505be350c300833f212d307623b87cb18ea07645b8827b18e1306e1ba8c78978b2f1409f813909d6005c64183ef07ee320477f8bbe978b2f145df815b02ae320c63783e907ea31ec5e4cc87006a2f1e1bf8c76978b0fdc1f98c83190213ac80649d9843a31c2067c1d9019e31f41118db0819f07641578c71043609ec0fd8f3f0b5e0c443698c7f0c06033c6408f01004a405447dc37f18dd033e32780ce91ef0ac423083dd07be136c27a84ef0b5e321464181b30c7215543b9879a8b87001c325864d190231dc15b8fea870b16dc1c2846b07a516f62e185bc9113020c0d3486b89aa3d1c098486790ce31141f98ea690cf0f9c1f68c608acf15b42b38d5a8e1f0d3c387484d956a0d8c54d4849952e0d8c559471b89da138c33944f393b20d8c4ed44f189e213cc7ab40cf819e1c6a27cc4f90ce520c6418884911f6040447b484981fa03fc4e24831911621b408188888fbf175c5b9443d8fbe340a21dc43d1a1210ec640443d887a10dc63f482b80360f7a097c045025d2086024812e903b010c030481986b620620dcc1b91b4a08f45fd41b9846a08dc60d417f82fe070c0dc88ec82ff21f40df886a81eb03d40bf481794fa0d8c5544811955a0d8c542480587e60f9c62447f78a2615721a9c019004e0f1201bc03710060d4c3fb4801815a073a38fc5410e3d1ffe40587e1100a204420a87fe8fe31fc46a287ec8fff01d40378071203a1ffc68a819119291ffe03a806f00e2407467047f9876e3d0a3f7c6950d2e20822edc5db105a14dc41545db8a761504424403786a20d743fc4007800e008400e8015003e367c05a8021000e0f742f384ef1e35001e01b800700a6179c40b44958cd619bc2ed418f8bce0fe470b41678d0a1a4201bc037000d057e16e8296818733c466d4055992e343c0c78ce4806f08f43fa400790ce00dc4268055184202d40598d450c8a2ecc00f80b3042202d40568495000e1fbc42f885110620b342468c2a800f001c5e28c1c806f2134433816700aa2f744318d4502be01d45d98801016a02b424a80b306de191410c806f00e61ffc40e8bc70b620ac47148e15195e389c32580c3006e36a25e3c0731c5a0fc471d47ff9a8a17b43ff400780e62f1c03a8ce700de01c42d985b1000e34825e3cbc70b6616c46f14bc79c5a16d46f34bc58b6a3152434c18f1931219e0b380550bce3a846a280b50166191a0b3c167109b01bc0398299106f02cc05682da82cf059c0598370904f2f1c4138bc504f62f22413c27f05062ffa40cc5431f35059e02a81671031207603780731959059e6a2806f00e60a5c40e88691002219c1b182cb02cd20662f390d110323244655416784aa384a0afc06f00e60a4a02ac16719a602b400a806100aa1a0460f4055983e005403880b30bce0dc401090d3016a01d47fe8531217e2ecc03980ad00de015411f829700be057c413884d106e200464787e499a7059c61086850bce307c1048054984302b4669416782ce307e84f885d0bd221a25eec2f11b4d216603a80730c31015605a80b300a9208e03a80710a6202d43f5c07500e23ff20b3c7eb0bce059c05a80b30d120c7402a47eb8fd602d4059807500e6007c2f387cf0bbe083c40bc0b3015a01bc039824f05320b6a3f5c681016a02cc056807500e6) (ReplayFast.packedGroup 6 0x1a4078801301ce008c1b081af013e04240de8f750022116423f848108f61b3463e8c8518fe1d4c2908d8b07120cdc0b8841a802306f47ba809f021203bc63681af06c20144639806901e603c4009801d004611742d7816f0b7a31f464384f90aa231d415584f70c02183c6428c7f08d214840084551835e004c073802503b20cdc3268df302ea118c37d851918fe3e2c219860104bd13e6113822d18ee33945df44f78556183430786730a6613dc2b1445d8c92027a22dc52f08650ac67878be309f1095e27a8f0e837b027c08480ef18da06bc0288c73009e01a407980f10026009436481bd190a095c22e845b18fa31fc27a816f1411095e01280f101e6027c0778c6d035e01a4009805118e6013c08486c9003a116405c81bd190a32041678fe91f5106f62348c7d02de0102084c01d0176407405c84751901027e0778c6d035e0d840288c7301e2004c073801d0046322408480bb203a02e4640847108e611bc63e8c8518fe16dc290825709be320c04f879b0e9e1ae43dd81718c020aac63a409fa03a32042398c8508de31fc290809f1eea1dcc0b88553031206f47978c6e84af301439f87b882133224084805118e6013c0778c6d00d2004c0d782570d961aac18a8dfa84af11b42358467190a31f463f84f514110426644805118e6013c07780250b5e095c3438109056211842358c811dfa31f2158c6010b5e322463681af00d2004c36587750c7504260778c6d06c2014463980f100460aac63a83150211095e2d78c8901de31b40d7836100a231cc02780f301e2004c01186730b1216041558c75069a076419b82b104ae0fac3268c7103d22aca1f5c02508da11842358c850793320463e84f51df90ac6034801301ce1c2c7c58f751f7205d423584670a3231f479b8c7e85570d1c13b410983fe1bfc397810880a30144099831d18f20dd41bb8c77007a31ba028c0f301e2008c10b805118fa05b62e885d90ce5014607980f10046085c050820f01de31b4009816d05562efc1588051036232142398d208563031c63b82411a1d0aa620d80a38666340a028c0a105562efc644846b00a2086403480a305510aae1e4836b21662f1a0b6c023041e007405c816d177e3a8406e8c8082db007405c80bb01e603c40118217014232242358051041e08640778c6d00d2004c051816d05533e6c7ae416d803a02e40d48c6f07e60b3a051c143027e1a1c33985c11a1d004e00e829d01460aa4644802300260aac10b863d0172171c643816d18fa0fc464080dd1dfd0aae1548c8900260bd415580f301410aae009829d004608441f58c7705460a7a154c2b118f20a741b882b118f20c74009416d8146004c1548c7f02da322415882ab18f105b6012802302da175c30582f50ba90aae00e829d055231fc23b80b90fc60aa463f847701460aac63a8611004a0bd460e42a98026154414f82f50146004c01282b10552322463a85d70c1a175665f8f0e8aa3104c0518013053a008c10b816d0209028e009829d0046028c64482a518ee154410783eb848208fc6438bbf07d6173e2058c808aa3004c0518c8905620a7a051c0a308ea11fc119cc81015331f4052c3f32179028e009829d003a008c05c80a304ee31d4322823318e1028e00e829d0026009400b905501e61914050c5cf0ba9004e14e8c73055e3224009864718e60a9c63a82ad18f202841a08025003a005c00982af1912008c30680a3190a029427b8fca814b342425b8562814731cc1538c75055e32243078c7f0c020ab463c80a1068231b419982a118ee00740098f7b18de42e464080a9014a039c012856b0a42362c37187530eee106c2a8838909b6426463e40a198e60ab463c82a7071631d2009cc73055a31e414e836f055e322423d8c7f08fe31f41c48481190a42e464082a718ea0ab463c80a30142039c199834118da362c36e8c7103aa004c01890bd97922efa85cc2af191211d46564be388f6182c5f141dfa17207740ef871b1906009c00c83df016210245df824300c142e601383e08c7316cc157822d03f61c0c3988638a16f09047b6c40b190d1c3623f82b919ca00540038f6d190d003663981d518fa36c43818f970d561d0c006870d190a137c64b470da152320464b838587de31f2006c46b055e16dc027836b18de0e141e98c7b001a010c3868c852152320480e83ef0d963264641470d86d631bc0d686c70176032c0ad806118ee320c12283f5190d0196071824500ca00d463d90b70e1a31f285bc3e9192d3e8e15c8fa2a16b05647c950b3848a08fc2ef50a988e6037424b509f9c7631da83fc29d054a339463b4221844231c280ec0c9019a407283cc1e104ed097613b843306660972813c0cb018e4076637836b177d405606390449fcf172c1084fdd847631da39fc7730e7d3f660a58c6e89cf11ac236846718fa32142738c7e9f530de46374f9b806231c26f3c4971901307665f83dc86f30de463b473b800e02e43e5829d05820adc63a8c7318ee07646f381fb018e1c0c398873b0c06307463f4639855e116431c4f3f80c22efa787c47f07c90fae003829d0bce3fac63e83eb1dff0fe45df43eb81b608fc0308c87008631ec15a800707fa0fac6408feb18f93bb61f98c7c9d4f0c7460d4ce78486339a750c24307e2321a71dc36b11f538b615c82dc8df31be46404e2987fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3464081d987e231f2027c065190e001c71d8c7703b2339422c823f18e6013c638821906d631bc2d98dc11f2e07ec36381ad190a11cc64c847d19020e1464141fb990e31cc2d9863100da218463f84770bbd076671d8c77047e31cc10c8065190e0dac637829d05720adc1598c8918f231d42d981ab0c9a11842368c81215232120dec4ef027501960de8c8106d6019463741bd9c7631dc01a8c7b037a07642778cf083b338ec63b803518f60f9c63e41bd802204ec0ad8c8306d631bc0de8c8100cb0dfc0328c76837b38ec63b803507f631ea0dbc1ad18dd06ce0d9829e83633db412081df1fcd067e3a5801283073f4c06f8c6f0296038c6408183216e3c820c1cc710062037c63780e31902013405d80af0ca2060c11a8c8700ae09047ca821118b613c463a8319053d060e07185ce82eb0424242851d02e30b3c5e3416f871a1712084c47501f7038c24b40e78022136c26f813b02b2320a04fcbbf013e032a067cc7b0147111c249409f977e409c63b82b518e608b415c8c890b660acc63a8df30dfe1dcc39782b718f2031463780a302b2027a051c011027604e426d84f5062232146c087b90e5a0ccc28c80a281970fe463e40a3830e31b2034c0e31f45017e2db821b0306262c1e9405188e23202009c4091905004600980e7004a03bc07880f318da01a4008805f00a2322415c82c5057e0b0c63b8c7918ea31cc8138337009e032c0518c7d04ae32141588c7f1b1611947b740a38022014464482b918ee0b0c6398223058a31e415f8c75130600440288c89058631cc02780ef18da0b1463c82bf18ea0cdc0ec82b918ee409c02f80b700d2004c07380250df63e5c7c58f710d8e097c0ba84630c02028a065c01100a232241618c73057e31d40ec82b918ee409c1628c79016e03bc63680f301e2004c2d7816f0b7a31f464382270aa21b840fd40518022014463b82b705660ad463c8c7518e6032c37d80cf0b5e0c540ff40cf81961bec008805118ee0ad463982b718f20acc63a80cf18fa0c543d540cf802202dc80240cb81de31b4008805118ee0adc63c82b318ea0cdc15a8c7303b2017c05b801301ce00947c58f7104be05d43008603014714642198c7e80a300440288c730582306a028c011015e005c0288219044a3cfa028c05f002202dc0778c6d00d2004c0128051190a11b40518c7d0dd6409c3268c75057a02f463c40a3a04e16dc6e5409f881a320a028c02500a2118423583c880a3013c813805f002203bc636806901e603c400980250d961aac0288c7900be03bc6368069002202dc012902d18fa16dc05e4051816e02bc15e8c7503b2033c6d88bbf00a231f202fc011016e02bc0778c6d01e603c4012801d014e06c40d481af190a31bc63c8f1d06d63dec1608c89177e31dc639822500a231f41f98de680a31cec27a8c870b920f92008c0ef18da009402f80fb18fa00440d8902d1909004600e805f0172028c63782cf019632245c48c770c9e118404f80bb002231e40288c7301de31b4034810905bd028e0658c8907d603bc63681a90212028c63f80cb1912027c00e805f017202ec0288c73009e01a400980e7004a008c36486cb1eea1dd4326863b18ea180412e410981f631f402f80250dd503ee0518c7f0196322404f801d00be02e405d805118e6013c0778c6d00d203cc00980250b6e11ac64a8c6f03521b2c084877508b6180431d40a38196322404f801d00be02e405d805118e6013c0778c6d00d2004c073802308ce03ec63e85b7192a31bc0d486c90d9604243268f750eea321463a8d8b014618ea07dc05f004a0f740658c8908ce007402f80b901760144639804f01de31b4034801309b613d464281b10a421b243b985568197017c32480ef01e203cc0088c7902e2032c63f85af02de03ec63e40cb8c16183c065867282e3017c32340fb813e007402f80b90176004463c805118e603bc636801301ce118c07d8c85021206a464a8c6e821301a43e28311178903ee027806903621f1436483111eea0dcc1998d8a813f007402f805118e6086c63b8ce5013d032e18f8daa80bf014463989d900bd027e1148bbe80bf0144639809f00be31d40ec8459009e03bc636806901e6004c0658c7d08fa11dc23f8c850a6a31fc64481b10a42180c36687c7037a1d4c2d989a702e217f464340cb8196029464040cb813e017c63a84590162004463c805118e603bc6368013003a11c407d847318fa322464285b70362193204fc05118e603bc079901d02123204238847308de31f429a89d9013e2efc0628c6f216a0fdc641409f98da4074640846f18fe11cc642852108e232241b58c6f033e032c63b809f00ca177a04fc36b18de31cc80e8c8108e231f42db893d036e230c0068c7080bf03bc636805f036206a46428c6f08fa11cc37c8c7c80bf005c04f847708de31f464080b107e60fbc5df8c9700bd027e0778c6d00d2004c22c805118e6013c3648f750d9a1d4c04f80b101ce005c0118c7f037a09dc1998d8b190a11f42398c7d19020fcc5df8bc50266017a0decc7f191211640348013009e1b343a986cb0eea180424381710a42321423e847318fa32042db83890c6a122c20b417188b2009400b841b08320e1c21a83c318f5027e22c80e7004611fc240847b18fa321463f85211b160e24154401180a231cc02780ef18da) (q (ReplayFast.packedGroup 6 0x2e320864908f61862002c06f0116398a000c001001a038c640800500162efc2048c8309de3bb2006c005001a31f42778c8300162efc2048c8118ee000407088fa801b002c5df800107e605c2002c0110282003463b80051d4e31ca002c00518fa002c5df81fb001a31dc150800b177e0894008814102760c4400081fd1ee61abc655400d800a31f46a18000800b004400080b100162efc00280a91f86003466d80e4801b004409d81430282000405d80b100162efc071803318ee3bf47068cad0546162c344800d18e50016008813b0002002c00282cf02c90016641800b1a2900060058bbf0022000463e80691902001402f847d190a06b463780510152004a02fc05100d232040008c7d0016334c5df405180d232040008c7d0016060c5df400580d232040058bbf0636000463e838d014631d403980691902000463e8051000a0f7c3e580b907ba31e415f88f6800b000463e847718fe01b402f83e10b5e001202fc4db00a2019463982a1204e002c5df804d00be000463e847718fe01b436687310eee08940348c8108fe3224327871904f211f464280b7014631d42aa86371906180427184ed04e1028e0348c8100be000463e805100ca31cc150800b177e0894813804d0c9a304c2d7877507fe31ec1c686d3008231fc64486032075001602f805100ca31cc150800b177e0894813804d00221f1c3e28005062207647ae406980023c1c63e405f800231f4008806900be04ea034c00118fa0044139814100bf13d4642845f08da01a4640400180220004053805f09b604ec13981408003002c5df801107ee320c00080a30622050409c84eb02b206dc64240a3814a32040058bbf00a2019463982a1044a05d464483ed18f6033c0738f4f18fe11bc05140e78286004426d813a819f0194639800b177e0144150902704fa31c2054c159027500060328c73014a320405480510542002c5df8225204e004402f84db028204ec1888143000102a62db806880bf017c231846918fe02a4642405f814a3204028806518e60a84813805f00d102a60528c8108e6002c5df83ed019d01a60ba8c8880cb01941608c7906ea0142032c06519023de463f80a900d231f2054c065190211c405c8021000e321c2e58f0080d301946408de300ca3204028800b177e00441fb81751906322403481b3035a31bc0ac813880d30a94813800b177e01340b986af18e241140a18f931fb101960058bbf1eda02a4028902700162efc02680110b96067c6388c85006208c422f80651912077c1528217081206cc64186d318fe01b407b8f5c80cb172c23f806880a3002c5df8c7700a2321c07381ab1902019463982b50b9606c2032c00b177e08a463881ab190231dc073806500162efc0ff86af1ee6087c6e08c75191211fc7eb41ff80162efc80e80111f8a10240a181bd190506ae63b8f0701cf08cc073849683530aec14c40e798fa019402880e7016e0b72073c0b7016a321c0058bbf043209046388c73006206a46448dc10e063dcc3a186af11fa31bc1f98c811fd211bc6428c7f01ce30120d4c00b03562efa032c00b177e019463981a918fa07ee2db8c89035705d469041a98b5e06a46408f7d1e161b4c22a41a980162efc2d783ff18f60e341f08183881213bc64140f7828606f2065c2b305b9027e37b86b680d302e401083de80cb16bc0288c8704820ad462d82d480a3002c5df800700ca16bc04f8c730306014463e85b1191201a42e74051856a002c5df81b100a1027e03280070b6616d46448c7d05724092032c00b177e08f40328c89000e179c00581a9019631cc2ef80f71fae02e463a809f056e01ac6f98c791f2e002c5df8405081a31ec6418cd109ce2f5c64240cb80162efc0d580ca83b3050c09c41ab80162efc15a80071fd6173a0d4c00700162efc0d48c73056a06ac63e8feb036232020d5c00b1dfd06a60328c8900162efc07b80cb0016384c5df40f7800e002c5df80b707f231f47f58c810c962dc431c4065800e002c5df80690572320405c847f1dd9002e6248e3b001631da006cda518f1002e0058c89001a38b2005cc7100ca321c00585b118fa16cc63985af001a03dc0578c8f042103de0328c87001a002c2d785b118fa16cc639804f80c21efc415400b809e32040328c87001631f40068f051855013e0058bc918f9002e0068065190e002c058847119022074714400b80ca321c0058fdd00160194643800701b63f4c1108c72801701946438007001631cc71d8c7701b63f4a005c36b18de013c642800b18f20de40278c8506d631bc0d6846d00ca321c003907f01b63f5c63a864d203a379a005c46d00ca321c003836b18de002c63b82b719c9013e0328c87000e41fc1b58c6f009e029c0d581a918f231b42e180f6809f427c0328c87000e41fc06d8fd719ca31d415b8c79062a37cc37f872f0df61d3406d800d00221cb41b38c6d0666061c28c852b18fe119c60f87bc801b0194643800706d631bc71d8c77009e4074640800d03b23faa006ce3b18ee0194643800706d631bc0068ce503b30adc670400d98fa086471d8c7718e208fc6398065190e001c027901d190201a464485b31b821c0c3a1801108de31fc60284db001a04ea027ce3b18ee08fc6398065190e013c85c82af1902322438681d8809f019464380071c7631dc0278c8900d2) (ReplayFast.packedGroup 6 0x1d2c386474f8aee3ffa3a5c61d0c52283a3a1c8cd0a7e22f2311c8dd0c46224a373c6e715a61514581473f8d262d8239dc73b160e1504562473b8a7e337a398c69316c91cbe5a68b1113f22b922c3c5e704a5044e2c2858702251cb610882b505291c7e4d9853f13311c664b6862313791c365af862314211c2e6518a428a3b1f0428e470386ae25d2380c211168234b237fc69715510f2e2d683b307951be659f86f7965e15345a746ed8b0e0aa20e7c0b1039d1bae29b853f15f51b9e29f854115810cf62a6833c8dc70e3c1544535896a14d219ec35b06791b862a28b0083c7078c30b46dd808e069a36cc35b12291b3e25486728d9b28d42a08a5a8d971ae401446c99dd235b2093c3690171044e09381128d8f1b1c26a84d307620aa2363c4ab1dd20aa41dc84d88b1b1634336858b0552135235fc2f11cbe0d1a0b8c44d02e2114a0cfc35b033d1ae675984d486cf151c1b34113822600a231fc5410a7e2afa2abc6270e3d09ae3498b5a827709ac09d41a3811e068a0d2c557011e069231ec63d0c7e02e213ac1e104e91ade33a8c928d5f0944019411f823e3d4a355c2d105a602e2353c0af039d069635984d5095a061c0d245578d66135426c84ad0956061c2ab46879f9a0f0a2abc557078519f612586d90491194e72c82468ca30a5414c864d81aa0b72325c24b0492010c36c463b9cbe3ca231cc1c9050118de3e6837f0d8505d617481748c6b0d3c2aa460d84d2423402843418c1a0d042bf461189023ff2306c4270066185c2c48eda801f101c654866d084e00cc00785308c170cac5354297839e3b92041c083052d182634d8575166e3b9a300c08f1a5d0f367ad83cd04ca12d2097c06f025e00a477485d78762134a065c0df01951756075813a8a4f15f429345d18f4e1c02110c49d0441173e11a82291b4517161f68d828b870eb42bc8fb70b7f402478c45bd8a7e2f522dace991bf216d473f45af84462ffa2b7c61d0c66194a2b1c5790bd216622abc0490cf9155633a8fe48aa70a846328f911d7115463098619057e4132158c2bd05610a8675182a118a514ae1db8e0a8a471bf424344f98a261a0c85d416381b2058c40e84d883cf189c68d41919d323a1c3018e228317190c36786088187079c4d64055818601540c8818b191513de80d8a5a886f3abc21b8ec889e31a9c1b744ed85922862275c2cd0596238a25bc673096b12dc25a802889cf2554310892489c708d447e44df82d202dc07d447b80a211ec14044938c4e0eac22043799dc6091a14bc269052d090e1bc89250a862b5a027c24319ce172c013804f015e0842149c06f05261fea246c0731e6911fe56083ad15b50dae1b5891a88fb36b4652827f1b7111de2c7859105510486090897d03d307a40f589d288db02ec43b8103114911ae1b690550db511a60db89ea88cf19ac33785dc88cb114c72d844c81d303a461644638a023cec7e8840e88c317ac2bc8dfc84cf099c2c88ef888bf109c082445d8a06128c2a6876a888f19d480f40698a1e01a2219c32b10e5106e2468658882f3c147df41ef8de607ba206cc29005216446ab4405802a415a1f5cb150c422b121e9c48f10310f261d083348747189c3128ae08737084462d82b505250e2630e862114650e1e79c8820815302a445b810311350e162df8f0886f315042a4894486e724d42a18b0886d70d8c48843678a7e241a1b0c6770cf225ca1aacac30c3a2b1219bc9890c4a263218fc31f110a0cac4bd431f86520cbc452431b837e253a18cc58305eb17f42d342df85be234c30f88dc85bf189430e88d085ab3b8c10b82c31fb50b3e1678977065621fa167c32f0652227a15cc4eb01361bb2159cb490a1a2352158c66b0ce241e2155c66f0cd619c40f08f831ca21772154c10f023a00a2152c62920a50a8e29f907485430fc4402429f8846423a144c6230511036e06d8c20818f01bc7ea4095818e025214ec5fd1921035e06b907284fb3ce452742738d160e6a138c6771a0909ae17a8cfc84bb151c71a412185fa048212bc2f3214508fe37e8e8108a508ce309861908fe3cca069c0d3028d08c6023838f08920f0a051c0a310ce0fdc1f783e91885028e051823108060fec62642319d36102461f40a381463a72116c6670cde03da115c56f1462148a113c4a90e290896341869083cb08340f242218cee0e8a10fd0431b6e135210dc6fd0899085634487fc8147028c75a41ff940e14dc4fe41fd968605ac4ac41fb8c32184c15f8648830313440c0406b80d63e7a04cd09b0131077e341826a83b309b40f2412d8092134479c812c83730b0410b419383261b9c1aa41b78a0e27c2073c37717d9039607380e4836714dc281854d1ebd06c630f8896835b1a4c7c741ab8b8e08520cfc359069e23e20c1c6770d7d06060249031078905d604c83dc82e7008c0138af707960f120b8c0470e4d04063d9865d0b3103b6076818081ff011404940f781320f82073c22b037103960dc8229043a3032070c2690531033e012801b025102ee05d80ff0202242a05dc93301fa2902054c0a7125603f451c40a781fe040448240a58a9a2cd2051c86707fe313a045c6250bd215e432987a70b3101b60718f1480d3129c6f440658a22173202fc61d14a1014613486188067109c30c401381ae0242008c66f0cce0c82006c0471b5d))) (q (q (ReplayFast.packedGroup 6 0x178c738844708722b8a279cdc5198638844ee8e728857212442686751e4623421cbc68f05d7093c482824a831f0c3c0aa82ee830b123c5a4407985de01e41878309023619c4335866f158901e6177839706da063c00d809700f2163c012802705de0bac279829d0c5e12448618ac3077e24740cf83090ce219ac21585510d2209bc2ae81850826179c3538ed11aea2b345398619145a2ae44a046198cea1ecc3e187850eae124e2498a2b0bc62b4a279d0c30d060e5c01380250036163c258826f0856154405b83951f090bae1778397031e2b0c1778513061e0c240b0866b053a0efc248836d05d627620c7cac3123a0a740cf884909e619d40c790c3154a213446887890f0e1d843da86970cbe205c1518ab0831f0bbc0c78397861e0c24086811b0cde0bb442c802885d7163c37e83970aa1063e2c7801b004a0bbc289829d09e62b0c1df819f061e0c240b0867108561b5424885fb031e093c12586fd1da20baa173caa1053e007417340798d2e2dbc48d8aa300f2276a15fc619057e184a215d08500ea10ac40c4ac5840e1542561ccf905dd21c629f887094e3150c46747c18c4a18ac57646d59092213455288d1155e1f0436a48d18af2166423083ad11a20d8c53846d58f0e1b5255fce8b18720fcc73c4abd8a862b2a4eec28313b92ae65f88cbc955318cc54e472d816e1cb2552c84d0bd6212253dc6752081119e0128a7a817318f42fd80b908cd2a8614f882300511dde3bb80a484df09bc0054a7b88564212528c4250c3128663198b569417331c29749e58c5a28624f0c697156518be31786290c4e18944f0462f93ca282c3178ade93cb18ac31689e48eef294453d85e90eed29ee59f854d165d29465a785e91691293e5188892947337441cf4a318c5218b44694a2d96020ea456849dd87560eb44ee4a2b87560eb455e4a298b9e2fda504c73716a5252e75f894b18d527b64f68235045236824fccbc104521fea4f6cc07043a30524f5c15509f5279e46983ad117927664ec861b8c360fb41ff8e7693b339c461883f31cd923366c781fa887b0ffc1f98e48887710ec21e8d00897f11ec25f48b3985a39841f98e54810b021424b461b98660f9c61b45d98916123c56c42eb8b120e7c0b685d90fbe0bac826861a915f22cc466848b115d270637e8b73090d26b605680b305b122ce244848f11651f960c687e4840f01d42128818817318f41038105085202e204fc09f1799269e10e8c188017002c30a42bf857e09ba4c6c6150c2e01d40e4498b981237641f98dce809301241e24989931230541f78c1093130fdc2048dfe8447262411182291859262660b82391bd9260e60b8e0107e6383a4bdcb73073d224646e8629112125de11687130b4925ce11c8235045236722a9cc2507ce309a0c7c18f0aa524f6247893c92970fcc76a49478c662cba052c0a516a92516552825513d9250e1d690491a8d24fe3198952814b02945a1493d99ae19620d8c675036124ee49d85070a022c9249dcf89160924861d68e6b1f6d152633b87b50f0e0eb42cc8661194514ee2a0853b0a9224ea436c4a910da0e3c299453d8a7a14ec490493991da14f44d2493385e20a7c61447c98f920be46b6428986ea0a22498c07300de02b4059815e924b1e0c3ad88898b321984264454f838e2222288c5110a9d034e069829a8bb71f5c2ed491f938a14fc4e540359ed200d414d49178232369c15480ed85ee0994076834a90db12a46b98e8886b70d6c1ac886c922b122451949119f320a62487c12302220d92236cb0f08c22b0a05dc46d017622f22b7c48f0add241e2478ad0920b0ad410b486f86b60d3c48747f99d8e21ba260cee904ca371a089c4c10ff2044c70447fd8ffa247a43ad03910e9158e1f0839709a5002605b8008879b34341e6429380e60a4a0b9c01f02e5138e3128562867f00c427142b1867e0ac20e2c4ab038908ae29b822a820319d408041b38d2a06ca139c02504e5240e0378b3a91fb08f46b447d3a1a21f4a12dc61d04b5002605a800882e700640b9486b9de621aa12cd0d104b123ee8688a2a8a4f19ec293487590ea070c4a0486f90de241a36cc34f0db123e61ad834f122d23de7e4821a810f021c83342d185360a641688276915b0eb41d588ac89e7212431684f291a30eb41d58aa089e302cc27848c396a614fc58b489f961a14fc5a4489b927e14dc29e8946905720ac5a2441d883a226244bc35721ad22161ab8a4a90ff0d5c45246bd86ae1af243bc357148121a61ab8a5490cf2c842a1893890c3231c2a188749057150c4a54821962e2aa470289f0903330bc184480581e219ca2a3c8050a7e151c4a148059606150c49847fd8a6e2482083c61d020d01ae301806a8ff7337464688691a211b865528a7b161638144f6463f8c7e1b8456847cb86b60d6447147c793ce150450347c5945228ec2a28a2c8f83205c2a28a7506c62a8a3dfcad505df0bbc7b5830c85df0bbc09c47bd86ae0d644e047bb8d262a723dcc3c70536022477d47ab86b20d5c4e841fd83fa2ae20c7c18f1bde30fc1fe8c4c8f4f144425385d70f370aa40324777967a153459547758cbe130a3b9c5470a7e251a3a9c2f90bb91cb605882da80b70b4c02d824e87d7316c3964389871229aa1aac3550c4e0faa3a5c5811ba60e34855436786ce240c2a18a3a8e1b) (ReplayFast.packedGroup 6 0x19d47b24045808a04ba22ec69508b9170e34b8634868317bc2e1400f8682003a0b1cf2d02c5035606a89028c87190c2f18b6088f7014423d842c8ec709a4140863d0015183e5158a2c89cf183c273474182660d922a9c55307d51b7608a86dc888302241b241e783ce11043188fa08e5320bc41a46ed8ce61bb426a4277808a09da30cc6270c3105f60be886c8e13080c0ec458b8d2a27f2105cc2900520764136820b0d89132e3498b32851b1d6c2c540a99f6a0a52053c4cb1c6e029c054887283fb07f414646e98b560fac00846e18e2642c424146518952194236cc05518ba2f0481a87fa8dab099436445cd894e173435c813702511a8e1278efb008616b2335cf831ca60c82328c86b141518ae5338a4d146a3b7c52d4623966a0f3c5b1461b921e432a30cc62116c9183e30e86271245181e2458ad88bcb03d450545c596da2eac1f98bb08b7320441e7884c8b670b2c4b145b1884e2f0c0fd814908ea11922c5c7750efd154e62d820b0ca109de08680ff015e09da0f2c20d03ca15461c58ace89e7188c30e8890898b259429f895e896f0d9425b415f80de02b40af40418da6010430b44a38b12179224ac0910c4e2b4219bc495136e189c19b44a1894224a4251892a897b18a43128966896b127c2dc44a1893e127449b44958c560cda249c53711d50cf60df833c884717bc2a443d786120f5a1cfc42306fe0e7a21ec93f1299108e6bc843d0aa5066e25a84230a6614b40cd900d08a511b6245890684df09bc05b88cc80f30e9c03c4091968e18ac56b40139d9601140098091089a02c48094469970a2e2c1f98b6688733e34712442b8f1a1eda214c48103f50dce3b98372883b18943168a1087af2d1c31489fe85cf0b9c52743d5a112417218bc6d3062e3eac4518740873f381c6bf83ff0b890e7674186da872f0dc41a2436b816e085a1b1c0e30942418416d4315a1160baa0f7c1ef0d610c26316862514090bbe76882da85db190c2f188d685cf28c4312888e85c321241d68816855735c41bf8e40853f40f422a429d8bde17ac46c4297816e0dc2146c28d16a900fe01f8f1684eb17ac5b1426388722d72103c11b0a7e1cdc46141b7875a046a0cfc5b30b6237c20cac4910145063e56a8f6a82d7006c33e41618f6a060c65187870979057655883631525052605780b10c9101e63df807882372c647dd8b16818f031c1f7840918a9031e63383f71d75030634a8afe80f33cac03c40b981c60b6a03cc29d05de01e467c830905da19ac5d180c1010e0a7c1738d1d103202e406381490d220c241878d1d0bce046c1b6815d02a60a5c08d8aaf01f20bb4335867106da06544f58f030c36157c05b8277052a0b1c0b08b0d0a0e2d220b0c1610a0e05ac31289250f4a282432a416b9dd6111c5a841618cea1c242238b0f1fca2c520aec16102ba09145664161852e19ac338819513d63c0c55f411b955e03e4176866b05c219c44248817109a0eb408d81610a0e05ac0ca8153031d06566ae86d307aa0e720c7c9eb1e06157c18a80b7042e26220b5c86f088e2a3a0b0c849102e0eb44a188f90aaa2d920a4c309018e063c17740c781720bbc5d180790182347440c830f06120bb41738cf9053e19ac07c866f0ce217ec86190c5036e0aac27e81610fee0a5414c824b058e01dc06383d7092a0e7c318851d074205241b6819f014a065c2f78a97129e2acc5a48b3d02d606520cbcc3d1d1e0fcc73e414986d6212440b84cb0ebe1d8c35686e9029217bc312865482933bac1bb819681730bbc5d180790182347440c830f061233e4043866b0cde19c41038a5111de098c05c814903f63f2424089eb1b6d046e5578849102e213408d86750a0e140453986d91fc9067e61d8e7b07e63a3208dcaaf1092205c42686750af2132c3af878709c6029459a86070ed50306177807906120bb41878ba30182043413b80af016e03fc84840c185de2e8c03c810d061e0c24338866b0cde33e468e881902363b8c13183bf033e1a440a48613085209d40608245053509d612382d31fad052633786710c1e0524324419f8612063e176830f02c20e5a08dc5fb218643140b083bf049628e437e8eef0c250436840829480f32b0c14e807902360bbc5d1818f053e0d244248ab7033e0db4187830901f20434338866b05da2a8413a846d16921ecc351875d0e521b8459e85070989046e1778ba31586063c14f829d00f20d2408d819f156e19d435187290f661d743c2830f061203e433586910bce10741d68888853f24b414f88231031046e561829d00f210ac5ae884905de063c08d8349156e067c1b6830f06120584338866b05da0bac13a85e71692123c234846d8cee2e444a28b0a88d3333421cca1916b510ae14e80790692067c55b86750d461ca41778ac3031e046c27e830f0612058417682eb0bce152420ec82114f9046e2fd86811766046a0dbc58b1e6e107208dc30f0612046c0b0866f049e092c85082b505b602c407188991aba115a0c7c29d15860efc03c8add123a2adc0cf836d05de0c3c184811b0ce20b84335809704ea12440c790c30d22179c215843916ba2d242478dc31d16330470f8283036d10e62f38491156e19d4279843909261ecc3da84690f0a1ab42368b19188215bc553449389e6141c21ccab70cea1f0c3ab87b30f0a2d545158493197a)) (q (ReplayFast.packedGroup 6 0x42c1df80790cea0abc563825f0a26099c2238333083e3c9c3da87b30aaa1e1c3aa86ad0eba16641d285770cc20d7426483050a0e295a1aec419161d0cce2488595077e19d41ae833320dd0d76248872e84bf12442ca83bf06ba107c12f85ef1e49107e2ec8ba484bf01e42f786750f661d743da86ad0eaa1e1c2aa84470b3215dc33083a512761064264830504bd10660f38ac0874b16643308577098618f40f38b0e86bb12442ca83bf062e0cce5d28a1f16a90c5e33a87b50f661e1c3ae83170bd6178a18bcb2d1e762c42157d0c30bf608241ae42678bce059a12fcafd14ad089e1d58732841705540ac81a6829305241d241fd8b2a0eac23f410b84160c5c21681fd044e04d421a811d021601e410c83110a2a1a1428f85d70d8e179c1f08c2903a6080c1908153048e0b1c3558fb508b20ccc07682650a321b5c367841f05320e842bb80d704be3e94133425f8c82187c312870916622d445af825f1e89099e19985990f061e94133844706661904133858b018e19543118ebc84cf1c24133825f884a26241578edd0df63e2c3a6825f083238bc61183f31c4d10964c182af1dba1bec7c5874d04be106471842678caa2d92113c13508ee099c255842483fb042c1058317023a16540fe82f10a2a1a141ea80ed122e3ba47c684d283fb042c1058317085a07f43428227004e09da113c11d0552089c233c1e1021907f6087811d08ee099c09a81fd05e207dc25f863883fb12ac01380791202119c29d85150a3e179c26988cd1b5e02c430980930c621f0455786750f6a1edc356876d05360b1c32a81fc84cf04741548c2904cd0c5e10583170a2a136426a86c70772101e10184c1044d0c5e105810b0b2a12442168135062e190428a86b30cfe157425584d907861b8402c804702ca0a6c3538b88862f165428a86b30cfe19b425584d9119a0f0c0e7805902c90b6e19081311ea23a22137c4a908ee101c5e180330b521232105c26f02160b6c105811d0a2a1a142eb86c71852080c1908ffb02a6091c8508fb5186a0764419420b821609bc16d80791a76071444d85150a3e136426a86c70bce0e841dc866d095a082c4368447062e3c92105caaf0416280a18bc2030ce201e411381d90acd0b6e216813500f234ec10c8595062212a43e4811d12660c5c29e83490a2a1a1428f86c709a61b3c0f085e703a6080c1d08577002216640a881530f021944123879106660da4850836305b6114c2d484130b62111c2b387088b6316541a48079043216c438486050e6e262c2b2847a8e1319044c58989018e0abc0fc86fb1f16097c6d6840917f916c62ca83490ace18142c5c7370a8624fc4ac456794d607b450b453d88ee16c2216c515218509be2ca862f021601e469d85150d0a147c86184910bce04d4216811d07aa14ec13784d30ce203dc0a980a284df19d42ca83a1170e0f0c2238f8d07260bc41378aaf14d641bc0e08a0e8a7714ec29e43d589520f5436b904b210510b628a90c30a3e179c2ca862f00f234ec33a86b30cfe1364336867109560e845c383c300b205940e78ffb085a07ec84b8ab7212615462238f2520de29ac0f68a0e88f7159c6ed41898952282a085c10b03121654234c1190a2a1c5436381a504ca22320c4c10b0a9e04647a485950a2a232438a90c30d6606945c387130cda12ac77484910aba11ec21880890c820a6c14c84831fad042e2ca810b031218ba085c10b0bce147a1aec15b0495042e0c4810a85df0b141b74227840615446e341898a2a1c54363866d0ce2080c6e38acf07161c2403e410b80f2042c11385151192430c1d087c70626162c33a906f1425042e44884fd1e920464359855d09b2135425584ad0cda062425d814300f208642ca831121861c4c24883c313be1b740158059008e071c0c3807d05de424c1ae833109ee1c847b3810b000233cc1428cfa86bb0d740e081ed08d1224608c8f4900f21654113855d0a2a232438a90c3170e3f7c3368ee90e2612444ef86dd00b2011c0e3818700fa0bbc66c84f703da262a3e4c5150d651bbe33a86ee838307b40e087c89033231429b88ce8ed729c443c445f88be29aa0e0c1c1103114f63b5853d1579206633a8818911f32ec4da48898a92290a437ca070a7e27c2436c62513c91f2631689cc8887110c52d41e58f920be40f247b186021ec2435c59700f90816125824f040a0b6c788906c801300247fb480d875a2662405c761054520261328f0c86070c0c532480385e6099a3f0c05910d518f62cc85e30cc22b0437384c2829f053c208419b833600a22a7c1190a9d128e395863d09450b1605b82c51f5d14963eb88090fc220344018525101521ae046811d0772012a212c3b111de10944bd461180860f1228dc51b005110a621486128b2f165c336861090b341947d98a3a9043175c57c48198f66429453d41e3816e10840f18475884211d4226451b822a146a368c6d108a918462138bc3195205ec308426d84da398a3bac7751a2518d673e85b71bed03561348e6f01c218d404688fb052e0352136c26d11f50146312862d13a1003e21380510c1a19b400744939272150c24947fd940a150c47f47bf8d2a26aa13bc27712211dfe1be85748eeb0bfc53d40918c4a02420ecc59103b1119e25484668ed714ec3fe453d8a6e14f231ac58f14a1175e25585d6825f) (ReplayFast.packedGroup 6 0x3c7e080790b2a1b344868111030218ea0cdc00f03360a94147419b84e20c5c0cd8595001e0b7c03c86750bde0e0c0b583b909c60e841b986d6870717bc2ca800f05be19d4861837389fa233c46f8693035a0dfc7f0419b801e3f0403c837304be05ac1dc84e307421dac088c66509520e0c088819a87731e043c688df0a4e23021b9c5fb119e15042a188b510f2082425483830cf90c5e00788e084e70cac519427184e2003c03c8373062e09cc13a82ff029f0eb42f7816b09c61e243a4877d0546142c247853f029d0c5e18b827087570cac520437384e2003c03c831704e605ac45f88e10c4a17a4199c8a7119e0eb421a42738a1e129c09b84d305161ae420681c904e60e342148d26862f082486185fb0b1213bc77a427184e20c260078079054a0bfc11f82a286070cac52c430186562992152c8cf047e2382138c28f04e20a4e1498079054601e40078293054a19d4510869505fe18947ac42ff865629b2149c079001e0a9454388cf001e19d446288c111c21a5414942a59032288429b82a38656296a149c5030c4a123c7af428f801e01e45ac42758656290a138c00f01a201e4138816b0bd609d423083ab0f121d24315832b119e3b7c4604275916a0cac51a425f84ea150412f88ce84eb22d412fc32b0d99090612f8541048109c62548e5f0afd097e39a8a56848328bc19588b082d7236c1958a6681a317ec104858902d6034210dc42b0a4d048e2eb8af90772048c26c41fd9f4e3332007c1fd00f2003c5ee8d1d006d07f609a800f17ba003c05680b5092e097c03a806f0042005403c8595043609041e2845103fa09c441d882d108615141a0427184e208fe1d6823e84e315e43128007100e20e440f88290cf61a5c2478541083d07f641f885103fa08fa120c079001e097c10d8625000e02cc33a85950fae145428f87ef06de2ecc65885db080a218c3db84d30af21db424d8acf14f6149413a824103da19ec149421b8cea204c429885f108e20942bc869705ca117442587d7108214fc1d6821a84bf02d40598075004201cc10490c50bf60f743e785de84371404138412f893a140483e410b8bd61522042c6250845003e085800f010a0eb403c835c810b04d4097800f04be042c03c808504360eb412dcb0907422bd424786750c4a17bc12d8b130af219ec17181b30c4a290c57f8b17051e107a12dc2a30af214dc2a185ef091e0a944948aef011e3d8c697841315e6046c12d42a585c6150c49a86df0c02230a151c5ef0a8e1bac247808f1ec634bc2098b0f023615ec12d421b801e0eb40858b18810b003c1d6810b04be003c0978b0919ea0e8403c80851486086c2f782a4843717bc31289ef147e07b4165848f193a34c2042c5ef0546021451b821b13d10216152836710b20b8c535859701090b8e199856e810b34bc0f1808509310a9610d89f0854717bc31289ef147e1bac0f6848f1dce1e943c187110b3637ac3cc85770d5e2c3a13ac5790ee9088624e90690441086e24781ed0ba23b9a097c21b04bd003e09a800f0d42042c12f8079025e082c1ae841909c61e243b083a51e760d5c523420b8d0a0824105412f8d3e01e443b8885055e0c0a007c135001d01de23f8b52801f042c12f807704360a9403c812f0c4a08fc2f78275088e0a8c2aa86950d2e0d0458d8b25001e2aaa151ca57164612742808f3b0a921d7c3b0865d0cb60b8a13ac69b169e2ca427187890ec21e042bc8675093a140433d86a9098e0c0452d423f8c4a19d429f847f0f861ecc3b08785054619842f78f18825f097c10d827500f2042c03b825f043604bc11f8b6284e3127433d8270847f15e45368b35093a19ec17f8f3a825f1a7434d853f164e2d3452c8a73093a19ec2bc85eb0bc608fc09742a5826a01e41528309062e17bc312837306822ca21b9ca57164628040f68920862f17bc312867508fe1ecc3ae87b50f0e3c6433082a2861317bc312853f0d361dcc4378795169e296c594886b03da127433d8ab105ca1bba152c079054a1a74316830900a210744fa85070af217ac24e867b1baa0bfe3af876105c71e1c17f42a580f20a9418b865d0cbe09d42cc87890ec23cec1518b26854b1a6c29f8a05164e2d3452c8a730bd6127433d85e303da1bbc11fc78906021d84263421b8d0a0824862820b8bf604cc124824b00b20be43a990ab0bc204241c6821a80ef042c03b8b19161204d42f780c1891e2c4c57a84e30a060b8c76c40778216097c58c86250bf6431410486850cea01dc10585ef047e1e1c3da80c10a520a3e00786fe84170dcc861808f041508fe2ca8f190aee092412585dd0bc2042402c88f680ef2c642fd90c5041201e452189f1091a17bc3c187a50f161c5c31281ed05963a14152828f090a18c403b8457047e177a246c9f10bde37920b0c1610cba197c67f859e85ff19d42cc859d0d320bfc3d7447f8cba197c15185ef0b7d11de2ef9003042910d6283853f084a178c32f880b0f11109633a8183060a058220fc6750f8629ec361877d05fe0dfc2b98ef709ba1f3212fc10b044e097a199c7a30a4d097e08587c104be0ccc15781350d4201e41ae841906820e94594441980f20e941ab8a56874b1a842478d370a0e1de43bf435d86ae290a199c2af00f221dc09a8885060709d435085011baa1d7c3c389210bc60c0a12fc4910b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x26fa0e4c5150d0a1a442ff858d024a19fc26c8671095a12ac0e48019041a2e1c19082c506de1b54362854f05ba347a0e4cee9008e010c14d8299019605920bfc3ad1a6e05fa0e2cca30cc21ada0d8c3ad1a6e123c0bfc74511fa10420b1c3a70379058619788a0824307140d84111869e0d5c4b840f991020cac4bc405180a20442019c3a70066048407c8123801e1a1409a8122829f0ca452d412385ae053c348812302c2058c194891f14760b247e78dba82c70ca457e844f123d05864da81610a7e140c4c841238bce0b5c091805102ee058c0b8c32915f9048e2f381110245053e16b859502e20f5c0bb89b5029e17cc19488590f8a247c1b38a59147621ac1648a2509ae3fe4318845e82ef05dc2f98329148e248451d4177932a267c4d985ef124105c627e82d702c201442f981630652110a028c32900a1058e194816306b20b245c1888882c7271c49089c482c3044444b8cbb0cea048c2f78176829f16542ff85f31b7e08e40ad8c0c81f300cc09a80330b2a1a1428a8691001e17fc09282d70242157407c89b5065213dc52c89cb059636f207cc0330b2a1a1428a8691001e17fc092855d05ae048407c8537029e15946de81610b6626a20a7c55d05ae36ec6ee80a5059607fa07cc0330b2a1a1428a8691001e17fc092855d05ae179c090814f01f20ca427b816081f319d408888970f7e29ec7928ecd0f66198c1d0871d09a6136433884ad095603e408e82a9060e079410681d914d50586085841702c611ea0a7c55d0b2a003c2ff858d05ae179c33a8b8d1b7637740528625091e376420b849118121b1c2eb8239041a3bf444b81fc824b14542c684a90dae1acc7a3825721061b8c7b040bf8a8621c2019c14f017e04940b886750b2a0cbc1738033112622f43a189e706b2141c0b040338b2a0b9c2f882cd091e168432c88ad075a1e9444587830e220d6482f859b0f32327410d857704a214dc01988b6824b02fc0a7812482ef20340b08998824b003c4da8887022219d4286812512da1c7c406899906b20582092c50d038617bc24781250c1216f44cd4125891e1314719895e817f003c0a781bd017e04940b8c32f119d049600780bf024a0ba4342832f0b2a0b9c1ad85f3112a05c43d2902111c105c63c18c9d0b3614dc2a185770d9e21ca05fc9b5024a221c0bf81cd0a1a05c405f85ef137d05c62878d58817f1f2c08888870a1a02fc2a1817111e502fe286817f193a3b343bc8b1d02ee15c44c7848f0a96029405f89bc837b06f40e2c32f0652229a0dec00f03632b24443417b82f60cbc194889c82f721f4195897482ef1d442ba4171839a0b5c0bf8b771aaa05c42a184ea82e319d47f0414f874e04860078120828b0a7c2484123934624844cd41118c4a18b44b6410b9b7a08e460540e19b6608e460040758b9e302a01ec03d00e9033e6a9822917d101d64b985af17f500f6117821d046a303a007c03d00ea01e45ee800f219e240203ac03d0166003c5ee807506de044203ac00f007a007403c8015015a074465c81290b2a02d403a806f0042007c6cf8497019e0f143e88451087620d40a787d4819f00f405a87d70526157c805408380ea02d405980730e56192430b405f85e207dc252836901c21d8c1698082807b00f4007807900be0bfc43f405f807a033c085800f00f205c402f90c31f4a296c0a2850f074a0d7202fc07914d6048c178869f001e3e94453816b0bd218cc1bd86550f4a1e0c3c9864300be348c1d0825108263d8c1a58a3502f61054510417186ae00f20a2c5d50c75048e03c870e8223082486185fb142a06f410a410b819e00f4007807902160bc40fb84a504d20da4068800b01c23e92068c209218617ec06885890e363bd2070c17703920224070410b80f21c3c01e40cf807a01e418940bf884e397c2984077819e071201ec271022202fc01e800f00f201dc091814f02e20c0c1d5873106021424085412380f209c403b8111017e143c253826709a60e84223860a80ef044413880bf007a003c03c859505be01dc0b581230bd20ccc45f4123917a237414e81b080ef143c13390af0742111c46f403d801e01e486185fb09fa143c091803d0bde09d404283ad036201da01ec07902e21cc433a807907560c0c27e8209001e0eb42a48183028a3cf4325824907e213bc01e8d7a82e316541958a5e8247048c46788bf010a0eb423f41238b2a0b7c45288bd0e62279c21240bf84e2044405f800f00f205c40918241029f053c13a4241860614fc1d541238d3a1a1400780790a1e129c85782670b9a0e8409182410bc61e0c3d2825f054615042b78aea84bf0c0c2a0827282471ae42eb81231852080c0f0832120d601f467b8fb50ca505c605f825f001e1d0c03c816b0bd2003c03c8171075a22fa12fc00f00f2143c8578267074223840b8c69d05da1e0c3d2816b119e15bc46f40bf8d0a165410490c30bf6143c05f84ef08ed02fe10482f1209e0da427785df0a3a41647fa80bf02e22aea10dc8bb0a7e232a0c4c32b14d6086c5234111852604440c4413b9cbe282c342866d0275066e195836683130c241474111833609c403c8111054619d417f8625091e0cac5348f3c822301e40c48111054506262548685001e3f0403c859521861b5c35c825f0762208449985930d9d044619581108303397c0c441118a86) (ReplayFast.packedGroup 6 0x2ed47068bad079e27dc55682cb05e20d8c5cf41818f7a34ec2e990628237157408d86770cf213dc51f85ed1779046e2478313030217b408d4181967e06cc597411b891e18dc34a8a03155e2ed458f89fd13820bc41b183cf0596395a01fc013026a003c00981811692003c44f8685001e046c1578b5d001e00fc00786bd141a123c0bb8051032627845318b2b16ae2c3417882cb0bda0f3c12e80f7127a2ea44a7854b092232a413541938f6a1ab423c8b568237003c5ae800f02ee014424782af007e046a0bbc50715e1046e08d86bd1ebe1ddc0bb4181801e2d24009842d001e06042a18515036212a436b81930e2a1c4c320882b10ce252421e8f44836314dc59e41818026147c2f38515085a003c35e8685030212a436b86b303261c5435c871304d60d241ea86c71266080c16d8153048e0b1c1b18b5d0337123c3618b6b175e0fdc5d34181801e06045ae41938a2a12a435987150d7209bc1ea4181891e003c0c0850316550606009851f0bce145400780d1007e05de08d86bd1896283208dc695167903462ae867909ee2eea01fc6291419004e09080130d0a00dc2fe803f01a204dc08d85a68277124432082070dce1cec2f6894a82370d942d683cb04fa010c10240d1802600dc01f86850bfa1e7201fc6850bfa1a44068861b077a0edc096803f040900de0078e4a802700dc7ce801301c30a8c4674013824200dc00986850bfa169c2c190510b5a0c7432540a794060382009c0370bfa059c0e680130a1e04ac053817702360c640e184f2823733bc2c383d0814f1d4401b85fd02ce004c15c80370bfa059c009850f09fa34ec0e68319014e02fe320867702362e02053caaf017e1f0c3e68761017e04dc2d683cb074222bc0538274802700dc2fe81671a7604ec009851682ef20c431480ba802717f47a080d10b0606044f183b7002614aa09dc5fd02ce04ec28b40bf833602fa0b5c6790ff104ee2fe816709fa03442c18ab70302038607090950a6e150c21940e18ea215740e680e10cf213dc5bf40e19a163f8405240d18bfa059c07085a4806f34ec007887503760b3c0d8819302d6430c27e803705e20344135813b05e23f0472f9096806f003c16790c309fa06c40c9887513c200dc09dc50f00a205da01bc00f13c20b3c86184fd0362064c43a81cd0276157401b8b7f1a1506c652a832b118d05ae0078193037621d469d81cd036205ac0de8051025622e45ba82b302ef070448483d314c105ae178800f032621d40e6868501ee07140b581768327150c0c9890882ef003c0bb416b96f605ac1e78b2a838b19e45bc8a5d079e29220e0c32b1fc2234a0dec50f0b9906c600781b10377375c17341b1801e278443a8d3b14c619e40c98177856605da0c9c32b10c105de7f08b5c82c7033c4f680750ad6181c05240cf819e087411a8bea80eb01d42e789a68123253c0488a62824b19c42f2410b8cee042a091c7190c5218744b5410b8cf2290a07ec3b3077630a2070c685077a13341da8d6a8123040c58640518cee19e451e403789ee2a1c4a780fd129e2acc5a48b3d11aa2cac0dd819280670e84697400f874e02440198163026a00dc007893110460142048c0370b2a003c0198163016602b416e89310fce33ac0914051816a156c2ca801500420f140568061135a07a4070810b10aa0eb441c4037801e00cc0b180b3015a19d43eb85151a3a04d45ee8cb105ba014401b87ef024a02443e1877106521492092c7d7000e1fa43f384930381040608089950a722692080c5370a7e264a019c3a700660402048c329212900ce048853f006607dc048853f03b100ce34281770d22003c0198091037a16540d881c50122003c2ca8329024a42520d8c5430a6e06c40e2cf49023207220d8c8eb024b04942ff4177801e02440de853f0a2a05c60fb8cba825f0ca442c4091874e0242082c1051329040600780c1829e26d2048c163026a0244019800f018205c40d881e5036204142f9862502ee07ac1178a471f9e0eb47db812f0d4a1d7c3ae8a6b0f4a1e1c32a81010c623f1c81741b18e0626544cf89b3075a17bc7db86250ebe1d743c3810082e307142f981fd01da05c40d841fd838a07de1948a4283cf0ca451b41c5801e0764283897d137e0eb42f783570c4a11fc0e241d9801e266a06fc47f19450306048800f01be03040ec81e5865229620ecc1050c4a05dc0f58a470682295a082c329147503062ca800f0bfe024406f85f30d0a1a4427e80c1036203b61948a6c8183003c04880df01820ca452040c181220d74048800f01be17cc01980c104b6089a06fc0df132a26bc4cf83411365037e4cd89bf047e0d5c4be409182c604d40b185150b2a003c34286910bfe163409285e7006619d40e48119023a03b43638ee90d92420c2698277155e24041d0838f020a18c406f80910f861ed479287570d5a07640f5822f0caa29620ecc9b303ce261a06fc6850066058c28a8595001e072434885ff024a163408c80ed023a3ba484186c704ee134c01a86c9071e04142e384a3092215740ec803d01be3ed46ba832906ee406c51440ed8d0a009c179820d01da0bbc19041d982c6165400786850a2a1a442ff81250f7e00cc0e4811d023215742c685e70cea1b1c77486c909220cdc84184d3021a09dc088838f0f6a04143568631071605446ba83750caa)) (q (ReplayFast.packedGroup 6 0xb741cf402b98b635f41a24011802600cc01b800d07d61a142d583350cde004433580a880370d94856400d811a1a140098033006e02fc02d8387001a1a4401a81650f42034a006c013006600dc05f805b011a3ce4342800d05e202ac2a9804700863cc40ac8299172600aa006c0bf02b200dc02d808d1e72056c04d801b00aa051c023800d0b5214d202ac09b1e721a14009803700660e6c0158125096d00ae1c3814304f2003c188802b00aa015e47a8329121901564fc8bc10ff601540ea81f10de21bcc7b986b103f2027402b401b813602fc0ad803302b2240427e8013006e016c04683870742247424887f7155e006c0478093012a051c057821102c502561cd89f88127247425084e706521c2a047caaf0742034200dc08f072200dc2c2801b0136004c01980bf00b602341c38701119a02c4049849102c60252047caaf013624040098033006e02fc02d808d1e720e1c1d0891d0922023c25c80470736058c04a80d1937e041c4cd84b5194502560a183110b06233480880b701620b7404a88ed01a229da04acbc1012a1b62046c013006600dc04680be81a323a42a688ea811b034404684e900bd023604680bb0536115c15b816881a30ecc1dd805e80b7016c28a867f09a60ed415440bf8066048205dd0770dd1023e1e0907700bf04cc014405b8cda24bc77440378066003c0c94033806600dc27c8013006600dc02d86bb0d1617f47f183190b4e1a441d0858509fa143c09683c10d46011c169805f03a2069a02fc0e1039a12447d2805f06aa0e2427381030002023c3a88cec811f22bc21f848f04e5017e04781cd123a124402f80bb0ea22df205dc7510f99023e0e6816b017d017e48e88af091e02ec39881830755016e01980370bfa04dc1e54037806604d401b4033802600cc35d81270d0a17f47f183192116169c28f869112ee016c1d086410cda15dc27e808f1df6124402c80470276092c168829903ea401c0d890631f4a017c5768a6d163205e459a8b630c320602047c1330795017e02f8b29149a2bd459784cb166614fc2f6848f0cf20d5c30e89471999017e02f849d011e2d3c533873f16c214fc1ab861d1945023e02f867b01a21e3c2f6808e81a3127433b875b1baa131c34d87b10885023e33d83cf0b75017e5848b1302162c5a019c00f16ba017c019800f1656003c23683bf092218fc0688869092a2b44580860f0a02127404740d1801e11b41df84910c7e140c5868a6315c20e8c24e83570752023e5d2865680bf00cc0938013085a1454248808f0232232438a81a50d662e1c38984ab1dd2017c2ae84310112190414d84830d55023e007808f16562d7406885031691034606883a31692253c0978b3c811f12a435c83d48067003c5ae800f1656003c5a4801302c2003c09384690416023c0bb848f16ae2c3444f85ed02160f3c08d8b5b08c600cc59e4161801e05845ae800f1692253c5958a63161a123c12e41618d0a003c00981270fc2145413386c7080e200c0f08295058e2d740078b49129e298c1ab8b5b0a8619e40d64127806e049c34285fd1fc60584348812d0c75049e0b880370026124435d86850bfa3f8c18c8fc10b4e1a4432090470b0a145c16983bd028e00a416886bf02fa049c0d8c55d0dc105c601b81618d0a17f47f18691076e145a07cc0f906520582097c6950679046e2a6849f0cf613841e787670ed2046c3b2410b8bda0b8a080c48f0c6d00fe1418e148027004c01f80ed81da26fa009c03f00260302074c12f0201004e01f80130d0a06c4085853701d213f42818171026a06cc5228329133903a608581b101d205c6085853f007e05c2074c537091e00fc16b80130d0a145434885f7036604d40dd82cb1cc212447068417076e03a20ddc96306522722085c013026a06ec0d8803f1f3a0704085862903790706283850303ce2642085c2d7037a042c2fa85ed1375042e1ac82cb20421e94085848f0d862e647068b97082e2da41f6828d03ee266a0dec96f0652274a0ddc1b1007e0b5c00986850a2a1a442f38135036615740dd8629037a140c4b78329059a13dc73341bb8aba123c16b81bb0a0606f477382cb06b21ab40e087b50cf213dc5ce41c18d2a2c7a0dec9c7065225820ddc48f05ae034418986370d2a2e6c16589fc836712a436b86b9076a30a437641b1801e00fc0c9d02314c5046e1d0876f0ef608aa01fc0130d0a00fc27c85fd1f3a147c34884fd023625dc5aa819316522d3c1e782530bda19041038ebe83270e045848b29169e296c5038677079e19ec24e85ed0c522eb40c9411b802600fc2fe851f1f3a13e408d81b10a7e2c620d8c53f16262bd412985ed05c6230a0c9cca30e9e088208dc013007e13e42fe8f9d0d0a1a4428f811b0326094c1e8419382f21eac27e8b19166a29b45b18253030319ec3988b650afa08820bcc6770cf2290208dc03f0bfa004c28f8f9d09f2046c31481790bda284a0bcc61d0c52123c0bc8a1313e20f441e78ccf0742118a0bcc25313e5046e01f85fd0026147c0858013007e13e42fe851f1f3a1a1434884fd02360604247908b032617b45898b2f14ce097424e895302f2094c39f41798f9a3d7c32b81b50a962b9c0bc89fb0a35064e247819316262cbc5098a6704ba0b2c0d689530d8624f45b08697176a152c55a8ca90921064e24786370d2e) (ReplayFast.packedGroup 6 0x3860008a9a817700045498001091e118c1e480ba81b3123c2fa850702fd034e2ff81de81a3000454480d1064a26aa068c07914a6000465a40cf89ca04f2065c27f050a36a2063d03f085d030e06180c7102a01e419287f2818f0c8c061c001103502fe13490330c190156193805481772a7c5428a9302162a72056c38d1acd02ae253838d09de134a054c80900f9029e0578fbc814b12bc382409f89662012049c0931fbd027675a8ecf0b6e383a04ac3e107c6009c1b5400d816a0be40064093804600743638ff2811f0c8c0274089859a022200ac15b002901fe000807e811b19dc14640898c4e106a033c0672031020627689be80ef000403b407b83c20a6203bc07b00ee260203dc079144a0c8c5374077864a29ba03acfcd1acd003e1b68811001d01460aa805080e723940df80c280df175c365405d8f4e01da02ac00106560cbc02a8a22809f013c000832b1446013c197800100ab01e44bf404f800222aa007c197001e39dc1fc8c3680730154454402ba0563cac0278985007240a461c8d770296063c01c8f2b009e26140159029187100ae01c802b20562b32015d02b007200ac795804f130a37d417e8d7700ba330c16b813104f23314016405da142371413c809f067d013e01c802b009e3ec401c802b00ba0ddc8158d5f04522fd202ecdf5045230e2027c22300ba2b3201cc36d1e5601fa019ca9f15522a6a015c02b00630b041b8402b809e00ac15d803305fa07cc4c28dc51a920a544ae8327159a21ec0188ad51872238c7c3805d061a00e464d4033809e00ac15d80331a920a540294033809e00ac15d898500de00cc7b482951966014a037c2bb1e19014e4ad832312b900ce027820f042602bc05b8f1b0b96125c1ba88b2806300c471081d71c8a35240f790148057013c019802a809f0ad432681a905ad00ae0298073046e08bc734804f1caa105c73083e700de207401587e3159901ce15d8dbb0476377c0d58de11b763da414d8ca7082e3764327832513ad014e616822f181100ce0298239046a08f46dd8f21056a377c2e58169006501be0378c45046a3722037cdc9045e385c7274063800229e41918325147601e44ca4061889203fa028c0eb00a1017e02f80610646110a030c07900be0c94447405f800229f429f8a9280b715a439b400b8c820b0c771800a80ab0c8c452405189a23bc2025c20103ba0e5a023c5190ab900de7b584d4806b148c7f640339316373420483ef180500ae06c881c803741541a6401580c6005c09c40138bea380a008c1ed05ca0d4412a88830f021e2c392871705120cea007c40b07e230ca006c4811fdd001e33a85508003000409a800f0d12003400080071eaa20041748079016a02cc0568015023e0b7424b806102ea004c6a2801080270054393839e801f003405a800709e20ba403c80b3015a358c82d4007800204d4000800d016a02cc010800f000e004c6a283dd002200340008007015a02cc00a806100e6057c00d4013901e0ca43f64007801a00840038689041200d401540078066001c00680150bfa2ecc77d4007801a02d401083e50066001c056800f101e2114427885b10ae20f402883570a7e13fc24b8013079e123c5d48100806b16042fc90aa806700ac2fe851e80570034007885c8027216c5d9882e80030e9c0098f9d001a004c6a280b5016602b40078645000203e416e831f02f6074424b848f005618cc3ee8a6b065a1fc2015ce6506fe3662000c00d00263514056801d002a17f4867816703a2208c5d98bdd156e04a448080010a7613f43ff802b10c60a2c053867910a606243ec402b905e1ca43108864803702b405a80b31ac61fd416c803c8003001c056806f00e2072c3e88cef00021f946714013801a003c3ed832b065e203c03c87ec801b0e9c0068135017d003601b8f9d006e006c2d6801b017e00dc01985d3001a00ac00982b705ba071c67b86dd0e82420a009c013006e006c05f86850d2214543dc800c805700ac01b801b0d0a0c2c190402b802600cc2a9401b805602fc0098037001a00cc342868f003600d415b82dd02d201ec05883e3014500d605f8685006600ac0098037001a006c09985ab08820a6a00dc5a30266006c15b82dd06de153c0e385a905e210e436e83cc80370f1c14d829501120af41b782f104ca006c055402b802600dc01980bb006e1a142f380bf0026003401985a30e26154c01a8a15159e0c84798871505e603f4248802b0d1e059408a8daf0096011c06789ed0ada0302025c6850922154c19082f3159e1c5479885c5159a0b1c39c848712222ce450580e90aba058c4df81110182041c0cd402b89221c542a981c702b200ac023803d0e720b7406580b71da20a642b0893b033214bc03a80a50df218cc063404783820414280899e8057071c0da84910e2a154c2e2802b04460b7406580b7053215840cc852f00ea0ca427b402b822203041b080ed0aae263a00dc3b5077a017a006c0371f3a00341798013006e00cc3428553206e0c84132826106dd003601b8f9d001900463238fec801b02fc09a8685002600cc01b800d00361a4401580111e620da40238f6900f60a6a023c08d001a1a1400d801105e203dc0ca402b98b61b9414a401b80221a1401982f1002600ac7988369006e03dc05f8159001a0234248813302b6055400d804b0102))) (q (q (ReplayFast.packedGroup 6 0x36bc118807a80230be401b8683094e026c0338ae900420432005c50f005200dc0038003085a24c41ec82a9021e047417c84a70d0600040a884f5044a3c4c0f09055052a0db426f80f70185000e0038279021e04742538715006e00a4341850f0002002c0108511176605440a9806f01a608940e981e1010e0a6414a8f5700c2035c355855908b223ec098812500223ddc0b7802d0076000c01f8d4b1a6634646a7856b02b9000e00181030e6e3b2201fc04d0a42366c76b8e931c7a384469a80c5055a01aa01dcbe7007e3162016c02d00762f7c5f28bdb0ada057201dc04d0812051c6928d291a82353469a80c5054e01aa016c02d009a10240a380c5008a14847698e8d1c72180c01d404580063b0c02d8ec4805b00b401f8003172a1cdc62f403f8a422fdc1bb8c3a805b315c2908c6280231a0c2878001094e27ac39e801100ae00b42048044805b360c1bb8e76802300440168c4f1c563af473c8e011a7e3ac4301814c805b0fcc61c8c69182e16dc42640119d160274426400b8052034c248800704f2043c08e84a70e2a050c01b80290d06143c000821908ce42bc6d780ad01fe1a1c20280bf0c8205440a9810d00160d0c77182b11cba1aac22c8011005a335466583f317a100b60168bcb08123322016c3ef07ee2f3a008c011007e00b402bc3ef07ee2fcc1bb8c36805b00b4022cc3306ee2fba016c409005a06346c1403f807e36141bb8e78807f00fc6308c3918d2305c5fa80cd035e16dc05d403f87e600b40c68d92802300446a58d3f07e62f9a008c0111a7a10245f0401187de04f2005c3790219001e08e84a70e2a00dc01486830a1e000401f8691218a179c85783a10022015c1e190870726054c123800b0c2634ec1a48045124e001c131826b01da11b466640578022143c2538683007e043c5d9806f02a63d5c123400780ba001a008c03f215e0e8428786830d22179c86284a70e2a00dc69d810f023a00a400082c7106e42842ac814900ae0084037909d03c227ac4c688fb00da0d2455b84530826019400380690ffa01c42a18a5b00ee00445a8407192162464008895480d334ec55b800700d203f453589570a863eb2034c6750caa062c3d2878309c6044a032c84904c639fc74883ef1d29015e01f90c50a1e1a0c0a482c7215e0e8434885e7094e1c5401b8d3b023a00a400083c3210e0e4c3098045124e015c02eca6906461eea02bc62f000e098c07687a8808b18bc69d82430e62001c54a8a60807f0b5c287822502a6004c01b8029023a129c38a86830a1e000485785ff007e13ec05583db02de0e142e480b303c20bdc30a836d01ea261422d810b0102046a01fc50f005200dc25387150bfe42bc087811d0d06000427a800d0fd604a401f83af012e112402282f70269003605b8d8d001900fe253850f02a2004c01b8715215e00a4087811d0d0600043f5812905f20ebc02b8ae9071e3ff41a1896f1966209c1fb803e80af0db403a8fcd05f6261409a812d03c201744b78057193e01cc6b040579966209c204847c806f000467c8f6b051500a6014850f0002129c01b40299f3a129c38a80690d06143c85780650d720ed408780290a1e01c400090af076a33e4253871500ca1ae434182250b4619cc059801f08d6111427c901702a60544034849105ae3c7c02b803d137e052c4c28099018735d406040b380ca043c000879b05f602cc061414b803e11142358985198a03042478e7707ee30da038d0af076a129c38a868300e21e6c222809a80af129c27c871519f2015a014cd1d08ce00a20a3cd951b12148468b413d87ee2f9209dcea51d5a148469c40c7818e044209bc1371b06365c1fc8bf2826f04dc1f983f117f104de5f7840b1b0d04d607a812482671f8c14b8496825f39147f48e92825b047c15f8f7f024904a628c855e824f14640c340d18a5e0342092c53301a1047e21380d0818f12bc068408d85820232015c0790055012e0ed804a811f0154047405d88de031a010c02100b900e6000803880930e44024402f802600ba08ac0130661012e101804a8073015401c40cb8002429a05dc013017500fe08a803f195e09ec65b403f819600fa08dce431a5614847234119902216e440b8e1d1091026604c8faa822b36a4650827f1b690176013805c82272544507835f1695044629680d082173a24068410594c601e44dc410397423b02024c4cf0091040671f837f1add03fe7c68d6681fb24fc2a1873681f3422c16a40f780262612047c08f114d03b62488679176e02260448a5a81d31bf41198589045903865c78bb90b6e2ea205ec0bd0b690366155837506ee3592061c37104b102f60cf86348177030c05e408181020b2c166896e811b085c77181dd1b550226247891480270c94009804f80022a7a009c0010652004c074804e8027013c00080130112141c5494089800229f2009c0d900be000453e83290bea02ec009800114e9004e2fa82190002122c31383a9011a0b34044801314fe3d343d2408d8002144c07040898c4e023404440d980be0ca42fa8001029e287424785070176286c0448627075202363d287ad011a1df41be8ee0817702ec00080d901d333e451140d980022a4c0008a7d01b22a5a05dc0010176044c51140bb8432000405d851314460386015830e81773e740008a85000229f407083cf0175) (ReplayFast.packedGroup 6 0x2584026896880a704fc028c0050a26014402a82e680a300142898035009300242fe8120806b001402a80350a2613cc12982e6806b0014022803502b204fa022c15b027d00d6004803514b60c8c4ea8629152100d601a80450e5a03ec2ac8561004204dc1bb856b1d2e102c61d4045828203c48218045006a012402880a11fd901460228141009203c401180350f3e085c07c808d014e1c341a380d9079e003a027cf9d049e084a024c913049a094c0914045806a015400282e70a2a056c0a080231fe600ec01080a70172093c10780e5097a26fa01ac79f006a0d24041804107ba00940a04041816203a201ac6fd000a00244bb805d17a61f7c02883391f8600d40588d9113c60684232403f8012144c047403992b229b412e8b34806f018400284fd00123b843bc875b01221bd2016c12b039a0db442488b910ea33a2014c0050012144c01c401f8d1e001200cc00100a5004600484df00520082002c06b0002001400f81330041001600f8021009e430c02c80030d0600147858ff306a604e400884fb1e2a01b405780dd20e100460018011009e12c4024861102c9001602c801f0042124411286830006004402790c3007e00b4058846f08e60514063900109f6027c70c8005024e006402282450081006603282e102750016338803700320012016c01f0042004407d8497159a00b406c80dd02020fdc073403f88e21b4c01f4059802201645668009043e01e40404059803e0084248801f0042038c16390c31c1a013c034824501b61a4424b86690cce042405a80b708de1cb4045861300de0164039844b0522134c3e9811900f602f403f86f7025d01ce00f8021092e11bc027809308a901be7f886d080d300447724063801201a2019c0090eb100be04d8323151a123c54c401f801200040344011800200bc05b90c300220e8400f8641033a11d40318020803f00441d0802f039e0a5c019804f2186007c237847109223d8c03a806f00fa01cc17083e91cfd01d6248846f1ec602c430988ef03c605142c8800480e701bc03e82e11d29007e008802f0066013c861802100c6273c3698421003d018e019801100c6013c0048089044e1e5a031c3a90912018a008c009002201a6034848f14da0c8c54f401180e600bc019805f036a0084383846f00c201a477087790eb638dc00884c280e700cc04c402f805e00ce0008074805f01cc0008071009e430c0048ff7004200bc1f9815720562f6404e8c08805f3fdc01783a100660f7c1ca8399089a07ec044864100de0c8c21b8a748067055c051402f9fee00bc019902b1a0e373c04ec30514b6123c53640339e120f7c1ca844d06460222017c02f1e120f7c1ca839903f619040198eae805f050c0ab902b189e341c064802f1b9e1ad418287230229026e52d848f14c901ce000800900e60204001809980d2141c030409795020c8c5244027804e2a0a049c0930281022e806849708de0442040ca850646293203fc93b07ea064203dce791cea39fc70d86031275013e2fe8d510d2100a6009804e804f0c8c525401f8c820f9c1fd806f1d790066013801f003200a203cc5010a06018a03bc67700c101d6001821e80cb05742838816809f26fc24780c0809715340344041805a0402014c26d01510086010806100e201ac216851500ca000c0208323001229340148a66808301ac0108071000201840018515085a2a140328a9b00530f3c0398eb4804312ec02f802100260024191897d00120084191800100e212ec0098a6d0052430c86285fb09fa293452d849d008204141d685ef00ee3aac83d83130e1e0efc06a8a6a80833e74014c00900420c8c53680710026299c2f68041020a13e42fe8a4d0a020f3c03a8028808300040048021064629b453385ed075a18942bc84e30b86022c3c18a270c6218cc3d28a6b1dce19644e9837b050209a47c086b70b1e010402580e0804300240008a23001201fc03c849d009e0d5c25d80010a02008402f806900ee3e7454b4077875a189406f402180f212ec027805f004217f403c850109b6013c00080771535008625d805f0a02000454d8a97075a008203cc00100d62a1402783570cee12ec038800103be144c27c805f0bce01a454b85070c4a2ec431b4077879e00a42f680759d720e8411685a480970db402581b880e7140c03440718012023a037c1b704c501ae004807e80d30024033c0cb14b5019600187130ac5018600480010a0900866ea875f0e8e1e1c27181850041015e1758173080101362478028807f1b04248403b8542102c1fe83f1187d00ae0158c4718c60f9c628402b80560ffc1f98e9e80573aa41f68eb68013000403c8013136a00240da805700f2004c02a88870a26000c01d81650056045c283804c8013004c03c805700060024283899a8013004c03c805700aa221c28989bf1e560db401f802b1aee3934341848f00123a2a02ec6810bee1d2c5e9405b8426008c0a04057828236dc7a5404d837e239a022c045009a30cc2018e78809b0fa41f68c38808b39cc61883f71cd900fe795800100f203da01dc30f000240a201bc0a50db500b606c83e9159900a66ea8fd100430f3c2f6840e8023126c088400d873a002e0788138800f047c2264003851600047b58007021e0474253871500521a0c2878001000610b4498800b201e003485780111ffa)) (q (ReplayFast.packedGroup 4 0x1c428a805f09fa00244e18097010a009a005c00500e205643cf800700120254771801f0282008c00e8017004a085c00d80a7056a003c010802f079e0362003c00502b601c2001c0050006144c0aa81590f3e068400280030a261454003800900c6002c3128097001a2a2c52d400d863600da005c00900c200e401940038016000c09f400b9d06002400580eb20560a1c095400b800a145c741800700123ca40148625001a00b2003c007000a002c00a815b008a3f8c17a8003008639642c280870781002e004800b002204847ce85fd062900467ce80050a2a00442fe805680170014009858304a61a3400585131ab5002e00282530d1a160c067800b0ce5004e009813900260014289814080273e740038005004603bc00985150a26056400c804f0bfa016a00cc009048e00f44df861d020e26c44cb89a114d6068c247825d11e1004e0048049049e0482003c04d00a200d400480130bf617f43178349000e3d0c02083e28027004c00c8629137d001e026800500a2011401a868d07ae18bc1a480070042029c0a090430172008c07886730b1241c42ff4007800a01140048485091e001c013854d008e00aa026c00500a61454028804d1fe60502026c3a1000a014c28a8051008a00d434e84fd0bfa17dc16b805b007a26fc314896512be) (ReplayFast.packedGroup 2 0x4002803f000a1a3c0358003000e092a001c03100161a0400185c11ab5000e0a0800500e2055400586810f3e05640d08515000e00240118017004a03c4079825902da19cc48085810b123fcc55b803b00424034068800500e2002428a80770006017c27e800d00963d7c033400d800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27378 : (runProg 6 (evenMask 217) (s27378,get4 s27378 0) p27378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h75 h79 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s27378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4252 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z944,(R Z5293 u112 112),Z944,Z944⟩,⟨(R u36 Z1832 36),(R Z6798 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2719,Z7614,Z2719,Z2719⟩⟩,⟨⟨Z285,Z4763,Z285,Z285⟩,⟨Z1080,Z5475,Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z6896,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7782,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z456,Z4938,Z456,Z456⟩,⟨(R u28 Z1291 28),(R Z5768 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2244 36),Z7146,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3505⟩,⟨⟨(R Z647 u79 79),(R Z5108 u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6345,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 Z2535 121),Z7468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4392,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,Z5321,Z974,Z974⟩,⟨Z1900,Z6820,Z1900,Z1900⟩,⟨(R u62 Z2780 62),Z7656,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4794,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5532,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z6952 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3193 62),Z7801,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z483,(R Z5005 u112 112),Z483,Z483⟩,⟨(R Z1389 u92 92),(R Z5796 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z7325,Z2310,Z2310⟩,Z3582⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5161,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1712,Z6577,Z1712,Z1712⟩,⟨Z2586,(R Z7496 u82 82),Z2586,Z2586⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4580 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z5379 u120 120),Z1003,Z1003⟩,⟨Z1945,Z6857,Z1945,Z1945⟩,⟨(R (R Z2872 u120 120) u127 127),Z7698,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4875 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5712,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z7004,Z2151,Z2151⟩,⟨Z3378,Z7833,Z3378,Z3378⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z5036 u112 112),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1487,(R (R Z5834 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z7383,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3649⟩,⟨⟨Z776,Z5194,Z776,Z776⟩,⟨(R Z1760 u100 100),Z6715,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,(R Z7533 u82 82),Z2643,Z2643⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z4707 u63 63) u127 127),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1050,(R Z5405 u120 120),Z1050,Z1050⟩,⟨(R u7 Z1987 7),Z6874,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7723,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5742 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2210,Z7062,Z2210,Z2210⟩,Z3447⟩,⟨⟨Z587,Z5064,Z587,Z587⟩,⟨Z1553,(R (R Z5865 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7425,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),Z5262,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6772,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2663,(R Z7563 u82 82),Z2663,Z2663⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4280,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,Z5299,Z952,Z952⟩,⟨(R u36 Z1836 36),(R Z6802 u82 82),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2744,Z7620,Z2744,Z2744⟩⟩,⟨⟨Z290,Z4768,Z290,Z290⟩,⟨Z1098,(R (R Z5487 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u36 Z2041 36),Z6900,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3059 121),Z7786,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z464,Z4946,Z464,Z464⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R Z5773 u63 63) u112 112) u127 127),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2255,Z7158,Z2255,Z2255⟩,Z3521⟩,⟨⟨Z652,Z5142,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z6379 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z7474,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3782⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4516,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u28 Z978 28),Z5363,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1909,Z6833,Z1909,Z1909⟩,⟨(R u62 Z2787 62),Z7668,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4810 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7809,Z3321,Z3321⟩⟩,⟨⟨Z487,Z5012,Z487,Z487⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2334,Z7338,Z2334,Z2334⟩,Z3596⟩,⟨⟨(R u7 Z707 7),(R Z5169 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1723 36),Z6635,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7505 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4624 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5384,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1957,Z6861,Z1957,Z1957⟩,⟨(R (R Z2876 u120 120) u127 127),Z7705,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4884 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1193 32),(R (R Z5724 u63 63) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2161,Z7017,Z2161,Z2161⟩,⟨Z3386,Z7839,Z3386,Z3386⟩⟩,⟨⟨Z561,Z5042,Z561,Z561⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5842 u63 63) u112 112) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z7387,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3658⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5200,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1765,Z6720,Z1765,Z1765⟩,⟨Z2647,(R Z7542 u82 82),Z2647,Z2647⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z5412 u120 120),Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6880,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7728,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4912,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5747 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z7073,Z2221,Z2221⟩,Z3458⟩,⟨⟨Z602,Z5068,Z602,Z602⟩,⟨Z1590,Z5987,Z1590,Z1590⟩,⟨Z2461,Z7439,Z2461,Z2461⟩,Z3719⟩,⟨⟨Z877,Z5268,Z877,Z877⟩,⟨(R u36 Z1820 36),(R Z6779 u82 82),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2667,Z7581,Z2667,Z2667⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4300,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u67 67),(R Z5304 u120 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u36 Z1844 36),Z6811,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2764,Z7627,Z2764,Z2764⟩⟩,⟨⟨Z294,Z4780,Z294,Z294⟩,⟨Z1105,(R (R Z5491 u112 112) u120 120),Z1105,Z1105⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6921,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7790,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z473,(R (R Z4965 u63 63) u127 127),Z473,Z473⟩,⟨Z1341,(R Z5780 u120 120),Z1341,Z1341⟩,⟨Z2272,Z7294,Z2272,Z2272⟩,Z3528⟩,⟨⟨Z663,Z5148,Z663,Z663⟩,⟨(R u65 Z1694 65),Z6457,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7478,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z5369,Z982,Z982⟩,⟨Z1922,Z6848,Z1922,Z1922⟩,⟨Z2825,Z7674,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩,⟨⟨Z492,Z5016,Z492,Z492⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5811 u120 120),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7364,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5174 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6675,Z1743,Z1743⟩,⟨Z2619,(R Z7513 u82 82),Z2619,Z2619⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4656 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨(R Z1973 u118 118),Z6866,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2897,Z7712,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z361 71),Z4890,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1209,(R Z5732 u112 112),Z1209,Z1209⟩,⟨Z2177,Z7024,Z2177,Z2177⟩,⟨Z3413,Z7846,Z3413,Z3413⟩⟩,⟨⟨(R u75 Z573 75),Z5047,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u62 Z1507 62),(R (R Z5847 u112 112) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z7396,Z2423,Z2423⟩,Z3668⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5205 u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1777,Z6727,Z1777,Z1777⟩,⟨Z2655,(R Z7552 u82 82),Z2655,Z2655⟩,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4741,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5454,Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R Z6887 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7771,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4917,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1274 121),Z5755,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,(R Z7089 u82 82),Z2226,Z2226⟩,Z3488⟩,⟨⟨Z621,Z5074,Z621,Z621⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6077,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2477 u64 64),Z7454,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3739⟩,⟨⟨Z887,(R (R Z5276 u63 63) u127 127),Z887,Z887⟩,⟨(R u36 Z1824 36),Z6787,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2679,Z7598,Z2679,Z2679⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z5311 u63 63) u120 120) u127 127),Z970,Z970⟩,⟨Z1895,Z6815,Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z7639,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4790,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5500 u120 120),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6933,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u62 Z3181 62),Z7796,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z479,(R Z4976 u120 120),Z479,Z479⟩,⟨(R u75 Z1379 75),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2295,Z7303,Z2295,Z2295⟩,Z3545⟩,⟨⟨Z680,(R Z5154 u120 120),Z680,Z680⟩,⟨(R u65 Z1701 65),Z6515,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,Z7482,Z2581,Z2581⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4556,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z987 28),Z5374,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,Z6852,Z1928,Z1928⟩,⟨(R Z2850 u63 63),Z7679,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4862,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1165 71),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,Z6986,Z2131,Z2131⟩,⟨Z3372,Z7825,Z3372,Z3372⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z5023,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨Z1464,(R (R Z5820 u112 112) u120 120),Z1464,Z1464⟩,⟨(R u62 Z2354 62),Z7373,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3620⟩,⟨⟨(R u32 Z770 32),(R (R Z5182 u63 63) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1756,Z6687,Z1756,Z1756⟩,⟨Z2634,(R Z7517 u82 82),Z2634,Z2634⟩,Z3854⟩⟩,⟨⟨⟨Z181,Z4680,Z181,Z181⟩,⟨Z1046,(R (R Z5400 u112 112) u120 120),Z1046,Z1046⟩,⟨Z1977,Z6870,Z1977,Z1977⟩,⟨(R Z2904 u64 64),Z7718,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4895 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1231 u120 120),(R (R (R Z5737 u63 63) u112 112) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7031,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R u75 Z579 75),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5857 u120 120),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2438,(R Z7407 u82 82),Z2438,Z2438⟩,Z3707⟩,⟨⟨(R u1 Z823 1),(R (R Z5221 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6744,Z1805,Z1805⟩,⟨Z2659,(R Z7557 u82 82),Z2659,Z2659⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z4750 u63 63) u127 127),Z267,Z267⟩,⟨Z1076,(R Z5466 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6892,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7778,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,Z4923,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5762,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2235 75),Z7122,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3498⟩,⟨⟨Z632,Z5083,Z632,Z632⟩,⟨(R u32 Z1614 32),Z6321,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),Z7458,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨Z938,(R Z5285 u112 112),Z938,Z938⟩,⟨(R u36 Z1828 36),Z6791,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2696,Z7604,Z2696,Z2696⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z5294 u112 112),Z945,Z945⟩,⟨(R u36 Z1833 36),(R Z6799 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z7617,Z2735,Z2735⟩⟩,⟨⟨Z287,Z4764,Z287,Z287⟩,⟨Z1082,(R Z5478 u120 120),Z1082,Z1082⟩,⟨Z2024,Z6897,Z2024,Z2024⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7783,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z459,Z4942,Z459,Z459⟩,⟨(R u28 Z1299 28),(R Z5769 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2247 36),Z7147,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3506⟩,⟨⟨(R Z649 u79 79),Z5111,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1659,(R Z6359 u82 82),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z7469,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4400,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R (R Z5326 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1902,Z6823,Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z7658,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4795,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6953 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7803,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z484,Z5008,Z484,Z484⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5797 u112 112),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2316,Z7326,Z2316,Z2316⟩,Z3585⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5164 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1715 36),Z6579,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2589,(R Z7498 u82 82),Z2589,Z2589⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4596 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z5381 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1949,Z6858,Z1949,Z1949⟩,⟨(R (R Z2873 u120 120) u127 127),Z7699,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4878,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z7005,Z2157,Z2157⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z5037 u112 112),Z546,Z546⟩,⟨Z1490,(R (R (R Z5836 u63 63) u120 120) u127 127),Z1490,Z1490⟩,⟨(R u62 Z2364 62),Z7384,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3651⟩,⟨⟨(R u32 Z777 32),Z5197,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1761 u100 100),Z6716,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2644,(R Z7534 u82 82),Z2644,Z2644⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z4708 u63 63) u127 127),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1053,(R (R Z5407 u63 63) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z6875,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z7724,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4904,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5743,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z7066,Z2217,Z2217⟩,Z3449⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨(R u32 Z1554 32),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7428,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3715⟩,⟨⟨(R u65 Z856 65),Z5264,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6773,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2664,Z7571,Z2664,Z2664⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4284,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z954,(R Z5300 u120 120),Z954,Z954⟩,⟨(R u36 Z1837 36),(R Z6803 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2757,Z7621,Z2757,Z2757⟩⟩,⟨⟨Z291,Z4774,Z291,Z291⟩,⟨Z1100,(R Z5488 u112 112),Z1100,Z1100⟩,⟨(R u36 Z2042 36),(R Z6918 u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3060 121),Z7787,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z466,(R Z4949 u120 120),Z466,Z466⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5775,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2257 36),Z7159,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3522⟩,⟨⟨Z653,Z5144,Z653,Z653⟩,⟨Z1680,(R Z6383 u82 82),Z1680,Z1680⟩,⟨(R u121 Z2547 121),Z7475,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩⟩,⟨⟨⟨Z35,Z4524,Z35,Z35⟩,⟨(R u28 Z979 28),Z5365,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1914,Z6834,Z1914,Z1914⟩,⟨(R u62 Z2789 62),Z7669,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4812 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5552 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6965,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7810,Z3326,Z3326⟩⟩,⟨⟨Z489,Z5013,Z489,Z489⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5806 u63 63) u127 127),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2336,Z7344,Z2336,Z2336⟩,Z3608⟩,⟨⟨(R u7 Z713 7),(R (R Z5171 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1724 36),Z6639,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7506 u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4640 u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5387 u120 120),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1963,Z6863,Z1963,Z1963⟩,⟨Z2884,Z7706,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),(R Z4885 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1197 32),(R Z5725 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2162,Z7018,Z2162,Z2162⟩,⟨Z3388,Z7841,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z563 28),Z5043,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5843 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,Z7388,Z2401,Z2401⟩,Z3661⟩,⟨⟨(R (R Z806 u79 79) u112 112),(R Z5201 u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R u36 Z1768 36),Z6724,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2649,(R Z7546 u82 82),Z2649,Z2649⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4733,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R (R Z5414 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1996 7),Z6883,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7729,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4913,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1268 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u75 Z2222 75),Z7076,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3469⟩,⟨⟨Z609,Z5069,Z609,Z609⟩,⟨(R (R Z1600 u79 79) u96 96),Z6009,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2463,Z7440,Z2463,Z2463⟩,Z3722⟩,⟨⟨Z879,(R Z5270 u112 112),Z879,Z879⟩,⟨(R u36 Z1821 36),Z6780,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2669 36),Z7582,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4304 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u67 67),(R (R Z5306 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,⟨(R (R Z2766 u118 118) u125 125),Z7634,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R Z4781 u120 120),Z295,Z295⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z5493 u63 63) u112 112) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6923,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7791,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z476,Z4969,Z476,Z476⟩,⟨(R u28 Z1343 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u124 Z2278 124),Z7298,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3530⟩,⟨⟨Z675,Z5149,Z675,Z675⟩,⟨(R u65 Z1695 65),Z6469,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z7479,Z2556,Z2556⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z5370 u120 120),Z983,Z983⟩,⟨Z1923,Z6849,Z1923,Z1923⟩,⟨Z2826,Z7675,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R Z4856 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z6978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z7822,Z3353,Z3353⟩⟩,⟨⟨(R u75 Z522 75),(R Z5018 u120 120),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1447,(R (R Z5813 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),Z7366,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),(R (R Z5175 u112 112) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6677,Z1744,Z1744⟩,⟨Z2620,(R Z7514 u82 82),Z2620,Z2620⟩,Z3839⟩⟩,⟨⟨⟨Z141,(R (R Z4664 u112 112) u120 120),Z141,Z141⟩,⟨Z1025,(R (R Z5396 u63 63) u127 127),Z1025,Z1025⟩,⟨(R (R Z1974 u110 110) u118 118),Z6867,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2899 u64 64),Z7713,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4891 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1220,(R Z5733 u112 112),Z1220,Z1220⟩,⟨(R (R Z2183 u110 110) u122 122),Z7025,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3415,Z7847,Z3415,Z3415⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z5050 u63 63) u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u62 Z1509 62),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2425 u63 63),(R Z7398 u82 82),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3670⟩,⟨⟨Z811,(R (R Z5207 u63 63) u127 127),Z811,Z811⟩,⟨Z1791,Z6732,Z1791,Z1791⟩,⟨Z2656,(R Z7553 u82 82),Z2656,Z2656⟩,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4743,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,Z5458,Z1073,Z1073⟩,⟨(R u71 Z2012 71),Z6888,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7772,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4918 u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1276 121),Z5757,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R Z7092 u82 82),Z2232,Z2232⟩,Z3489⟩,⟨⟨Z623,Z5078,Z623,Z623⟩,⟨(R (R Z1605 u79 79) u127 127),Z6079,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2478 u64 64),Z7455,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3754⟩,⟨⟨Z888,Z5281,Z888,Z888⟩,⟨(R u36 Z1825 36),Z6788,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2682 36),Z7599,(R u36 Z2682 36),(R u36 Z2682 36)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4367 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5316,Z971,Z971⟩,⟨Z1897,Z6816,Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z7653,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4791,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5502 u63 63) u127 127),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨(R u62 Z3182 62),Z7798,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z480,(R (R Z4978 u63 63) u127 127),Z480,Z480⟩,⟨(R u75 Z1381 75),(R Z5789 u112 112),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2297,(R Z7308 u82 82),Z2297,Z2297⟩,Z3546⟩,⟨⟨Z683,(R (R Z5156 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1703 65),Z6519,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7483,Z2582,Z2582⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4564 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z988 28),(R Z5375 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1931,Z6853,Z1931,Z1931⟩,⟨(R Z2851 u63 63),Z7681,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z334,Z4864,Z334,Z334⟩,⟨(R u71 Z1167 71),Z5709,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6988,Z2136,Z2136⟩,⟨Z3373,Z7826,Z3373,Z3373⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R Z5029 u112 112),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1469,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1469,Z1469⟩,⟨(R u62 Z2356 62),Z7377,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3627⟩,⟨⟨Z771,(R (R Z5186 u63 63) u127 127),Z771,Z771⟩,⟨Z1757,Z6689,Z1757,Z1757⟩,⟨Z2637,(R Z7518 u82 82),Z2637,Z2637⟩,Z3861⟩⟩,⟨⟨⟨Z184,(R Z4684 u120 120),Z184,Z184⟩,⟨Z1047,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6871,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2938 57),Z7719,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4897 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5738,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2189,(R Z7054 u82 82),Z2189,Z2189⟩,Z3443⟩,⟨⟨(R u75 Z581 75),Z5057,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5859 u63 63) u127 127),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7408 u82 82),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R (R Z5234 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6764,Z1808,Z1808⟩,⟨Z2660,(R Z7558 u82 82),Z2660,Z2660⟩,Z4028⟩⟩,⟨⟨⟨Z268,Z4751,Z268,Z268⟩,⟨Z1077,Z5467,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6893,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z7779,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z441,Z4927,Z441,Z441⟩,⟨Z1282,Z5763,Z1282,Z1282⟩,⟨Z2236,Z7125,Z2236,Z2236⟩,Z3500⟩,⟨⟨Z635,(R Z5085 u120 120),Z635,Z635⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6323,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u57 Z2512 57),Z7461,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩,⟨⟨Z940,Z5286,Z940,Z940⟩,⟨(R u36 Z1829 36),(R Z6793 u82 82),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u124 Z2701 124),Z7606,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4272,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,(R (R Z5295 u112 112) u120 120),Z948,Z948⟩,⟨(R u36 Z1834 36),(R Z6800 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2740,Z7618,Z2740,Z2740⟩⟩,⟨⟨Z288,(R Z4765 u120 120),Z288,Z288⟩,⟨Z1088,(R (R Z5480 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7784,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z461,Z4944,Z461,Z461⟩,⟨(R u28 Z1302 28),(R Z5770 u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2249,Z7152,Z2249,Z2249⟩,Z3517⟩,⟨⟨Z650,(R (R Z5114 u63 63) u127 127),Z650,Z650⟩,⟨(R u1 Z1663 1),(R Z6375 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z7470,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4412 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5333 u112 112),Z976,Z976⟩,⟨Z1903,Z6831,Z1903,Z1903⟩,⟨(R u62 Z2783 62),Z7661,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4796 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5545,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R Z6954 u82 82),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨Z485,(R Z5009 u120 120),Z485,Z485⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5798 u112 112),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2318,Z7327,Z2318,Z2318⟩,Z3589⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5165 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1717,Z6611,Z1717,Z1717⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7499 u82 82),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4600,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1015,Z5382,Z1015,Z1015⟩,⟨Z1950,Z6859,Z1950,Z1950⟩,⟨(R Z2874 u120 120),Z7701,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4882 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5714 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z7010,Z2159,Z2159⟩,⟨Z3384,Z7836,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z5039 u112 112) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5839 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z7385,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3653⟩,⟨⟨Z780,Z5198,Z780,Z780⟩,⟨(R Z1762 u100 100),(R Z6717 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,(R Z7535 u82 82),Z2645,Z2645⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z4712 u120 120),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1054,(R Z5409 u120 120),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6876,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),Z7726,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z386,Z4905,Z386,Z386⟩,⟨(R u57 Z1242 57),(R Z5744 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2219 75),(R Z7068 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3451⟩,⟨⟨(R Z598 u92 92),(R Z5066 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 Z1559 32),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2455,Z7437,Z2455,Z2455⟩,Z3716⟩,⟨⟨(R Z859 u82 82),(R Z5265 u120 120),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1817 u67 67),Z6774,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2665,Z7572,Z2665,Z2665⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4288 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5302 u63 63) u127 127),Z958,Z958⟩,⟨(R u36 Z1838 36),(R Z6804 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2758,Z7622,Z2758,Z2758⟩⟩,⟨⟨Z292,(R Z4777 u112 112),Z292,Z292⟩,⟨Z1101,(R Z5489 u112 112),Z1101,Z1101⟩,⟨Z2044,Z6919,Z2044,Z2044⟩,⟨(R u124 Z3105 124),Z7788,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z469,(R (R Z4951 u63 63) u127 127),Z469,Z469⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5778 u63 63) u127 127),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u36 Z2260 36),Z7162,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3524⟩,⟨⟨Z654,(R Z5145 u120 120),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z6387 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7476,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4528 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5366 u112 112),Z980,Z980⟩,⟨Z1919,Z6835,Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z7672,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4849,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6973,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z7812,Z3335,Z3335⟩⟩,⟨⟨Z490,(R Z5014 u112 112),Z490,Z490⟩,⟨(R u28 Z1408 28),(R Z5808 u120 120),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7347,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),(R Z5172 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1726 36),Z6647,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7507 u82 82),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z5389 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6864,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2885,Z7707,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4886 u112 112) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1200 32),Z5726,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2164,Z7022,Z2164,Z2164⟩,⟨Z3390,Z7843,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z565 28),(R Z5044 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1499 u125 125),(R (R Z5844 u112 112) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,Z7391,Z2402,Z2402⟩,Z3663⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z5202,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R u36 Z1771 36),Z6725,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2651,(R Z7547 u82 82),Z2651,Z2651⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4734,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z6885,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7769,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4914 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z7077,Z2223,Z2223⟩,Z3470⟩,⟨⟨Z615,(R Z5070 u120 120),Z615,Z615⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6015,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2472,Z7441,Z2472,Z2472⟩,Z3733⟩,⟨⟨Z882,Z5271,Z882,Z882⟩,⟨(R u36 Z1822 36),Z6785,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2672 36),Z7584,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4311 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u67 67),(R Z5307 u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1879,Z6813,Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u125 125),Z7636,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4783 u63 63) u127 127),Z296,Z296⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z5496 u120 120),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6926,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7793,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z477,Z4970,Z477,Z477⟩,⟨(R u28 Z1346 28),(R Z5783 u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u124 Z2284 124),Z7301,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3531⟩,⟨⟨Z676,(R Z5150 u112 112),Z676,Z676⟩,⟨(R u65 Z1698 65),Z6471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7480,Z2560,Z2560⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4544 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z984 28),(R (R Z5372 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨Z2848,Z7676,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4858 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6983,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7823,Z3355,Z3355⟩⟩,⟨⟨(R u75 Z529 75),(R (R Z5020 u63 63) u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1455,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1455,Z1455⟩,⟨(R Z2347 u125 125),Z7367,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3616⟩,⟨⟨Z758,(R (R (R Z5177 u63 63) u112 112) u127 127),Z758,Z758⟩,⟨Z1746,Z6683,Z1746,Z1746⟩,⟨Z2623,(R Z7515 u82 82),Z2623,Z2623⟩,Z3840⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1032,(R Z5397 u112 112),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),Z6868,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2900 u64 64),Z7714,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4893 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u96 96),(R Z5734 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7027,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3417,Z7848,Z3417,Z3417⟩⟩,⟨⟨(R u75 Z576 75),(R Z5051 u120 120),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u62 Z1510 62),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2426 u63 63),(R Z7400 u82 82),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R Z5215 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z6733,Z1802,Z1802⟩,⟨Z2657,(R Z7554 u82 82),Z2657,Z2657⟩,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4745,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R (R Z5463 u63 63) u127 127),Z1074,Z1074⟩,⟨(R u71 Z2013 71),Z6889,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7776,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4920 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5760 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2233 75),Z7101,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3491⟩,⟨⟨Z625,(R Z5081 u112 112),Z625,Z625⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6111,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2480 u64 64),Z7456,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3756⟩,⟨⟨Z917,(R Z5282 u120 120),Z917,Z917⟩,⟨(R u36 Z1826 36),Z6789,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2685 36),Z7601,(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4368 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z972 28),Z5317,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,Z6817,Z1898,Z1898⟩,⟨(R u62 Z2774 62),Z7654,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4792 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5505 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6940,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3191 62),Z7799,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z481,Z5002,Z481,Z481⟩,⟨(R u75 Z1384 75),(R Z5793 u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2299,(R Z7309 u82 82),Z2299,Z2299⟩,Z3566⟩,⟨⟨Z689,Z5157,Z689,Z689⟩,⟨(R u65 Z1704 65),Z6521,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z7490 u82 82),Z2584,Z2584⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z990 28),Z5376,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1937,Z6854,Z1937,Z1937⟩,⟨Z2863,Z7682,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),(R Z4865 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5710 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z7001,Z2145,Z2145⟩,⟨Z3375,Z7829,Z3375,Z3375⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z5031,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1470,(R (R Z5827 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2358 62),Z7378,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3645⟩,⟨⟨Z773,(R Z5187 u120 120),Z773,Z773⟩,⟨Z1758,Z6701,Z1758,Z1758⟩,⟨Z2640,(R Z7519 u82 82),Z2640,Z2640⟩,Z3866⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4692 u63 63) u127 127),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1048,Z5403,Z1048,Z1048⟩,⟨(R u7 Z1984 7),Z6872,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z7720,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4898 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5739,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2190,Z7055,Z2190,Z2190⟩,Z3445⟩,⟨⟨Z583,Z5058,Z583,Z583⟩,⟨(R u62 Z1518 62),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7417,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z6765 u82 82),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2661,(R Z7561 u82 82),Z2661,Z2661⟩,Z4036⟩⟩,⟨⟨⟨Z269,(R Z4761 u112 112),Z269,Z269⟩,⟨Z1078,(R (R Z5472 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u71 Z2021 71),Z6894,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7780,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,Z4931,Z452,Z452⟩,⟨Z1288,Z5764,Z1288,Z1288⟩,⟨Z2242,Z7139,Z2242,Z2242⟩,Z3501⟩,⟨⟨Z644,(R (R Z5087 u63 63) u127 127),Z644,Z644⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6331,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u57 Z2518 57),Z7462,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨Z942,(R (R Z5291 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z1830 36),(R Z6794 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u124 Z2707 124),Z7612,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4276,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R (R (R Z5297 u63 63) u112 112) u127 127),Z950,Z950⟩,⟨(R u36 Z1835 36),(R Z6801 u82 82),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2741,Z7619,Z2741,Z2741⟩⟩,⟨⟨Z289,(R (R Z4767 u63 63) u127 127),Z289,Z289⟩,⟨Z1090,(R Z5481 u112 112),Z1090,Z1090⟩,⟨Z2032,Z6899,Z2032,Z2032⟩,⟨(R u121 Z3058 121),Z7785,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z462,(R Z4945 u112 112),Z462,Z462⟩,⟨Z1313,(R (R Z5771 u112 112) u120 120),Z1313,Z1313⟩,⟨(R u36 Z2253 36),Z7154,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3519⟩,⟨⟨(R Z651 u79 79),(R Z5141 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1666 1),(R Z6377 u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z7472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4420 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R (R Z5339 u63 63) u127 127),Z977,Z977⟩,⟨Z1905,Z6832,Z1905,Z1905⟩,⟨(R u62 Z2786 62),Z7667,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4798 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5546,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R Z6955 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨Z486,(R (R Z5011 u63 63) u127 127),Z486,Z486⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5799 u112 112) u120 120),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2320,Z7337,Z2320,Z2320⟩,Z3595⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5168,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1720,Z6633,Z1720,Z1720⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7503 u82 82),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4612 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z5383 u112 112),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1951,Z6860,Z1951,Z1951⟩,⟨(R (R Z2875 u120 120) u127 127),Z7702,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4883 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5716 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2160,Z7016,Z2160,Z2160⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5840 u112 112) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z7386,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3656⟩,⟨⟨Z795,Z5199,Z795,Z795⟩,⟨(R Z1764 u100 100),Z6719,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2646,(R Z7540 u82 82),Z2646,Z2646⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4720 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z5411 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6877,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7727,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4911,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z7069,Z2220,Z2220⟩,Z3452⟩,⟨⟨Z599,Z5067,Z599,Z599⟩,⟨(R Z1579 u63 63),(R Z5975 u82 82),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,Z7438,Z2459,Z2459⟩,Z3718⟩,⟨⟨Z875,(R (R Z5267 u63 63) u127 127),Z875,Z875⟩,⟨(R u36 Z1819 36),Z6775,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2666,Z7577,Z2666,Z2666⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u67 67),Z5303,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u36 Z1839 36),Z6807,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2761,Z7623,Z2761,Z2761⟩⟩,⟨⟨Z293,Z4778,Z293,Z293⟩,⟨Z1102,(R Z5490 u112 112),Z1102,Z1102⟩,⟨(R u36 Z2047 36),Z6920,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7789,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z470,Z4952,Z470,Z470⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z5779,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2271 124),(R Z7293 u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3527⟩,⟨⟨Z657,(R (R Z5147 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6431,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7477,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4532,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z981 28),Z5368,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1920,Z6837,Z1920,Z1920⟩,⟨(R u62 Z2792 62),Z7673,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4852 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5565 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6975,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z7814,Z3351,Z3351⟩⟩,⟨⟨Z491,Z5015,Z491,Z491⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5810 u63 63) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7362,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R Z5173 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6673,Z1729,Z1729⟩,⟨Z2613,(R Z7508 u82 82),Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4652 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5390 u112 112),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1972 u110 110),Z6865,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2888,Z7708,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4888 u63 63) u112 112) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1205,(R (R Z5731 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2171,Z7023,Z2171,Z2171⟩,⟨Z3412,Z7845,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z5046 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2403,Z7392,Z2403,Z2403⟩,Z3666⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5204,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u36 Z1773 36),Z6726,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,(R Z7548 u82 82),Z2652,Z2652⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4735,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5424 u112 112),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z6886,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4915,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1271 121),Z5753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2224 75),Z7080,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3472⟩,⟨⟨Z620,(R (R Z5072 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6067,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2475 u64 64),Z7453,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3735⟩,⟨⟨Z885,Z5272,Z885,Z885⟩,⟨(R u36 Z1823 36),Z6786,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2678 36),Z7586,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4312 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),(R (R Z5309 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1894,Z6814,Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7637,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4785,Z298,Z298⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5498 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6932 u82 82),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7794,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z478,Z4975,Z478,Z478⟩,⟨(R u28 Z1350 28),(R (R Z5785 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7302,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3534⟩,⟨⟨Z678,Z5153,Z678,Z678⟩,⟨(R u65 Z1700 65),Z6507,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7481,Z2576,Z2576⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4552 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z985 28),Z5373,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R Z2849 u63 63),Z7677,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5583 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z6985,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z7824,Z3357,Z3357⟩⟩,⟨⟨(R u75 Z535 75),Z5021,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1461,(R Z5819 u112 112),Z1461,Z1461⟩,⟨(R u62 Z2351 62),Z7371,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3619⟩,⟨⟨Z769,(R Z5180 u120 120),Z769,Z769⟩,⟨Z1755,Z6685,Z1755,Z1755⟩,⟨Z2632,(R Z7516 u82 82),Z2632,Z2632⟩,Z3841⟩⟩,⟨⟨⟨Z162,Z4676,Z162,Z162⟩,⟨Z1044,(R Z5398 u112 112),Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),Z6869,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2902 u64 64),Z7716,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4894,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5735 u112 112) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7028,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3418,Z7850,Z3418,Z3418⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z5053 u63 63) u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5856 u63 63) u127 127),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2427 u63 63),(R Z7405 u82 82),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R Z5219 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z6742,Z1803,Z1803⟩,⟨Z2658,(R Z7555 u82 82),Z2658,Z2658⟩,Z4012⟩⟩,⟨⟨⟨Z247,(R Z4748 u120 120),Z247,Z247⟩,⟨Z1075,Z5464,Z1075,Z1075⟩,⟨(R u71 Z2016 71),Z6890,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7777,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5761 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2234 75),Z7112,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3495⟩,⟨⟨Z631,Z5082,Z631,Z631⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6295 u82 82),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2507,Z7457,Z2507,Z2507⟩,Z3757⟩,⟨⟨Z932,(R (R Z5284 u63 63) u127 127),Z932,Z932⟩,⟨(R u36 Z1827 36),Z6790,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u124 Z2694 124),Z7603,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5320 u112 112),Z973,Z973⟩,⟨Z1899,Z6818,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z7655,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6950 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3192 62),Z7800,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z482,Z5004,Z482,Z482⟩,⟨(R u75 Z1386 75),(R (R Z5795 u63 63) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2304,(R Z7314 u82 82),Z2304,Z2304⟩,Z3570⟩,⟨⟨(R Z699 u94 94),(R Z5158 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z6527,Z1706,Z1706⟩,⟨Z2585,(R Z7495 u82 82),Z2585,Z2585⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,Z5377,Z1002,Z1002⟩,⟨Z1940,Z6856,Z1940,Z1940⟩,⟨Z2864,Z7697,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4867 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5711,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,Z7003,Z2149,Z2149⟩,⟨Z3376,Z7832,Z3376,Z3376⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R Z5035 u63 63) u127 127),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1484,(R (R Z5831 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u62 Z2360 62),Z7379,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3647⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5191 u63 63) u120 120) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1759 u100 100),Z6713,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,(R Z7520 u82 82),Z2642,Z2642⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4700 u120 120),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1049,Z5404,Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z6873,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z7722,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4900 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5740 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,Z7059,Z2194,Z2194⟩,Z3446⟩,⟨⟨Z585,Z5063,Z585,Z585⟩,⟨(R u62 Z1520 62),(R Z5863 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7419,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3712⟩,⟨⟨(R u65 Z853 65),(R Z5261 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6770,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2662,(R Z7562 u82 82),Z2662,Z2662⟩,Z4052⟩⟩,⟨⟨⟨Z270,Z4762,Z270,Z270⟩,⟨Z1079,(R Z5474 u112 112),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6895,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7781,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z453,(R Z4934 u120 120),Z453,Z453⟩,⟨(R u28 Z1290 28),(R (R Z5767 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2243,Z7141,Z2243,Z2243⟩,Z3503⟩,⟨⟨(R Z646 u79 79),(R (R Z5101 u63 63) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6337,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2521 57),Z7463,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3763⟩,⟨⟨Z943,(R Z5292 u112 112),Z943,Z943⟩,⟨(R u36 Z1831 36),(R Z6795 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7613,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,(R Z4244 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27378 ok27378)
